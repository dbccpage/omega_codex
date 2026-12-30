import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open FiniteCoverTheory.Statement (GaloisGroup)
open GaussianFoundations.Motives (Qbar GalQ InInertia)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

namespace CharacterCorrespondence
variable (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) {d : ℕ}

theorem ext {f f' : GalQ → ℂ} (h : IsChar C.H f) (h' : IsChar C.H f') (e : ∀ σ, f (C.g σ) = f' (C.g σ)) : f = f' := by
  funext σ
  by_cases m : σ ∈ C.H
  · lift σ to C.H using m
    obtain ⟨σ, rfl⟩ := C.g.surjective σ
    exact e σ
  · rw [h.eq_zero m, h'.eq_zero m]

theorem carry_val (r : GaloisGroup K →* GL (Fin d) (PadicAlgCl ℓ)) (σ) : char (Back.carry j C.g r) (C.g σ) = j (r σ).val.trace := by
  rw [char_coe, Back.carry_apply]; simp [trace]

theorem chart_character_eq_trace (r : LAdicRep K ℓ d) (σ) : C.ch j r (C.g σ) = j (r σ).val.trace := carry_val C j r.toMonoidHom σ

theorem isChar (r : LAdicRep K ℓ d) : IsChar C.H (C.ch j r) := isChar_char _

theorem system_val (S : System C.k ℓ) (σ) : S.char (emb j) (C.g σ) = j (algebraMap ℚ_[ℓ] _ (S.ρ (C.g σ)).trace) := by
  rw [System.char, S.f_eq_char, char_coe]; rfl

theorem isTwist (m : ℤ) (r : LAdicRep K ℓ d) : IsTateTwist m r (Tate.tw ℓ m r) := fun σ => Tate.tw_val m r σ

theorem tw_tw (m : ℤ) (r : LAdicRep K ℓ d) : Tate.tw ℓ (-m) (Tate.tw ℓ m r) = r := by
  refine DFunLike.ext _ _ fun σ => Units.ext ?_
  rw [Tate.tw_val, Tate.tw_val, smul_smul, ← zpow_add₀ (Units.ne_zero _), neg_add_cancel, zpow_zero, one_smul]

theorem arithmetic_tw (m : ℤ) {r : LAdicRep K ℓ d} : Arithmetic r → Arithmetic (Tate.tw ℓ m r) := by
  rintro ⟨h, m', n, V, h1, h2⟩
  exact ⟨Tate.unramified _ r h, m' + (-m).toNat, n, Tate.tw ℓ m V, Tate.integralTraces (e := m.toNat) (by push_cast; omega) V h1, Tate.occurs _ r V h2⟩

theorem arithmetic_iff (r : LAdicRep K ℓ d) : Arithmetic r ↔ ∃ m, Integral (Tate.tw ℓ m r) := by
  constructor
  · rintro ⟨h, m, n, V, h1, h2⟩
    exact ⟨m, Tate.unramified _ r h, n, Tate.tw ℓ m V, Tate.integralTraces (e := 0) (by simp) V h1, Tate.occurs _ r V h2⟩
  · rintro ⟨m, h, n, V, h1⟩
    exact tw_tw m r ▸ arithmetic_tw (-m) ⟨h, 0, n, V, h1⟩

theorem summand (s : Multiset (GalQ → ℂ)) (h : ∀ u ∈ s, IsMotive (emb j) C.H u) : ∃ f, IsChar C.H f ∧ IsSystem (emb j) C.H (s.sum + f) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, .zero, by simpa using Operations.zero (ι := emb j) C.k.fixingSubgroup_isOpen⟩
  | cons u s ih =>
    obtain ⟨f, c, hf⟩ := ih fun v m => h v (Multiset.mem_cons_of_mem m)
    obtain ⟨F, hF, m⟩ := h u (Multiset.mem_cons_self u s)
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem m
    have e := hF.isChar.sum_pieces
    rw [ht, Multiset.sum_cons] at e
    refine ⟨t.sum + f, (IsChar.multiset_sum fun x m => (isIrr_of_mem (ht ▸ Multiset.mem_cons_of_mem m)).isChar).add c, ?_⟩
    rw [Multiset.sum_cons, add_add_add_comm, e]
    exact hF.add hf

theorem int (r : LAdicRep K ℓ d) : Integral r ↔ Unramified r ∧ C.Good j (C.ch j r) := by
  have c := isChar C j r
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, V, i, d', r', occ⟩
    obtain ⟨S, s⟩ := Back.system C.ok V i
    have c' := isChar_char (Back.carry j C.g r')
    have sum : S.char (emb j) = C.ch j r + char (Back.carry j C.g r') := ext C (S.isChar _) (c.add c') fun σ => by
      rw [system_val, s, occ, map_add, Pi.add_apply, chart_character_eq_trace, carry_val]
    exact ⟨c, fun u m => ⟨_, S.isSystem _, by rw [sum, c.pieces_add c']; exact Multiset.mem_add.2 (.inl m)⟩⟩
  · rintro ⟨-, h⟩
    obtain ⟨f, c', hf⟩ := summand C j _ h
    rw [c.sum_pieces] at hf
    obtain ⟨S, s⟩ := hf.exists_system (k := C.k) rfl
    obtain ⟨d', ρ, hρ⟩ := c'.map (j.symm : ℂ →+* PadicAlgCl ℓ)
    refine ⟨_, _, MotiveRepresentation.integralTraces (emb j) C.ok S, d', ρ.toHomUnits.comp C.g.toMulEquiv.toMonoidHom, fun σ => j.injective ?_⟩
    have e := congrFun hρ (C.g σ)
    rw [char_coe] at e
    refine (system_val C j S σ).symm.trans ?_
    rw [s, Pi.add_apply, chart_character_eq_trace, map_add]
    exact congrArg _ ((j.apply_symm_apply _).symm.trans (congrArg j e.symm))

theorem kernel_sum {s : Multiset (GalQ → ℂ)} {τ : GalQ} (h : ∀ u ∈ s, τ ∈ kernel u) : τ ∈ kernel s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact mem_kernel.2 fun _ => rfl
  | cons u s ih =>
    refine mem_kernel.2 fun σ => ?_
    rw [Multiset.sum_cons, Pi.add_apply, Pi.add_apply, mem_kernel.1 (h u (Multiset.mem_cons_self u s)),
      mem_kernel.1 (ih fun v m => h v (Multiset.mem_cons_of_mem m))]

end CharacterCorrespondence
open CharacterCorrespondence

theorem characterDictionary_of_chart (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) (h : St_chart C j) : CharacterDictionary C j := by
  refine ⟨fun _ => int C j, fun d r => ?_, fun d f ⟨c, g⟩ e => ?_⟩
  · rw [arithmetic_iff, ← exists_and_left]
    refine exists_congr fun m => ?_
    rw [int C j, (h.twist d m r _ (isTwist m r)).2.1]
    exact and_congr_left fun _ => ⟨fun u => tw_tw m r ▸ Tate.unramified (-m) _ u, Tate.unramified m r⟩
  · have a : f ∈ adic (emb j) := c.sum_pieces ▸ multiset_sum_mem _ fun u m => (g u m).mem_adic
    obtain ⟨r, ss, -, ker, eig⟩ := FiniteCoverTheory.FrobeniusIntegralMatrices.Reps.exists_continuous (d := d) j c a e
    obtain ⟨R, hR⟩ : ∃ R : LAdicRep K ℓ d, ∀ σ, R σ = r (C.g σ) := ⟨r.comp (C.g : GaloisGroup K →ₜ* _), fun _ => rfl⟩
    have ch : C.ch j R = f := ext C (isChar C j R) c fun σ => by
      rw [chart_character_eq_trace, hR, MotiveRepresentation.trace_eq, eig, c.sum_eigen (C.g σ).2]
    refine ⟨R, fun V s => ?_, (int C j R).2 ⟨(h.unr d R).2 ?_, ch ▸ ⟨c, g⟩⟩, ch⟩
    · obtain ⟨W, w, cp⟩ := ss V fun σ => by
        obtain ⟨σ, rfl⟩ := C.g.surjective σ
        simpa only [hR] using s σ
      exact ⟨W, fun σ => by simpa only [hR] using w (C.g σ), cp⟩
    · have := (eventually_all_finite (Multiset.finite_toSet (pieces C.H f))).2 fun u m => (g u m).eventually_good
      filter_upwards [this] with p G pp σ i
      rw [hR]
      refine ker _ (c.sum_pieces ▸ kernel_sum fun u m => (G u m pp).3 ?_)
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure i)

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
