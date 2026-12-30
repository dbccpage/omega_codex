import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.Disc
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem conj_closed {ι : Type} [Finite ι] {G : ι → Type} [∀ a, Group (G a)] [∀ a, TopologicalSpace (G a)] [∀ a, IsTopologicalGroup (G a)]
    [∀ a, CompactSpace (G a)] (E₀ : PField p) [FiniteDimensional ℚ_[p] E₀] {Φ : (∀ a, G a → Mat n (PadicAlgCl p)) → Prop}
    (cl : ∀ E ≥ E₀, ∀ (B : Dom E) (ρ : ∀ a, G a → Mat n B), (∀ a, IsLift (ρ a)) →
      B.Dense (fun b => Φ fun a g => (ρ a g).map b.f) → ∀ b : B.Pt, Φ fun a g => (ρ a g).map b.f)
    (small : ∀ (c c') (γ : ι → Mat n (PadicAlgCl p)), (∀ a i k, ‖(γ a - 1) i k‖ < 1) → (∀ a g, c' a g * γ a = γ a * c a g) → Φ c → Φ c')
    {c c' : ∀ a, G a → Mat n (PadicAlgCl p)} (h : ∀ a, IsLiftQ (c a) ∧ IsLiftQ (c' a) ∧ Conj (c' a) (c a)) : Φ c → Φ c' := by
  classical
  have st (c : ∀ a, G a → Mat n (PadicAlgCl p)) (hc : ∀ a, IsLiftQ (c a)) (a) : DomainFamilyAlgebra.Stable fun x => Φ (Function.update c a x) := by
    intro N t r x z le t1 l w q
    obtain ⟨ϖ, l, l'⟩ := DomainFamilyAlgebra.exists_sq p l
    have ne : ϖ ≠ 0 := by rintro rfl; simp at l
    have hd : ∀ b, IsLiftQ (Function.update c a x b) := (Function.forall_update_iff c fun _ => IsLiftQ).2
      ⟨w.lift (((le_mul_of_one_le_left' t1).trans (le_mul_of_one_le_right' t1)).trans_lt ‹_›), fun b _ => hc b⟩
    let M : ι → Mat n (PadicAlgCl p) := Pi.single a (ϖ⁻¹ • N)
    have sq (b) : M b * M b = 0 := by by_cases h : b = a <;> simp [M, h, z]
    choose K fd hK using fun b => (hd b).finite
    obtain ⟨E, ge, fd, m⟩ := DomainFamilyAlgebra.exists_fld (Option.elim · (fun _ _ => ϖ) M) (E₀ ⊔ ⨆ b, K b)
    obtain ⟨B, X, hX, ev, dense⟩ := DomainFamilyAlgebra.exists_disc E
    choose ρ hρ e using fun b => DomainFamilyAlgebra.exists_family B hX (hd b) (sq b) (fun g i k => ge (le_sup_right (a := E₀) (le_iSup K b (hK b g i k)))) (m (some b)) fun g => by
      obtain h | rfl := ne_or_eq b a
      · simp [M, h, DomainFamilyAlgebra.EntriesNormLe₁₅]
      have u : DomainFamilyAlgebra.EntriesNormLe₁₅ (M b) (t / ‖ϖ‖₊) := fun i k => by simp [M, inv_mul_eq_div]; gcongr; exact le i k
      have one : 1 ≤ t / ‖ϖ‖₊ := (one_le_div (nnnorm_pos.2 ne)).2 (l'.le.trans t1)
      have k : t / ‖ϖ‖₊ * r * (t / ‖ϖ‖₊) ≤ 1 := by convert div_le_one_of_le₀ l.le zero_le using 1; ring
      exact ⟨by simpa [mul_sub, sub_mul] using ((u.mul (w.le g)).mono ((le_mul_of_one_le_right' one).trans k)).sub (((w.le g).mul u).mono ((mul_comm ..).trans_le ((le_mul_of_one_le_right' one).trans k))),
        by simpa [mul_sub, sub_mul, sq] using ((u.mul (w.le g)).mul u).mono k⟩
    obtain ⟨b, hb⟩ := ev ϖ (m none 0 0) l'
    have := cl E (le_sup_left.trans ge) B ρ hρ
    simp only [e] at this
    refine cast (congrArg Φ (funext fun j => ?_)) (this (dense (fun s => Φ fun b g => (1 + s • M b) * Function.update c a x b g * (1 - s • M b)) ?_) b)
    · obtain h | rfl := ne_or_eq j a
      exacts [by simp [M, h], by simp [M, hb, ne]]
    have : ∀ᶠ s : PadicAlgCl p in nhds 0, ∀ b i k, ‖s * M b i k‖ < 1 := by
      simp only [Filter.eventually_all]; exact fun b i k => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
    exact this.mono fun s h => small _ _ (1 + s • M ·) (by simpa using h) (fun b g => by rw [mul_assoc, mul_eq_one_comm.1 (DomainFamilyAlgebra.sq_inv (by simp [sq])), mul_one]) q
  have := Fintype.ofFinite ι
  intro q
  rw [← Finset.piecewise_univ c' c]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simpa
  | insert a s m ih =>
    rw [Finset.piecewise_insert]
    refine (st _ (fun b => s.piecewise_cases c' c IsLiftQ (h b).2.1 (h b).1) a).conj (h a).1 (h a).2.1 (h a).2.2 ?_
    rwa [← s.piecewise_eq_of_notMem c' c m, Function.update_eq_self]

theorem Near.conj {E₁ : ImagQuad p} {F : Fld E₁} {S : F.Lev} {y : Arc p n} {Q : Sol F n (PadicAlgCl p)} (h : Near S y Q)
    {c : Cmp F n (PadicAlgCl p)} {γ : WildPrime F → Mat n (PadicAlgCl p)} (hγ : ∀ v i k, ‖(γ v - 1) i k‖ < 1)
    (e : ∀ v g, Q.c v g * γ v = γ v * c v g) : Near S y ⟨Q.x, Q.η, Q.j * γ, c⟩ := by
  obtain ⟨E, B, P, b, s, rfl, const, f, hf, hx, hη⟩ := h
  have := B.fd
  have : Finite (WildPrime F) := (Fld.Lev.finite_primes (F := F) ⟨pPlaces p, isLevel_pPlaces _⟩).to_subtype
  obtain ⟨E', le, fd, m⟩ := DomainFamilyAlgebra.exists_fld γ E
  obtain ⟨B', i, b', loc, -, hb, hi, ext⟩ := DomainFamilyAlgebra.exists_enlarge le B b
  obtain ⟨f', hf', ef⟩ := ext f hf
  let A : Subring (Mat n B') := (algebraMap (IntegerSubring₂ E') B').range.matrix
  have ex (v) : ∃ u ∈ A, ∃ w ∈ A, u * w = 1 ∧ IsResiduallyTrivial u ∧ u.map b'.f = γ v := by
    let u : Mat n (IntegerSubring₂ E') := .of fun i k => ⟨_, m v i k, DomainFamilyAlgebra.norm_le (hγ v) i k⟩
    have r : IsResiduallyTrivial u := DomainFamilyAlgebra.isResiduallyTrivial_of_norm_lt_one rfl (hγ v)
    refine ⟨u.map (algebraMap _ _), fun _ _ => ⟨_, rfl⟩, u⁻¹.map (algebraMap _ _), fun _ _ => ⟨_, rfl⟩, ?_, DomainFamilyAlgebra.res_map _ r, DomainFamilyAlgebra.map_const b' u⟩
    rw [← Matrix.map_mul, u.mul_nonsing_inv (.of_map (IsLocalRing.residue _) _ (by rw [RingHom.map_det, RingHom.mapMatrix_apply, DomainFamilyAlgebra.res_iff.1 r, Matrix.det_one]; exact isUnit_one))]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  choose u hu w hw inv r eu using ex
  have inv' {R : Type} [CommRing R] (g : B' →+* R) (v) : (w v).map g * (u v).map g = 1 := by rw [← Matrix.map_mul, mul_eq_one_comm.1 (inv v)]; simp
  have mb (x : Mat n B) : (x.map i).map b'.f = x.map b.f := Matrix.ext fun _ _ => hb _
  refine ⟨E', B', ⟨fun g => (P.x g).map i, fun v k => i (P.η v k), fun v => (P.j v).map i * u v, fun v g => w v * (P.c v g).map i * u v⟩, b',
    ⟨s.rep.map i loc, fun v => ?_, fun g h => by simp [s.unr g h], fun v => ?_, fun v k => by simpa using s.η_res v k, fun v h => by ext; simp [s.η_zero v h], fun v => ?_, fun v g => ?_⟩,
    Sol.ext (funext fun _ => mb _) (funext₂ fun _ _ => hb _) (funext fun v => ?_) (funext₂ fun v g => ?_),
    fun v g => A.mul_mem (A.mul_mem (hw v) fun a k => ?_) (hu v), f', hf', fun g => .trans (Matrix.ext fun _ _ => ef _) (hx g), fun v h k => (ef _).trans (hη v h k)⟩
  · have l := (s.comp v).map i loc
    have k (x : Mat n B') : IsCont B' fun _ : Dec v.1 => x := DomainFamilyAlgebra.isCont_mat.2 fun _ _ => isCont_self_iff.2 (by simp)
    exact ⟨fun _ _ => by simp only [l.mul, mul_assoc, ← mul_assoc (u v) (w v), inv, one_mul], ((k _).mul l.cont).mul (k _),
      fun g => by simp only [DomainFamilyAlgebra.res_iff, Matrix.map_mul, DomainFamilyAlgebra.res_iff.1 (l.res g), mul_one, inv']⟩
  · have k (a : B) (x : Mat n B) : i.mapMatrix (a • x) = i a • i.mapMatrix x := by ext; simp
    have := congrArg i.mapMatrix (s.chart v)
    simp only [map_add, map_one, map_sum, k, map_pow, map_sub] at this; exact this
  · simp only [DomainFamilyAlgebra.res_iff, Matrix.map_mul, DomainFamilyAlgebra.res_iff.1 (r v), DomainFamilyAlgebra.res_iff.1 (DomainFamilyAlgebra.res_map i (s.j_res v)), mul_one]
  · dsimp only; rw [← mul_assoc, ← Matrix.map_mul, s.frame]; simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (u v) (w v), inv, one_mul]
  · simp only [Sol.map, Matrix.map_mul, mb, eu, Pi.mul_apply]
  · simp only [Sol.map, Matrix.map_mul, mb] at e ⊢; rw [mul_assoc, eu, e, ← eu, ← mul_assoc, inv', one_mul]
  · obtain ⟨x, h⟩ := const v g a k; rw [Matrix.map_apply, ← h]; exact hi x

theorem DetTrivialOnTorsion.of_pt {E₁ : ImagQuad p} {F : Fld E₁} {E : PField p} {B : Dom E} {c : Cmp F n B} (hc : ∀ v, IsLift (c v)) (b : B.Pt)
    (h : DetTrivialOnTorsion fun v g => (c v g).map b.f) : DetTrivialOnTorsion c := by
  intro v g t
  have res (g) : (c v g).det - 1 ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, RingHom.map_det, RingHom.mapMatrix_apply, DomainFamilyAlgebra.res_iff.1 ((hc v).res g)]; simp
  have un (g) : IsUnit (c v g).det := by simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (res g) :)
  let j (s : v.1.D) : Dec v.1 := ⟨⟨s, s.2.2⟩, s.2.1⟩
  have cj : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let χ : v.1.D →* B := (Units.coeHom B).comp (.mk' (fun s => (un (j s)).unit) fun s t => Units.ext ((congrArg _ ((hc v).mul (j s) (j t))).trans (Matrix.det_mul ..)))
  have ker (k : ℕ) : clKer v.1.D Set.univ ≤ ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal B ^ (k + 1))).toMonoidHom.comp χ).ker := by
    refine sInf_le ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, by rw [← MonoidHom.ker_toHomUnits]; exact Abelianization.commutator_subset_ker _, ⟨k, fun s => ?_⟩, by simp [inertiaOff]⟩
    · filter_upwards [(cj.tendsto 1).eventually (isCont_self_iff.1 (.det (DomainFamilyAlgebra.isCont_mat.1 (hc v).cont)) (k + 1) (j 1))] with s (m : χ s - χ 1 ∈ _)
      simpa using Ideal.Quotient.eq.2 m
    · simpa using SModEq.idealQuotientMk.1 (SModEq.pow_pow_add_one (p := p) (I := IsLocalRing.maximalIdeal B) (x := χ s) B.p_nonunit (SModEq.sub_mem.2 (res (j s))) k)
  obtain ⟨m, pos, z⟩ := t.2.exists_pow_eq_one
  let s : v.1.D := ⟨g.1, g.2, g.1.2⟩
  rw [cl, dif_pos s.2, ← map_pow] at z
  have one : χ s ^ m = 1 := (IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal B)).2 fun k => SModEq.sub_mem.2 <| by
    simpa using Ideal.pow_le_pow_right k.le_succ ((Ideal.Quotient.eq (x := χ (s ^ m)) (y := 1)).1 (ker k ((QuotientGroup.eq_one_iff _).1 z)))
  have e : b.f (χ s) = 1 := (b.f.map_det _).trans (h v g t)
  rw [← sub_eq_zero, ← geom_sum_mul] at one
  exact sub_eq_zero.1 ((mul_eq_zero.1 one).resolve_left fun z => by simpa [e, pos.ne'] using congrArg b.f z)

end ArtinAllFields.EF.EveryFieldAutomorphy
