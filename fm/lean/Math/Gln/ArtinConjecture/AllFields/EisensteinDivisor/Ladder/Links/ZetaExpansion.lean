import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Graph
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Divisibility
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}
variable {ι : Type} {v : ι → F.Prime} {τ φ : ι → F.G}

structure Adds (U T : F.Lev) (v : ι → F.Prime) (τ φ : ι → F.G) : Prop where
  inj : v.Injective
  deep : ∀ i, Marked.IsDeep ⟨(v i).place, τ i, φ i⟩ F.G
  notMem : ∀ i, (v i).place ∉ U
  mem : ∀ w, w ∈ T ↔ w ∈ U ∨ ∃ i, F.prime w = v i

theorem Adds.le (h : Adds U T v τ φ) : U ≤ T := fun w a => (h.mem w).2 (.inl a)

theorem lower_toCl (l : U ≤ T) (g) : Lev.lower l (T.toCl g) = U.toCl g := congrArg U.toCl (Subtype.ext (by simp))

theorem Adds.ker_le (h : Adds U T v τ φ) {A : Type} [CommRing A] [PComplete p A] {I : Ideal (Iwasawa A T.LevelClassGroup)}
    (hI : ∀ i, of A (T.toCl (τ i)) - 1 ∈ I) : RingHom.ker (push A (Lev.lower h.le)) ≤ I := by
  have := (augIdeal_le (s := Set.range fun i => T.toCl (τ i))).2 (Set.forall_mem_range.2 hI)
  rw [← augIdeal_topologicalClosure] at this
  set H := (Subgroup.closure (Set.range fun i => T.toCl (τ i))).topologicalClosure
  have c : IsClosed (H : Set T.LevelClassGroup) := isClosed_closure
  rw [ker_push, augIdeal_le]
  refine fun g hg => augIdeal_le.1 this g (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le H).2 ?_) c ((Cl.ker_map F.K h.le).le hg))
  rintro _ ⟨w, a, x, hx, rfl⟩
  obtain ⟨i, e⟩ := ((h.mem w).1 a.1).resolve_left a.2
  let m : F.G := ⟨_, F.mover_mem w⟩
  obtain ⟨y, hy, e⟩ := (h.deep i).isTau.I_le (H := (H.comap T.toCl.toMonoidHom).map F.G.subtype) (h.deep i).moving
    (F.K.isClosed.isClosedMap_subtype_val _ (c.preimage T.toCl.continuous)) ⟨τ i, subset_closure (Subgroup.subset_closure ⟨i, rfl⟩), rfl⟩
    (Subgroup.mem_inf.2 ⟨by simpa [← e, ← F.mover_smul, m, Place.mem_I_smul, mul_assoc] using hx.1, (m * ⟨x, hx.2⟩ * m⁻¹).2⟩)
  rw [Subtype.ext e, SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at hy
  rwa [cl_of_mem hx.2]

theorem Adds.euler [Fintype ι] (h : Adds U T v τ φ) : Associated (down h.le T.zeta) ((∏ i, (of ℤ_[p] (U.toCl (φ i)) - 1)) * U.zeta) := by
  have : CA.IsCNL ℤ_[p] := {}
  refine ((C.isSys_xi (W := ℤ_[p]) F.odd F.le).lower_prod (T := T.set) (φ := φ) U.isLevel h.notMem
    (fun i j g a e => h.inj (by simpa [a] using congrArg F.prime e)) (fun i => (h.deep i).isFrob) .univ ?_ h.le).trans
    ((Associated.prod _ _ _ fun i _ => ⟨-1, by simp⟩).mul_right _)
  ext w
  simp only [Lev.mem_set, h.mem, Set.mem_union, Set.mem_iUnion, Place.prime, ← F.prime_eq_iff]; simp

theorem Adds.zeta_mem (h : Adds U T v τ φ) (i) {I : Ideal T.Λ} (a : of ℤ_[p] (T.toCl (τ i)) - 1 ∈ I) (b : of ℤ_[p] (T.toCl (φ i)) - 1 ∈ I) : T.zeta ∈ I := by
  let V : F.Lev := ⟨T.set \ (v i).place.prime F.G, T.isLevel.toIsPrimeSet.diff (Place.isPrimeSet_prime _ _).stable, fun w hw =>
    ⟨T.isLevel.pPlaces_subset hw, by rintro ⟨g, -, rfl⟩; exact h.notMem i (U.isLevel.pPlaces_subset (by simpa using hw))⟩⟩
  have m w : w ∈ V ↔ w ∈ T ∧ F.prime w ≠ v i := by rw [← F.prime_place (v i), Ne, F.prime_eq_iff]; rfl
  clear_value V
  have k : Adds V T (fun _ : Unit => v i) (fun _ => τ i) fun _ => φ i := ⟨fun _ _ _ => rfl, fun _ => h.deep i, by simp [m], fun w => by
    have := fun e => (h.mem w).2 (.inr ⟨i, e⟩); simp only [m, exists_const]; tauto⟩
  obtain ⟨r, e⟩ := (dvd_mul_right _ _).trans k.euler.symm.dvd
  obtain ⟨r, rfl⟩ := push_surjective (A := ℤ_[p]) (φ := Lev.lower k.le) (Cl.map_surjective _ _) r
  exact (I.sub_mem_iff_left (I.mul_mem_right r b)).1 (k.ker_le (fun _ => a) ((RingHom.sub_mem_ker_iff _).2 (e.trans (by simp [lower_toCl k.le]))))

variable (S) in
def dash : S.Λ →+ S.Λ := .mk' (fun μ => S.int ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) F.dε) fun _ _ => by
  rw [map_add]; exact moment_add_left _ _ Lev.isFn_dε.continuous

theorem derivative_mul₂ (μ ν) : dash S (μ * ν) = dash S μ * ν + (μ + F.q * dash S μ) * dash S ν := by
  simp only [dash, AddMonoidHom.mk'_apply, map_mul, Lev.int_dε_mul, Pt.aug_taylor]; rfl
theorem derivative_of_eq_zero {g} (h : F.ε g = 1) : dash S (of ℤ_[p] (S.toCl g)) = 0 := by
  have : F.dε (S.out (S.toCl g)) = 0 := by
    obtain ⟨c, e⟩ := Lev.isFn_dε (S := S)
    have := F.ε_eq g
    rw [h, Units.val_one, left_eq_add, mul_eq_zero] at this
    simpa [e] using this.resolve_left F.cast_q_ne_zero
  simpa [this, dash, Lev.int] using moment_taylor_dirac (Lev.isFn_dε (S := S)).continuous (1 : ℤ_[p]) (S.toCl g)
theorem down_derivative₂ (l : U ≤ T) (μ) : down l (dash T μ) = dash U (down l μ) := by
  refine (Lev.map_int _ Lev.isFn_dε _).trans ?_
  rw [← Pt.taylor_apply, ← Lev.int_lower Lev.isFn_dε l]
  exact congr(U.int ($((Pt.univ ℤ_[p] U.LevelClassGroup).taylor_pull (Lev.lower l)) μ) F.dε).symm

theorem exists_retract {Γ σ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [DecidableEq σ] {g : σ → Γ} (h : IsFreeFamily p g) (i) :
    ∃ π : Iwasawa ℤ_[p] Γ →+* Iwasawa ℤ_[p] Γ, (∀ j, π (of _ (g j)) = if j = i then 1 else of _ (g j)) ∧ ∀ r, of _ (g i) - 1 ∣ r - π r := by
  obtain ⟨a, a1, a0⟩ := h i
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_zpow (p := p) (g i)
  have e x : (ContinuousMonoidHom.id Γ / f.comp a) x = x / f (a x) := by first | rfl | simp | exact (div_eq_mul_inv _ _).symm
  refine ⟨(push ℤ_[p] (.id Γ / f.comp a)).toRingHom, fun j => ?_, fun r => ?_⟩
  · by_cases c : j = i <;> simp [e, c, a1, a0, hf]
  have m (t : ℤ_[p]) : f (.ofAdd t) ∈ (Subgroup.closure {g i}).topologicalClosure :=
    PadicInt.denseRange_natCast.induction_on t (isClosed_closure.preimage (f.continuous.comp continuous_ofAdd)) fun n => by
      rw [← nsmul_one, ofAdd_nsmul, map_pow, hf]; exact subset_closure (pow_mem (Subgroup.mem_closure_singleton_self _) _)
  have := (Pt.univ ℤ_[p] Γ).pull_sub_mem (φ := .id Γ) (ψ := .id Γ / f.comp a) (J := augIdeal ℤ_[p] {g i}) (fun x => by
    have := Ideal.mul_mem_left _ (of ℤ_[p] (x / f (a x))) (augIdeal_le.1 (augIdeal_topologicalClosure {g i}).le (f (a x)) (m (a x).toAdd))
    rwa [mul_sub, ← map_mul, div_mul_cancel, mul_one, ← e] at this) r
  rwa [Pt.pull_id, augIdeal, Set.image_singleton, Ideal.mem_span_singleton] at this

theorem Adds.exists_form [Fintype ι] [DecidableEq ι] (h : Adds U T v τ φ) (fr : IsFreeFamily p (Sum.elim (fun i => T.toCl (τ i)) fun i => T.toCl (φ i)))
    (nz : ∀ i, of ℤ_[p] (U.toCl (φ i)) - 1 ∈ nonZeroDivisors U.Λ) : ∃ c c' : Finset ι → T.Λ,
    T.zeta = ∑ J, c J * ((∏ i ∈ J, (of _ (T.toCl (τ i)) - 1)) * ∏ i ∈ Jᶜ, (of _ (T.toCl (φ i)) - 1)) ∧
    T.zeta' = ∑ J, c' J * ((∏ i ∈ J, (of _ (T.toCl (τ i)) - 1)) * ∏ i ∈ Jᶜ, (of _ (T.toCl (φ i)) - 1)) ∧
    ∀ I : Ideal U.Λ, down h.le (c ∅) ∈ I → down h.le (c' ∅) ∈ I → U.zeta ∈ I ∧ U.zeta' ∈ I := by
  choose π e d using exists_retract fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at e d
  obtain ⟨c, hc⟩ := exists_expansion (x := fun i => of ℤ_[p] (T.toCl (φ i)) - 1) (y := fun i => of ℤ_[p] (T.toCl (τ i)) - 1) (z := T.zeta)
    (fun i => (π (.inr i)).comp (π (.inl i)))
    (fun i r => by
      obtain ⟨a, ha⟩ := d.1 i r; obtain ⟨b, hb⟩ := d.2 i (π (.inl i) r)
      exact Ideal.mem_span_pair.2 ⟨a, b, by rw [RingHom.comp_apply]; linear_combination -ha - hb⟩)
    (fun i j ne => by simp [e, ne]) fun i => h.zeta_mem i (I := RingHom.ker _) (by simp [e]) (by simp [e])
  have z (J : Finset ι) {g : ι → F.G} (hg : ∀ i, ↑(g i) ∈ (v i).place.D) : dash T (∏ i ∈ J, (of ℤ_[p] (T.toCl (g i)) - 1)) = 0 := by
    have o : dash T 1 = 0 := by simpa using derivative_of_eq_zero (S := T) (map_one F.ε)
    exact Finset.prod_induction _ (dash T · = 0) (fun a b x y => by simp [derivative_mul₂, x, y]) o fun i _ => by
      rw [map_sub, o, derivative_of_eq_zero ((h.deep i).deep.2 ⟨hg i, (g i).2⟩), sub_self]
  refine ⟨c, fun J => dash T (c J), hc, (congrArg (dash T) hc).trans ?_, fun I a b => ?_⟩
  · simp [derivative_mul₂, z _ (g := τ) fun i => Place.I_le_D _ (h.deep i).isTau.1.1, z _ (g := φ) fun i => (h.deep i).isFrob.mem_D]
  obtain ⟨u, hu⟩ := h.euler
  have l g : down h.le (of _ (T.toCl g)) = of _ (U.toCl g) := by simp [down, lower_toCl h.le]
  have t i : U.toCl (τ i) = 1 := toCl_inertia (h.notMem i) (h.deep i).isTau.1.1
  have : U.zeta = u * down h.le (c ∅) := (mul_cancel_left_mem_nonZeroDivisors (prod_mem (t := .univ) fun i _ => nz i)).1 (by
    rw [← hu, hc]; simp [l, t, zero_pow_eq]; ring)
  change _ ∧ dash U U.zeta ∈ I
  rw [this, derivative_mul₂, ← down_derivative₂]
  exact ⟨I.mul_mem_left _ a, add_mem (I.mul_mem_left _ a) (I.mul_mem_left _ b)⟩

end ArtinAllFields.EisensteinLadder.LinkLocus
