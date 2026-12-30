import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.MarkedExtensionOfPuncturedCurve

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (stabilisesValuationRing)

theorem exists_root_mem_iff_fixes_of_stabilises {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]
    {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1) {t : M}
    (ht : IsUnif V t) (N : Subgroup (Ω ≃ₐ[M] Ω)) [N.Normal] (hN : IsOpen (N : Set (Ω ≃ₐ[M] Ω))) :
    ∃ (d : ℕ) (r : Ω), 0 < d ∧ r ≠ 0 ∧ r ^ d = algebraMap M Ω t ∧ ∀ δ, stabilisesValuationRing O δ → (δ ∈ N ↔ δ r = r) := by
  have : Finite (_ ⧸ N) := N.quotient_finite_of_isOpen hN
  have hn : 0 < Nat.card (_ ⧸ N) := Nat.card_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 ht.1 hr.symm
  obtain ⟨ν, ζ, -, h2, -, h4⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.stabiliser_cyclic_mod_open_subgroup hO ht N hN hn hr
  obtain ⟨c, hc⟩ := orderOf_dvd_natCard (QuotientGroup.mk' N ν)
  rw [mul_comm] at hc
  have h5 := h2.pow hn hc
  refine ⟨_, r ^ c, orderOf_pos (QuotientGroup.mk' N ν), pow_ne_zero _ hr0, by rw [← pow_mul, ← hc, hr], fun δ hδ => ?_⟩
  obtain ⟨i, a1, a2⟩ := h4 δ hδ
  have a3 : QuotientGroup.mk' N δ = QuotientGroup.mk' N ν ^ i := by rw [← map_pow]; exact QuotientGroup.eq.2 a1
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, a3, ← orderOf_dvd_iff_pow_eq_one, ← h5.pow_eq_one_iff_dvd, map_pow, a2, mul_pow,
    mul_eq_right₀ (pow_ne_zero _ hr0), ← map_pow, map_eq_one_iff _ (algebraMap k Ω).injective, pow_right_comm]
theorem carriesPlace_mul {C : FunctionFieldGaloisData} {γ γ' : C.G} {V V' W} (h : carriesPlace₅ γ V V') (h' : carriesPlace₅ γ' V' W) : carriesPlace₅ (γ' * γ) V W := fun z z' e => by
  obtain ⟨y, hy⟩ := exists_apply_algebraMap_eq_algebraMap γ z
  exact (h z y hy).trans (h' y z' (by rw [← hy]; exact e))
theorem placeValuationRingLemma_holds : PlaceValuationRingLemma := by
  intro p _ C V O hO
  have := puncturedCurve_functionField_charZero C
  have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap C.M C.Ω).injective
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  have := AbsoluteGrothendieck.CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ C.M C.Ω
  have hV : ∀ z, z ∈ V.1 ↔ algebraMap C.M C.Ω z ∈ O := fun z => by rw [← hO]; rfl
  refine ⟨fun γ => ?_, fun γ δ U a hγ hδ u1 u2 u3 => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, z ∉ V.1 := by
      by_contra h
      exact V.2.2 (eq_top_iff.2 fun z _ => not_not.1 fun k => h ⟨z, k⟩)
    let T := MulAction.stabilizer C.G (algebraMap C.M C.Ω z)
    have : Finite (_ ⧸ T) := T.quotient_finite_of_isOpen (AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq _ _)
    obtain ⟨m, hm, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero T.index_ne_zero_of_finite γ
    choose f hf using fun j : ℕ => exists_carriesPlace₂ ((γ ^ m) ^ j) V
    obtain ⟨i, j, ij, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f) (t := {W : Place C.k C.M | z ∉ W.1}) (fun j k => hz ((hf j z z (T.pow_mem h2 j)).2 k))
      (AbsoluteGrothendieck.ClassGroupPTorsion.C.finite_setOf_poles₃ z)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt ij
    have h3 := carriesPlace_mul (hf (i + j + 1)) (e ▸ carriesPlace_inv (hf i))
    rw [add_assoc, pow_add, inv_mul_cancel_left, ← pow_mul] at h3
    obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := C.M) O (O.comap (γ ^ (m * (j + 1))).toRingEquiv.toRingHom) fun x => by
      obtain ⟨y, hy⟩ := exists_apply_algebraMap_eq_algebraMap (γ ^ (m * (j + 1))) x
      change _ ↔ (γ ^ (m * (j + 1))) _ ∈ O
      rw [hy, ← hV, ← hV]
      exact h3 x y hy
    exact ⟨_, δ, by positivity, hδ⟩
  let _ : Algebra C.k C.Ω := ((algebraMap C.M C.Ω).comp (algebraMap C.k C.M)).toAlgebra
  have : IsScalarTower C.k C.M C.Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  obtain ⟨d, r, d0, r0, hr, H⟩ := exists_root_mem_iff_fixes_of_stabilises hO ht (U.comap (geometricGaloisInclusion₃ C)) (u1.preimage (continuous_puncturedCurve_res C))
  have tr : carriesPlace₅ γ V V := fun z z' e => by rw [hV, hV, ← e]; exact hγ _
  obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
  have hI := inertia_conj_of_carriesPlace O hγ hδ tr (hc δ)
  obtain ⟨w, -, hw⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_rootOfUnity_mul_of_pow_eq (k := C.k) d0 r0 (s := δ r) (by rw [← map_pow, hr, AlgEquiv.commutes])
  have sp : ∀ n : ℕ, stabilisesValuationRing O (δ ^ n) := fun n => (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationRingStabiliser O).pow_mem hδ.2 n
  have w1 : algebraMap C.k C.Ω w ^ p ^ a = 1 := by
    have := (H _ (sp _)).1 (by rw [Subgroup.mem_comap, map_pow]; exact u3)
    rw [AbsoluteGrothendieck.CurveSurfaceGroup.pow_apply_eq_algebraMap_pow_mul hw, map_pow] at this
    exact (mul_eq_right₀ r0).1 this
  obtain ⟨y, rfl⟩ := γ.surjective r
  obtain ⟨t', ht'⟩ := exists_apply_algebraMap_eq_algebraMap γ⁻¹ t
  have h1 : y ^ d = algebraMap _ _ t' := by rw [← ht', ← hr, ← map_pow]; exact (γ.symm_apply_apply _).symm
  have u' := isUniformiser_of_carriesPlace (carriesPlace_inv tr) ht' ht
  have h2 : δ (y / γ y) = y / γ y := AbsoluteGrothendieck.CurveSurfaceGroup.inertia_fixes_root_of_dvd_ord hO hδ.2 d0 (div_ne_zero u'.1 ht.1)
    (by rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_div V u'.1 ht.1, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_unif V ht, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_unif V u', sub_self]; exact dvd_zero _) (by rw [div_pow, h1, hr, map_div₀])
  have h3 : δ y = algebraMap C.k C.Ω w * y := by
    have e : y = y / γ y * γ y := (div_mul_cancel₀ _ r0).symm
    conv_lhs => rw [e, map_mul, h2, hw, mul_left_comm, ← e]
  set m := (PadicInt.toZModPow a (cy p C.L C.Ω γ : ℤ_[p])).val
  have h4 : c δ (γ y) = (δ ^ m) (γ y) := by
    rw [apply_apply_of_geometricGaloisInclusion_eq_conj (hc δ), h3, map_mul, AbsoluteGrothendieck.CurveSurfaceGroup.pow_apply_eq_algebraMap_pow_mul hw, map_pow]
    congr 1
    exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut C.G C.Ω γ) _ w1
  have h5 := (H ((δ ^ m)⁻¹ * c δ) (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.stabilisesValuationRing_mul (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.stabilisesValuationRing_inv (sp m)) hI.2)).2 (by
    rw [AlgEquiv.mul_apply, h4]; exact (δ ^ m).symm_apply_apply _)
  rw [Subgroup.mem_comap, map_mul, map_inv, map_pow, hc] at h5
  exact u2.mem_comm h5
end ProPGrothendieck.CuspidalExtension
