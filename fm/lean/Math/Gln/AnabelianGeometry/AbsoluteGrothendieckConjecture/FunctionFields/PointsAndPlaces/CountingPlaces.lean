import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces.PlaceOfEmbedding

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

variable (F') in
def pt_t (c : k') : F' :=
  algebraMap (RatFunc k') F' (algebraMap (Polynomial k') (RatFunc k') (Polynomial.X - Polynomial.C c))

theorem pt_t_ne (c : k') : pt_t F' c ≠ 0 := by
  rw [pt_t, Ne, map_eq_zero_iff _ (algebraMap (RatFunc k') F').injective]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)

theorem dx_coordinate_sub_const_eq_one (c : k') : dx k' F' (pt_t F' c) = 1 := by
  rw [pt_t, extendsRatFuncDeriv_dx, ratDeriv_algebraMap_thm, Polynomial.derivative_X_sub_C, map_one, map_one]

theorem pt_res_t {c : k'} {V' : Place k' F'} (_hlt : V'.1.valuation (pt_t F' c) < 1) :
    placeResidue V' (pt_t F' c)⁻¹ = (ord V' (pt_t F' c) : k') := by
  obtain ⟨t0, ht0⟩ := exists_isUnif_thm V'
  have ht : pt_t F' c ≠ 0 := pt_t_ne c
  have htn : t0 ^ ord V' (pt_t F' c) ≠ 0 := zpow_ne_zero _ ht0.1
  have hu0 : pt_t F' c / t0 ^ ord V' (pt_t F' c) ≠ 0 := div_ne_zero ht htn
  have hu : ord V' (pt_t F' c / t0 ^ ord V' (pt_t F' c)) = 0 := by
    rw [ord_div V' ht htn, ord_zpow, ord_unif V' ht0]; ring
  have hum : pt_t F' c / t0 ^ ord V' (pt_t F' c) ∈ V'.1 := (mem_iff_ord V' _).2 (le_of_eq hu.symm)
  have hu1 : V'.1.valuation (pt_t F' c / t0 ^ ord V' (pt_t F' c)) = 1 := by
    rw [ord_spec V' ht0 hu0, hu, zpow_zero]
  have h := resF_dlog_uniformiser_zpow_mul_unit V' ht0 hum hu1 (ord V' (pt_t F' c))
  rw [mul_div_cancel₀ _ htn, dx_coordinate_sub_const_eq_one, one_div] at h
  exact h

theorem pt_sum_ord (c : k') :
    ∑ V' ∈ (finite_liesOver_thm (F := F') (Polynomial.monic_X_sub_C c)
      (Polynomial.irreducible_X_sub_C c)).toFinset, (ord V' (pt_t F' c) : k') =
      (Module.finrank (RatFunc k') F' : k') := by
  have h := sum_placeResidue_liesOver (F := F') (Polynomial.monic_X_sub_C c)
    (Polynomial.irreducible_X_sub_C c) (pt_t F' c)⁻¹
  have htr : Algebra.trace (RatFunc k') F' (pt_t F' c)⁻¹ =
      algebraMap (Polynomial k') (RatFunc k') (Polynomial.C (Module.finrank (RatFunc k') F' : k')) /
        algebraMap (Polynomial k') (RatFunc k') ((Polynomial.X - Polynomial.C c) ^ 1) := by
    rw [pt_t, ← map_inv₀, Algebra.trace_algebraMap, pow_one, nsmul_eq_mul, div_eq_mul_inv, map_natCast,
      map_natCast]
  rw [htr, res_X_sub_C_div_pow_thm c _ le_rfl, Nat.sub_self, Polynomial.hasseDeriv_zero,
    LinearMap.id_apply, Polynomial.eval_C] at h
  rw [← h]
  refine Finset.sum_congr rfl fun V' hV' => ?_
  have hlt0 := (Set.Finite.mem_toFinset _).1 hV'
  have hlt : V'.1.valuation (pt_t F' c) < 1 := hlt0
  exact (pt_res_t hlt).symm

theorem pt_iota_sub (hι : IsConstExt k k' ι) (c : k') :
    ι (algebraMap (RatFunc k) F RatFunc.X) - algebraMap k' F' c = pt_t F' c := by
  rw [pt_t, map_sub, map_sub, RatFunc.algebraMap_X, pt_iota_X hι,
    IsScalarTower.algebraMap_apply k' (RatFunc k') F',
    IsScalarTower.algebraMap_apply k' (Polynomial k') (RatFunc k'), Polynomial.algebraMap_eq]

open Classical in
theorem pt_core (hι : IsConstExt k k' ι) (φ0 : F →ₐ[k] k') :
    (∀ V' : Place k' F', V'.1.valuation (pt_t F' (φ0 (algebraMap (RatFunc k) F RatFunc.X))) < 1 →
      ord V' (pt_t F' (φ0 (algebraMap (RatFunc k) F RatFunc.X))) = 1) ∧
    ∀ V1 V2 : Place k' F', IsVal ι V1 φ0 → IsVal ι V2 φ0 → V1 = V2 := by
  set x := algebraMap (RatFunc k) F RatFunc.X with hx
  set c := φ0 x with hc
  set n := Module.finrank (RatFunc k') F' with hn
  have hfin := finite_liesOver_thm (F := F') (Polynomial.monic_X_sub_C c) (Polynomial.irreducible_X_sub_C c)
  let _ : Algebra (RatFunc k) k' := (φ0.toRingHom.comp (algebraMap (RatFunc k) F)).toAlgebra
  have _ : IsScalarTower k (RatFunc k) k' := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap k k' a = φ0 (algebraMap (RatFunc k) F (algebraMap k (RatFunc k) a))
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes])
  have hV : ∀ ψ : F →ₐ[RatFunc k] k', ∃ V' : Place k' F', IsVal ι V' (ψ.restrictScalars k) :=
    fun ψ => pt_exists hι _
  choose P hP using hV
  have hPx : ∀ ψ : F →ₐ[RatFunc k] k', (ψ.restrictScalars k) x = c := by
    intro ψ
    show ψ (algebraMap (RatFunc k) F RatFunc.X) = φ0 x
    rw [AlgHom.commutes]
    rfl
  have hmemS : ∀ V' : Place k' F', V'.1.valuation (pt_t F' c) < 1 → V' ∈ hfin.toFinset :=
    fun V' h => (Set.Finite.mem_toFinset _).2 h
  have hPS : ∀ ψ, P ψ ∈ hfin.toFinset := by
    intro ψ
    apply hmemS
    have := hP ψ x
    rw [hPx, pt_iota_sub hι] at this
    exact this
  have hPinj : Function.Injective P := fun ψ1 ψ2 h => by
    have h2 := hP ψ2
    rw [← h] at h2
    exact AlgHom.restrictScalars_injective k (pt_isVal_eq (hP ψ1) h2)
  have hcard : Fintype.card (F →ₐ[RatFunc k] k') = n := by rw [AlgHom.card, hn, hι.deg]
  have hge : ∀ V' ∈ hfin.toFinset, 1 ≤ ord V' (pt_t F' c) := by
    intro V' hV'
    have hlt0 := (Set.Finite.mem_toFinset _).1 hV'
    have hlt : V'.1.valuation (pt_t F' c) < 1 := hlt0
    exact ((val_lt_one_iff V' _).1 hlt).resolve_left (pt_t_ne c)
  have hsumZ : ∑ V' ∈ hfin.toFinset, ord V' (pt_t F' c) = n := by
    have := pt_sum_ord (F' := F') c
    rw [← Int.cast_sum] at this
    exact_mod_cast this
  have hSle : (hfin.toFinset.card : ℤ) ≤ n := by
    have := Finset.card_nsmul_le_sum hfin.toFinset (fun V' => ord V' (pt_t F' c)) 1 hge
    rw [hsumZ, nsmul_eq_mul, mul_one] at this
    exact this
  have hSge : n ≤ hfin.toFinset.card := by
    rw [← hcard, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn P (by intro ψ _; exact hPS ψ) (hPinj.injOn)
  have himg : Finset.univ.image P = hfin.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro V' hV'
      obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hV'
      exact hPS ψ
    · rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, hcard]
      omega
  have hsurj : ∀ V' ∈ hfin.toFinset, ∃ ψ, P ψ = V' := by
    intro V' hV'
    rw [← himg] at hV'
    obtain ⟨ψ, -, h⟩ := Finset.mem_image.1 hV'
    exact ⟨ψ, h⟩
  refine ⟨fun V' hV' => ?_, fun V1 V2 h1 h2 => ?_⟩
  · have hV'S := hmemS V' hV'
    have hz : ∑ W ∈ hfin.toFinset, (ord W (pt_t F' c) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsumZ, Finset.sum_const, nsmul_eq_mul, mul_one]
      omega
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun W hW => by linarith [hge W hW])).1 hz V' hV'S
    linarith
  · have hS : ∀ W : Place k' F', IsVal ι W φ0 → W ∈ hfin.toFinset := by
      intro W hW
      apply hmemS
      have := hW x
      rw [pt_iota_sub hι] at this
      exact this
    obtain ⟨ψ1, rfl⟩ := hsurj V1 (hS V1 h1)
    obtain ⟨ψ2, rfl⟩ := hsurj V2 (hS V2 h2)
    have e1 := pt_isVal_eq (hP ψ1) h1
    have e2 := pt_isVal_eq (hP ψ2) h2
    rw [AlgHom.restrictScalars_injective k (e1.trans e2.symm)]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
