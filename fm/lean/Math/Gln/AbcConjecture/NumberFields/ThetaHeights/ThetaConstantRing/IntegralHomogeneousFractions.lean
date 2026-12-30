module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Normalisation

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

open MvPolynomial DirectSum IsLocalization

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {σ : Type} (w : σ → ℕ)

private noncomputable def weightScaling (c : ℚ) : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  (toAlgebra ℚ (fun m ↦ weightedHomogeneousSubmodule ℚ w m)
    (fun m ↦ c ^ m • (weightedHomogeneousSubmodule ℚ w m).subtype)
    (by simp [SetLike.coe_gOne])
    (fun a b ↦ by
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, SetLike.coe_gMul, pow_add]
      rw [smul_mul_smul_comm])).comp
    (decomposeAlgEquiv (weightedHomogeneousSubmodule ℚ w)).toAlgHom

private lemma weightScaling_of_isWeightedHomogeneous (c : ℚ) {m : ℕ} {P : MvPolynomial σ ℚ}
    (hP : P.IsWeightedHomogeneous w m) : weightScaling w c P = c ^ m • P := by
  have hmem : P ∈ weightedHomogeneousSubmodule ℚ w m := hP
  simp only [weightScaling, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    decomposeAlgEquiv_apply, decompose_of_mem _ hmem, toAlgebra_apply]
  exact toSemiring_of
    (fun i ↦ (c ^ i • (weightedHomogeneousSubmodule ℚ w i).subtype).toAddMonoidHom) _ _ m _

private lemma sum_components (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm ↦ h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private lemma weightScaling_apply (c : ℚ) (P : MvPolynomial σ ℚ) :
    weightScaling w c P = ∑ m ∈ P.support.image (Finsupp.weight w),
      c ^ m • weightedHomogeneousComponent w m P := by
  conv_lhs => rw [← sum_components w P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ weightScaling_of_isWeightedHomogeneous w c
    (weightedHomogeneousComponent_isWeightedHomogeneous m P)

private lemma weightScaling_inv {c : ℚ} (hc : c ≠ 0) (P : MvPolynomial σ ℚ) :
    weightScaling w c (weightScaling w c⁻¹ P) = P := by
  have h : (weightScaling w c).comp (weightScaling w c⁻¹) = AlgHom.id ℚ _ := by
    ext s
    have hX := isWeightedHomogeneous_X ℚ w s
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
      weightScaling_of_isWeightedHomogeneous w _ hX, map_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_smul]
  exact DFunLike.congr_fun h P

variable (𝔭 : Ideal (MvPolynomial σ ℚ)) in
private def conductor : Ideal (MvPolynomial σ ℚ) where
  carrier := {P | ∀ y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭), IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y →
    IsInteger (MvPolynomial σ ℚ ⧸ 𝔭) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) * y)}
  add_mem' {P Q} hP hQ y hy := by
    simpa [add_mul] using isInteger_add (hP y hy) (hQ y hy)
  zero_mem' y _ := by simpa using isInteger_zero
  smul_mem' Q P hP y hy := by
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
    exact isInteger_mul ⟨_, rfl⟩ (hP y hy)

private lemma algebraMap_mk_C (𝔭 : Ideal (MvPolynomial σ ℚ)) (q : ℚ) :
    algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (C q)) =
      algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) q := by
  rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
  rfl

private lemma vandermonde_nat (hV : VandermondeComponents) {V : Type} [AddCommGroup V]
    [Module ℚ V] (U : Submodule ℚ V) (T : Finset ℕ) (x : ℕ → V)
    (hx : ∀ c : ℚ, c ≠ 0 → ∑ m ∈ T, c ^ m • x m ∈ U) : ∀ m ∈ T, x m ∈ U := by
  intro m hm
  have := hV ℚ V U (T.image (↑)) (fun i ↦ x i.toNat) (fun c hc ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    simpa using hx c hc) m (Finset.mem_image_of_mem _ hm)
  simpa using this

section Scaling

variable {w} {𝔭 : Ideal (MvPolynomial σ ℚ)}
  (h𝔭 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include h𝔭

private lemma weightScaling_mem (c : ℚ) {P : MvPolynomial σ ℚ} (hP : P ∈ 𝔭) :
    weightScaling w c P ∈ 𝔭 := by
  rw [weightScaling_apply]
  exact Ideal.sum_mem _ fun m _ ↦ Submodule.smul_of_tower_mem _ _ (h𝔭 P hP m)

private noncomputable def quotientScaling (c : ℚ) :
    MvPolynomial σ ℚ ⧸ 𝔭 →ₐ[ℚ] MvPolynomial σ ℚ ⧸ 𝔭 :=
  Ideal.quotientMapₐ 𝔭 (weightScaling w c) fun _ hP ↦ weightScaling_mem h𝔭 c hP

private lemma quotientScaling_mk (c : ℚ) (P : MvPolynomial σ ℚ) :
    quotientScaling h𝔭 c (Ideal.Quotient.mk 𝔭 P) = Ideal.Quotient.mk 𝔭 (weightScaling w c P) :=
  rfl

private lemma quotientScaling_inv {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    quotientScaling h𝔭 c (quotientScaling h𝔭 c⁻¹ a) = a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientScaling_mk, quotientScaling_mk, weightScaling_inv w hc]

private lemma quotientScaling_injective {c : ℚ} (hc : c ≠ 0) :
    Function.Injective (quotientScaling h𝔭 c) := by
  refine Function.LeftInverse.injective (g := quotientScaling h𝔭 c⁻¹) fun a ↦ ?_
  simpa using quotientScaling_inv h𝔭 (inv_ne_zero hc) a

variable [𝔭.IsPrime]

private noncomputable def fractionScaling {c : ℚ} (hc : c ≠ 0) :
    FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (quotientScaling h𝔭 c).toRingHom)
    fun _ _ hab ↦ quotientScaling_injective h𝔭 hc (IsFractionRing.injective _
      (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) hab)

private lemma fractionScaling_algebraMap {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    fractionScaling h𝔭 hc (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) a) =
      algebraMap _ _ (quotientScaling h𝔭 c a) :=
  IsFractionRing.lift_algebraMap _ _

private lemma fractionScaling_inv {c : ℚ} (hc : c ≠ 0) (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :
    fractionScaling h𝔭 hc (fractionScaling h𝔭 (inv_ne_zero hc) y) = y := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ ⧸ 𝔭) y
  simp only [map_div₀, fractionScaling_algebraMap, quotientScaling_inv h𝔭 hc]

private lemma isIntegral_fractionScaling {c : ℚ} (hc : c ≠ 0)
    {y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)} (hy : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (fractionScaling h𝔭 hc y) :=
  hy.map_of_comp_eq (quotientScaling h𝔭 c).toRingHom (fractionScaling h𝔭 hc)
    (RingHom.ext fun a ↦ (fractionScaling_algebraMap h𝔭 hc a).symm)

private lemma weightScaling_mem_conductor {c : ℚ} (hc : c ≠ 0) {P : MvPolynomial σ ℚ}
    (hP : P ∈ conductor 𝔭) : weightScaling w c P ∈ conductor 𝔭 := by
  intro y hy
  obtain ⟨s, hs⟩ := hP _ (isIntegral_fractionScaling h𝔭 (inv_ne_zero hc) hy)
  refine ⟨quotientScaling h𝔭 c s, ?_⟩
  have := congrArg (fractionScaling h𝔭 hc) hs
  rwa [fractionScaling_algebraMap, map_mul, fractionScaling_algebraMap, fractionScaling_inv,
    quotientScaling_mk] at this

end Scaling

theorem integral_homogeneous_fractions_of_holds : IntegralHomogeneousFractionsOf := by
  intro hFin hV σ _ w 𝔭 _ h𝔭 x hx
  have : Algebra.FiniteType ℚ (MvPolynomial σ ℚ ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ ℚ 𝔭) (Ideal.Quotient.mkₐ_surjective ℚ 𝔭)
  have hfin := (hFin ℚ (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).1
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨⟨b, hb⟩, hbt⟩ := exist_integer_multiples (nonZeroDivisors (MvPolynomial σ ℚ ⧸ 𝔭)) t
    (fun y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) ↦
      (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))
  have hbint (y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :
      IsInteger (MvPolynomial σ ℚ ⧸ 𝔭)
        (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) b * (y : FractionRing _)) := by
    have hy : y ∈ Submodule.span _ (t : Set _) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => simpa [Algebra.smul_def] using hbt z hz
    | zero => simpa using isInteger_zero
    | add z z' _ _ h h' => simpa [mul_add] using isInteger_add h h'
    | smul r z _ h =>
      rw [Subalgebra.coe_smul, mul_smul_comm]
      exact isInteger_smul h
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hB : B ∈ conductor 𝔭 := fun y hy ↦ hbint ⟨y, hy⟩
  have hB𝔭 : B ∉ 𝔭 := fun h ↦
    nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hcomp := vandermonde_nat hV ((conductor 𝔭).restrictScalars ℚ)
    (B.support.image (Finsupp.weight w)) (fun m ↦ weightedHomogeneousComponent w m B)
    fun c hc ↦ by
      rw [← weightScaling_apply]
      exact weightScaling_mem_conductor h𝔭 hc hB
  obtain ⟨d, hdT, hd𝔭⟩ : ∃ d ∈ B.support.image (Finsupp.weight w),
      weightedHomogeneousComponent w d B ∉ 𝔭 := by
    by_contra! h
    exact hB𝔭 (sum_components w B ▸ Ideal.sum_mem _ h)
  set h := weightedHomogeneousComponent w d B
  have hhw : h.IsWeightedHomogeneous w d := weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have ha0 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      fun h0 ↦ hd𝔭 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨s₀, hs₀⟩ := hcomp d hdT x hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have hxe : x = ∑ m ∈ P.support.image (Finsupp.weight w),
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h) := by
    rw [← Finset.sum_div, ← map_sum, ← map_sum, sum_components, hs₀,
      mul_div_cancel_left₀ _ ha0]
  refine ⟨h, d, hhw, hd𝔭, P.support.image (Finsupp.weight w),
    fun m ↦ weightedHomogeneousComponent w m P,
    fun m ↦ weightedHomogeneousComponent_isWeightedHomogeneous _ _, hxe, ?_⟩
  let U : Submodule ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    { carrier := {z | IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) z}
      add_mem' := IsIntegral.add
      zero_mem' := isIntegral_zero
      smul_mem' := fun q z hz ↦ by
        change IsIntegral _ (q • z)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
        exact isIntegral_algebraMap.mul hz }
  refine vandermonde_nat hV U _ _ fun c hc ↦ ?_
  have key : ∑ m ∈ P.support.image (Finsupp.weight w), c ^ m •
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h)) = c ^ d • fractionScaling h𝔭 hc x := by
    have hc' : algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) c ≠ 0 := (map_ne_zero _).2 hc
    rw [hxe, map_sum]
    simp only [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_div₀, fractionScaling_algebraMap, fractionScaling_algebraMap, quotientScaling_mk,
      quotientScaling_mk, weightScaling_of_isWeightedHomogeneous w c hhw,
      weightScaling_of_isWeightedHomogeneous w c
        (weightedHomogeneousComponent_isWeightedHomogeneous m P), smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, algebraMap_mk_C, map_pow]
    field_simp
  exact key ▸ U.smul_mem _ (isIntegral_fractionScaling h𝔭 hc hx)

end AbcNumberFields.ThetaHeights.Ring
