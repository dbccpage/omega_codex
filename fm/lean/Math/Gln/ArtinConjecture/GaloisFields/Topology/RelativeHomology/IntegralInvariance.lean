import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.WeightedStokes
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.FundamentalChainIntegral
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FundamentalDomains.SlabUnfolding
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.OrientationInvariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeBoundarySplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGalois.ConeIntegralRelativeDegree

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem act_inj (g : GL (Fin N) K) {x y : X.H} (h : X.act g x = X.act g y) : x = y := by
  have h2 := congrArg (X.act g⁻¹) h
  rwa [← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel, ArtinGaloisProofs.z6quo.act_one, ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel,
    ArtinGaloisProofs.z6quo.act_one] at h2

theorem act_sum {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) (t : Fin d → ℝ) :
    X.act g (∑ i, t i • (σ i).1) = ∑ i, t i • (ArtinGalois.SmallTriangulationOrientation.tr X g σ i).1 := by
  rw [← ArtinGaloisProofs.z6quo.coneActionLinear_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ArtinGaloisProofs.z6quo.coneActionLinear_apply]
  rfl

theorem mem_openSimplexCone_tr_iff {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) (x : X.H) :
    X.act g x ∈ X.openSimplexCone (ArtinGalois.SmallTriangulationOrientation.tr X g σ) ↔ x ∈ X.openSimplexCone σ := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, act_inj X g ?_⟩
    rw [act_sum, h]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, act_sum X g σ t⟩

theorem measurableSet_detProduct_slab (r : ℝ) :
    MeasurableSet {y : X.H | 1 ≤ X.detProduct₂ y * r ∧ X.detProduct₂ y * r ≤ Real.exp 1} := by
  have hm : Measurable fun y : X.H => X.detProduct₂ y * r := (ArtinGaloisProofs.z6quo.continuous_dete₂ X).measurable.mul_const r
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem intInv : IntInv := by
  intro K _ _ N X o c f hS hc hfc hfi hfs g σ
  have hd : 0 < Fintype.card X.ι := ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X
  have hC : ((∀ i, (ArtinGalois.SmallTriangulationOrientation.tr X g σ i).1 ∈ X.cone) ∧ (∀ i j, (ArtinGalois.SmallTriangulationOrientation.tr X g σ i).2 = (ArtinGalois.SmallTriangulationOrientation.tr X g σ j).2)) ↔
      ((∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2)) := by
    simp only [ArtinGalois.SmallTriangulationOrientation.tr, Setup.vertexAction₂, ArtinGaloisProofs.z6quo.act_cone_iff, smul_left_cancel_iff]
  unfold SimplexConeIntegral
  by_cases h : (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2)
  swap
  · rw [if_neg (mt hC.1 h), if_neg h]
  rw [if_pos (hC.2 h), if_pos h, ArtinGalois.SmallTriangulationOrientation.orientInv_holds K N X o g σ]
  congr 1
  have htag : X.tag (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = iK K N g • X.tag σ := by
    unfold Setup.tag
    rw [dif_pos hd, dif_pos hd]
    rfl
  rw [htag]
  set q := X.tag σ with hq
  have hadet : Setup.adet (iK K N g • q).out = Setup.adet (iK K N g * q.out) := by
    have e : iK K N g • q = ((iK K N g * q.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [e, ArtinGaloisProofs.SlabStokes.adet_quotient_out]
  set A := X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet q.out ∧ X.detProduct₂ y * Setup.adet q.out ≤ Real.exp 1} with hA
  have hAc : A ⊆ X.cone := fun y hy => ArtinGaloisProofs.CupFundamentalIntegral.openSimplexCone_sub X hd σ h.1 hy.1
  have hAm : MeasurableSet A := (ArtinGaloisProofs.SlabIntegralUnfolding.openSimplexCone_meas X σ).inter (measurableSet_detProduct_slab X _)
  have himg : X.openSimplexCone (ArtinGalois.SmallTriangulationOrientation.tr X g σ) ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (iK K N g • q).out ∧
      X.detProduct₂ y * Setup.adet (iK K N g • q).out ≤ Real.exp 1} = X.act g '' A := by
    have key : ∀ x ∈ X.cone, X.detProduct₂ (X.act g x) * Setup.adet (iK K N g • q).out = X.detProduct₂ x * Setup.adet q.out :=
      fun x hx => by rw [hadet, ArtinGaloisProofs.SlabStokes.m_act X g hx]
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨X.act g⁻¹ y, ?_, by rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]⟩
      have hy' : X.act g (X.act g⁻¹ y) = y := by rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]
      rw [← hy'] at h1 h2
      have hl := (mem_openSimplexCone_tr_iff X g σ _).1 h1
      have hx := ArtinGaloisProofs.CupFundamentalIntegral.openSimplexCone_sub X hd σ h.1 hl
      refine ⟨hl, ?_⟩
      simp only [Set.mem_ofPred_eq, key _ hx] at h2 ⊢
      exact h2
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(mem_openSimplexCone_tr_iff X g σ x).2 hx.1, ?_⟩
      have h2 := hx.2
      simp only [Set.mem_ofPred_eq, key _ (hAc hx)] at h2 ⊢
      exact h2
  have hder : ∀ x ∈ A, HasFDerivWithinAt (X.act g) (LinearMap.toContinuousLinearMap (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)) A x :=
    fun x _ => (LinearMap.toContinuousLinearMap (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)).hasFDerivAt.hasFDerivWithinAt
  rw [himg, integral_image_eq_integral_abs_det_fderiv_smul volume hAm hder
    (fun x _ y _ hxy => act_inj X g hxy)]
  refine setIntegral_congr_fun hAm fun x hx => ?_
  have hxc := hAc hx
  have hdet : (LinearMap.toContinuousLinearMap (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)).det = ArtinGaloisProofs.z6quo.cc g := by
    rw [← ArtinGaloisProofs.z6quo.det_coneActionLinear X g]
    rfl
  have hf1 : f (X.act g x, iK K N g • q) = f (x, q) := hfi g (x, q)
  simp only [hdet, hf1,
    ArtinGaloisProofs.CupFundamentalIntegral.detProduct_act X g x]
  have hn : (0 : ℝ) < ((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ) :=
    Rat.cast_pos.2 (abs_pos.2 (Algebra.norm_ne_zero_iff.2 (ArtinGaloisProofs.z6quo.det_ne g)))
  have hdp := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hxc
  rw [abs_of_pos (ArtinGaloisProofs.z6quo.cc_pos g), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hn.le hdp.le, Complex.cpow_neg, Complex.cpow_natCast, ArtinGaloisProofs.z6quo.cc,
    Complex.real_smul]
  have hn' : ((((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hn2 : ((|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 (ArtinGaloisProofs.z6quo.det_ne g))))
  push_cast
  field_simp

end ArtinGaloisProofs.RelativeBoundarySplit
