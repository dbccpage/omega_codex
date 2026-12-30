import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.MinimalPolynomialFiniteness
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.AdelicUnitNorms
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.LocalUnitaryGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.CuspidalTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.StandardFrame
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
section gen
variable {G : Type} [Group G] [TopologicalSpace G]
theorem lcc_comp_homeomorph {G' : Type} [TopologicalSpace G'] (h : G' ≃ₜ G) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (fun x => f (h x)) :=
  ⟨hf.1.comp_continuous h.continuous, hf.2.comp_homeomorph h⟩
theorem continuous_of_lcc {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : Continuous f := hf.1.continuous
theorem lcc_smul_add {f g : G → ℂ} (c : ℂ) (hf : IsLocallyConstantCompactSupport₂ f) (hg : IsLocallyConstantCompactSupport₂ g) : IsLocallyConstantCompactSupport₂ (c • f + g) := by
  refine ⟨(hf.1.comp (c • ·)).add hg.1, ?_⟩ 
  exact (hf.2.smul_left (f := fun _ => c)).add hg.2
theorem locConstCompact_mul_left [IsTopologicalGroup G] (a : G) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (fun x => f (a * x)) := lcc_comp_homeomorph (Homeomorph.mulLeft a) hf
theorem locConstCompact_mul_right [IsTopologicalGroup G] (a : G) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (fun x => f (x * a)) := lcc_comp_homeomorph (Homeomorph.mulRight a) hf
theorem locallyConstantCompactSupport_zero₂ : IsLocallyConstantCompactSupport₂ (0 : G → ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section sig
variable (S : UnitaryBaseChange.SoftAt (A0 E n)) (hP : UnitaryBaseChange.EllipticOrbitsProperAt (A0 E n)) (hF : UnitaryBaseChange.FinAt (A0 E n)) (μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))))
  (hμ1 : μ.IsHaarMeasure) (hμ2 : μ.IsMulRightInvariant) (χ : E[X] → ℂ)

theorem quotientIntegral_mul_right [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {T : Subgroup (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (h : UnitaryBaseChange.Ct.MeetsCompactsFinitely T) {F : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (mF : Measurable F)
    (iF : ∀ t ∈ T, ∀ x, F (t * x) = F x) (y : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) : discreteQuotientIntegral T μ (fun x => F (x * y)) = discreteQuotientIntegral T μ F := by
  obtain ⟨a, ma, ha⟩ := h.ex
  rw [h.eq ma ha mF iF, h.eq (a := fun x => a (x * y)) (F := fun x => F (x * y)) (ma.comp (measurable_mul_const y))
    (fun x => by simpa only [mul_assoc] using ha (x * y)) (mF.comp (measurable_mul_const y))
    (fun t ht x => by simpa only [mul_assoc] using iF t ht (x * y))]
  exact integral_mul_right_eq_self (fun x => (a x).toReal • F x) y

theorem inv_orb {b : (StandardMatrixAlgebra E (n + 1))ˣ} (f : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (t : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) (ht : t ∈ (twC b).map (rat (E := E))) (z : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) :
    f (star (t * z) * rat b * (t * z)) = f (star z * rat b * z) := by
  obtain ⟨c, hc, rfl⟩ := ht
  have hc' : star c * b * c = b := hc
  rw [star_mul, ← UnitaryBaseChange.Ct.rat_star]
  congr 1
  calc star z * rat (star c) * rat b * (rat c * z) = star z * rat (star c * b * c) * z := by
        simp only [map_mul]; group
    _ = _ := by rw [hc']

include S in
theorem star_cont : Continuous (star : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := by
  have hr := S.1
  have hs := S.2.1
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact hs.comp Units.continuous_val
  · have : (fun x : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => ((star x)⁻¹).val) = (fun x => star ((x⁻¹).val)) := by
      funext x; rw [← star_inv]; rfl
    show Continuous (fun x : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => ((star x)⁻¹).val)
    rw [this]
    exact hs.comp Units.continuous_coe_inv

include S hP in
theorem orb_int [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {b : (StandardMatrixAlgebra E (n + 1))ˣ} (hr : RE (A0 E n) (twistedNorm₂ b)) {f : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) :
    Integrable (fun x => f (star x * rat b * x)) (SimpleTraceFormula.qm ((twC b).map (rat (E := E))).subtype Measure.count μ) := by
  have hst : Continuous (star : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := star_cont S
  have := UnitaryBaseChange.UnitaryGeometricSide.int_fin μ (dsc S b hr.1 hr.2) (hP.1 b hr.1 hr.2) (continuous_of_lcc hf) hf.2 hst.inv
    (fun s hs z => by simpa only [inv_inv] using inv_orb f s hs z)
  simpa only [inv_inv] using this

def tq (φ : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (q : Quotient (twS (StandardMatrixAlgebra E (n + 1)))) : ℂ :=
  if RE (A0 E n) (twistedNorm₂ q.out) then χ (minpoly E (twistedNorm₂ q.out).val) *
    discreteQuotientIntegral ((twC q.out).map rat) μ fun x => φ (star x * rat q.out * x) else 0

theorem regS_of_tq_ne_zero {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} {Q : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hs : ∀ y, φ y ≠ 0 → y ∈ Q)
    {q : Quotient (twS (StandardMatrixAlgebra E (n + 1)))} (h : tq μ χ φ q ≠ 0) :
    IsRegularSemisimpleUnit (E := E) (n + 1) (twistedNorm₂ q.out) ∧ (A0 E n).EllI (twistedNorm₂ q.out) ∧ ∃ x, star x * rat q.out * x ∈ Q := by
  unfold tq at h
  split_ifs at h with hre
  · refine ⟨hre.1, hre.2, ?_⟩
    by_contra hno
    push Not at hno
    apply right_ne_zero_of_mul h
    have : (fun x => φ (star x * rat q.out * x)) = fun _ => 0 := funext fun x => by
      by_contra h0
      exact hno x (hs _ h0)
    rw [this]; simp [discreteQuotientIntegral]
  · exact absurd rfl h

include S hP hF hμ1 hμ2 in
theorem sig_lin {f g : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (c : ℂ) (hf : IsLocallyConstantCompactSupport₂ f) (hg : IsLocallyConstantCompactSupport₂ g) :
    TwistedEllipticSum (A0 E n) μ χ (c • f + g) = c * TwistedEllipticSum (A0 E n) μ χ f + TwistedEllipticSum (A0 E n) μ χ g := by
  have : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := S.2.2.1
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (S.2.2.2.2.2.2.2.1 μ hμ1 hμ2).1
  set Q : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := tsupport f ∪ tsupport g with hQ
  have hQc : IsCompact Q := hf.2.union hg.2
  set F := (hF.1 Q hQc).toFinset with hFd
  have sF : ∀ φ : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ, (∀ y, φ y ≠ 0 → y ∈ Q) → Function.support (tq μ χ φ) ⊆ (F : Set _) := fun φ hs q hq => by
    have := regS_of_tq_ne_zero μ χ hs hq
    simpa [hFd] using this
  have s1 : ∀ y, f y ≠ 0 → y ∈ Q := fun y h => Or.inl (subset_tsupport _ h)
  have s2 : ∀ y, g y ≠ 0 → y ∈ Q := fun y h => Or.inr (subset_tsupport _ h)
  have s3 : ∀ y, (c • f + g) y ≠ 0 → y ∈ Q := fun y h => by
    by_cases h1 : f y = 0
    · by_cases h2 : g y = 0
      · exact absurd (by simp [h1, h2]) h
      · exact s2 y h2
    · exact s1 y h1
  show ∑ᶠ q, tq μ χ (c • f + g) q = c * ∑ᶠ q, tq μ χ f q + ∑ᶠ q, tq μ χ g q
  rw [finsum_eq_sum_of_support_subset _ (sF _ s3), finsum_eq_sum_of_support_subset _ (sF _ s1),
    finsum_eq_sum_of_support_subset _ (sF _ s2), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold tq
  split_ifs with hre
  · have i1 := orb_int S hP μ hre hf
    have i2 := orb_int S hP μ hre hg
    have e : discreteQuotientIntegral ((twC q.out).map (rat (E := E))) μ (fun x => (c • f + g) (star x * rat q.out * x)) =
        c * discreteQuotientIntegral ((twC q.out).map (rat (E := E))) μ (fun x => f (star x * rat q.out * x)) +
          discreteQuotientIntegral ((twC q.out).map (rat (E := E))) μ (fun x => g (star x * rat q.out * x)) := by
      unfold discreteQuotientIntegral
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (i1.const_mul c) i2, integral_const_mul]
    rw [e]; ring
  · simp

include S hP hμ1 hμ2 in
theorem sig_inv {f : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) :
    TwistedEllipticSum (A0 E n) μ χ (fun x => f (star y * x * y)) = TwistedEllipticSum (A0 E n) μ χ f := by
  have : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := S.2.2.1
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (S.2.2.2.2.2.2.2.1 μ hμ1 hμ2).1
  show ∑ᶠ q, tq μ χ (fun x => f (star y * x * y)) q = ∑ᶠ q, tq μ χ f q
  refine finsum_congr fun q => ?_
  unfold tq
  split_ifs with hre
  · congr 1
    have hst := star_cont S
    have m : Measurable fun x => f (star x * rat q.out * x) :=
      ((continuous_of_lcc hf).comp ((hst.mul continuous_const).mul continuous_id)).measurable
    have e := quotientIntegral_mul_right μ (dsc S q.out hre.1 hre.2) m (fun t ht x => inv_orb f t ht x) y
    rw [← e]
    congr 1
    funext x
    congr 1
    rw [star_mul]; group
  · rfl
end sig
section dd
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (S : UnitaryBaseChange.SoftAt (A0 E n)) (hP : UnitaryBaseChange.EllipticOrbitsProperAt (A0 E n)) (hF : UnitaryBaseChange.FinAt (A0 E n))
  (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hμ1 : μ.IsHaarMeasure) (hμ2 : μ.IsMulRightInvariant)
  (M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (I : Module.End ℂ M.Y)

theorem locConstCompact_comp_frame {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : IsLocallyConstantCompactSupport₂ φ) : IsLocallyConstantCompactSupport₂ fun x => φ (e0 E _ x) :=
  lcc_comp_homeomorph (e0 E (n + 1)).toHomeomorph h

include S hP hF hμ1 hμ2 hM in
theorem distribution_smul_add {φ φ' : SimpleTraceFormula.GF E (n + 1) → ℂ} (c : ℂ) (hf : IsLocallyConstantCompactSupport₂ φ) (hg : IsLocallyConstantCompactSupport₂ φ') :
    DD l μ M I (c • φ + φ') = c * DD l μ M I φ + DD l μ M I φ' := by
  have : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := S.2.2.1
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (S.2.2.2.2.2.2.2.1 μ hμ1 hμ2).1
  have o := (SimpleTraceFormula.operatorDatum (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) μ S.2.2.2.2.1).2 M hM.1
  have h1 := locConstCompact_comp_frame hf
  have h2 := locConstCompact_comp_frame hg
  have fd := (o.2.2.2.2.2 hM.2.1).1
  have f1 : FiniteDimensional ℂ (LinearMap.range (I * opR μ M fun x => φ (e0 E _ x))) := by
    have := fd _ h1
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]; infer_instance
  have f2 : FiniteDimensional ℂ (LinearMap.range (I * opR μ M fun x => φ' (e0 E _ x))) := by
    have := fd _ h2
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]; infer_instance
  unfold DD
  have e1 : (fun x => (c • φ + φ') (e0 E _ x)) = c • (fun x => φ (e0 E _ x)) + fun x => φ' (e0 E _ x) := rfl
  have e2 : ∀ A B : Module.End ℂ M.Y, I * (c • A + B) = c • (I * A) + I * B := fun A B => by rw [mul_add, mul_smul_comm]
  rw [e1, sig_lin S hP hF μ hμ1 hμ2 _ c h1 h2, (o.2.2.1 _ _ c h1 h2).1, e2, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_smul_add]
  ring

include S hP hμ1 hμ2 hM in
theorem distribution_twistedConj (hI : ∀ x, I * M.π x = M.π (star x)⁻¹ * I) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hf : IsLocallyConstantCompactSupport₂ φ) (y : SimpleTraceFormula.GF E (n + 1)) :
    DD l μ M I (fun x => φ (star y * x * y)) = DD l μ M I φ := by
  have : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := S.2.2.1
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (S.2.2.2.2.2.2.2.1 μ hμ1 hμ2).1
  have o := (SimpleTraceFormula.operatorDatum (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) μ S.2.2.2.2.1).2 M hM.1
  obtain ⟨y0, rfl⟩ := (e0 E (n + 1)).surjective y
  set ψ : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ := fun x => φ (e0 E _ x) with hψ
  have h1 : IsLocallyConstantCompactSupport₂ ψ := locConstCompact_comp_frame hf
  have e1 : (fun x => φ (star (e0 E _ y0) * e0 E _ x * e0 E _ y0)) = fun x => ψ (star y0 * x * y0) := by
    funext x; simp only [hψ, map_mul, TwistedConjugacyHermitianForms.e0_star]
  unfold DD
  rw [e1, sig_inv S hP μ hμ1 hμ2 _ h1 y0]
  congr 1
  have t1 := (o.2.2.2.1 ψ y0⁻¹ h1).2
  have t2 := (o.2.2.2.1 (fun x => ψ (x * y0)) (star y0)⁻¹ (locConstCompact_mul_right y0 h1)).1
  simp only [inv_inv] at t1 t2
  have e2 : (fun x => ψ (star y0 * x * y0)) = fun x => ψ (star y0 * x * y0) := rfl
  rw [show opR μ M (fun x => ψ (star y0 * x * y0)) = M.π (star y0)⁻¹ * (opR μ M ψ * M.π y0⁻¹) by rw [← t1, ← t2]]
  have e3 : I * (M.π (star y0)⁻¹ * (opR μ M ψ * M.π y0⁻¹)) = M.π y0 * (I * opR μ M ψ) * M.π y0⁻¹ := by
    rw [← mul_assoc, hI]
    simp only [star_inv, inv_inv, star_star, mul_assoc]
  rw [e3]
  let e : M.Y ≃ₗ[ℂ] M.Y := LinearEquiv.ofLinearMap (M.π y0) (M.π y0⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  refine (SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_conj e fun x => ?_).symm
  show M.π y0 _ = (M.π y0 * (I * opR μ M ψ) * M.π y0⁻¹) (M.π y0 x)
  rw [Module.End.mul_apply, Module.End.mul_apply, ← Module.End.mul_apply (M.π y0⁻¹), ← map_mul]
  simp
  rfl
end dd
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
section grp
variable {G G' : Type} [Group G] [Group G'] {K : Subgroup G} {K' : Subgroup G'}

def cm (e : G →* G') (h : ∀ k ∈ K, e k ∈ K') : G ⧸ K → G' ⧸ K' :=
  Quotient.map' e fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at *
    simpa using h _ hab
theorem cm_mk (e : G →* G') (h : ∀ k ∈ K, e k ∈ K') (g : G) : cm e h (g : G ⧸ K) = (e g : G' ⧸ K') := rfl

theorem cm_bij (e : G →* G') (e' : G' →* G) (he : ∀ x, e' (e x) = x) (he' : ∀ y, e (e' y) = y) (hK : ∀ k ∈ K, e k ∈ K')
    (hK' : ∀ k ∈ K', e' k ∈ K) (g : G) : Set.BijOn (cm e hK) (UnitaryTraceComparison.dc K g) (UnitaryTraceComparison.dc K' (e g)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨e u, hK u hu, by rw [cm_mk, map_mul]⟩
  · intro a _ b _ h
    have := congrArg (cm e' hK') h
    induction a using QuotientGroup.induction_on with | _ a =>
    induction b using QuotientGroup.induction_on with | _ b =>
    simpa only [cm_mk, he] using this
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨e' u, hK' u hu, rfl⟩, by rw [cm_mk, map_mul, he']⟩

theorem doubleCoset_mul_right_of_mem (g κ : G) (hκ : κ ∈ K) : UnitaryTraceComparison.dc K (g * κ) = UnitaryTraceComparison.dc K g := by
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ hκ
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [← mul_assoc]; exact (QuotientGroup.mk_mul_of_mem _ hκ).symm

theorem common (t : G) (D D2 : Finset (G ⧸ K)) (σ : G ⧸ K → G ⧸ K) (hD : ∀ c ∈ D, c ∈ UnitaryTraceComparison.dc K t)
    (hσ : Set.BijOn σ (D : Set (G ⧸ K)) (D2 : Set (G ⧸ K))) (h2 : ∀ c ∈ D2, c ∈ UnitaryTraceComparison.dc K t⁻¹) :
    ∃ r : G ⧸ K → G, (∀ c ∈ D, (r c : G ⧸ K) = c) ∧ ∀ f : G → ℂ, (∀ k ∈ K, ∀ x, f (k * x) = f x) → ∀ a,
      ∑ c ∈ D, f (r c * a) = ∑ c ∈ D2, f (c.out⁻¹ * a) := by
  have hu : ∀ c : G ⧸ K, ∃ u : G, c ∈ UnitaryTraceComparison.dc K t → u ∈ K ∧ c = ((u * t : G) : G ⧸ K) := fun c => by
    by_cases h : c ∈ UnitaryTraceComparison.dc K t
    · obtain ⟨u, a, b⟩ := h; exact ⟨u, fun _ => ⟨a, b⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  have hv : ∀ c : G ⧸ K, ∃ u : G, c ∈ UnitaryTraceComparison.dc K t⁻¹ → u ∈ K ∧ c = ((u * t⁻¹ : G) : G ⧸ K) := fun c => by
    by_cases h : c ∈ UnitaryTraceComparison.dc K t⁻¹
    · obtain ⟨u, a, b⟩ := h; exact ⟨u, fun _ => ⟨a, b⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose u hu using hu
  choose v hv using hv
  refine ⟨fun c => u c * t * (v (σ c))⁻¹, fun c hc => ?_, fun f hf a => ?_⟩
  · have h3 := hv (σ c) (h2 _ (hσ.1 hc))
    rw [QuotientGroup.mk_mul_of_mem _ (K.inv_mem h3.1)]
    exact ((hu c (hD c hc)).2).symm
  · refine Finset.sum_nbij σ (fun c hc => hσ.1 hc) (hσ.2.1.mono (by simp)) (fun y hy => ?_) fun c hc => ?_
    · obtain ⟨x, hx, e⟩ := hσ.2.2 hy
      exact ⟨x, hx, e⟩
    · have h3 := hv (σ c) (h2 _ (hσ.1 hc))
      have h4 := hu c (hD c hc)
      have e1 : (((u c * t * (v (σ c))⁻¹)⁻¹ : G) : G ⧸ K) = σ c := by
        have : (u c * t * (v (σ c))⁻¹)⁻¹ = v (σ c) * t⁻¹ * (u c)⁻¹ := by group
        rw [this, QuotientGroup.mk_mul_of_mem _ (K.inv_mem h4.1)]
        exact h3.2.symm
      have e2 : (((σ c).out : G) : G ⧸ K) = (((u c * t * (v (σ c))⁻¹)⁻¹ : G) : G ⧸ K) := by
        rw [e1]; exact QuotientGroup.out_eq' _
      have e3 := QuotientGroup.eq.1 e2
      have e4 : (σ c).out⁻¹ * a = ((σ c).out⁻¹ * (u c * t * (v (σ c))⁻¹)⁻¹) * (u c * t * (v (σ c))⁻¹ * a) := by group
      rw [e4, hf _ e3]
end grp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section loc
variable {N : ℕ}
def ti (w : Pl E) : GLv (Fin N) w →* GLv (Fin N) w where
  toFun x := ⟨((x⁻¹).val).transpose, x.val.transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' x y := by
    apply Units.ext
    show (((x * y)⁻¹).val).transpose = ((x⁻¹).val).transpose * ((y⁻¹).val).transpose
    rw [← Matrix.transpose_mul, _root_.mul_inv_rev, Units.val_mul]
theorem val_transposeInv (w : Pl E) (x : GLv (Fin N) w) : (ti w x).val = ((x⁻¹).val).transpose := rfl
theorem ti_inv_val_eq_transpose (w : Pl E) (x : GLv (Fin N) w) : ((ti w x)⁻¹).val = x.val.transpose := rfl
theorem transposeInv_transposeInv₂ (w : Pl E) (x : GLv (Fin N) w) : ti w (ti w x) = x := by
  apply Units.ext
  rw [val_transposeInv, ti_inv_val_eq_transpose, Matrix.transpose_transpose]
theorem transposeInv_mem_maximalCompact (w : Pl E) {x : GLv (Fin N) w} (hx : x ∈ Kw w N) : ti w x ∈ Kw w N := by
  have : Kw w N ≤ (Kw w N).comap (ti w) := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [val_transposeInv]; exact hg.2 j i
    · rw [ti_inv_val_eq_transpose]; exact hg.1 j i
  exact this hx
theorem ti_tk_eq_inv (w : Pl E) (k : ℕ) : ti w (tk w N k) = (tk w N k)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  have e : (tk w N k).val.transpose = (tk w N k).val := by
    show (Matrix.diagonal _).transpose = Matrix.diagonal _
    exact Matrix.diagonal_transpose _
  rw [Units.val_mul, val_transposeInv, Units.val_one]
  conv_lhs => rw [← e, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

theorem diagonal_mem_maximalCompact₃ (w : Pl E) (y : Fin N → (Fv E w)ˣ) (hy : ∀ i, ‖(y i).val‖ = 1) : SymplecticTransfer.dg y ∈ Kw w N := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
  · show ‖(Matrix.diagonal fun i => (y i).val) i j‖ ≤ 1
    by_cases e : i = j
    · subst e; simp [hy]
    · simp [Matrix.diagonal_apply_ne _ e]
  · show ‖(Matrix.diagonal fun i => ((y i)⁻¹).val) i j‖ ≤ 1
    by_cases e : i = j
    · subst e
      simp [hy]
    · simp [Matrix.diagonal_apply_ne _ e]

theorem exists_Jm_tk_inv_eq_tk_mul {w' w : Pl E} (hw : cP w' = w) (k : ℕ) : ∃ κ ∈ Kw w N, (ConjugateTransposeInverse hw (tk w' N k))⁻¹ = tk w N k * κ := by
  let c : (Fv E w)ˣ := Units.map (UnitaryLift.cL hw).toMonoidHom (SymplecticTransfer.unif w')
  have hc : ‖c.val‖ = (SymplecticTransfer.qv w)⁻¹ := by
    show ‖UnitaryLift.cL hw (SymplecticTransfer.unif w').val‖ = _
    rw [UnitaryConverseTheorem.norm_cL, SymplecticTransfer.norm_unif, ← hw, UnitaryConverseTheorem.qv_conjPlace₂]
  let v : (Fv E w)ˣ := (SymplecticTransfer.unif w)⁻¹ * c
  have hv : ‖v.val‖ = 1 := by
    have q0 : (SymplecticTransfer.qv w) ≠ 0 := (SymplecticTransfer.residueCard_pos₃ w).ne'
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, hc, inv_inv, mul_inv_cancel₀ q0]
  refine ⟨SymplecticTransfer.dg fun i => if (i : ℕ) < k then v else 1, diagonal_mem_maximalCompact₃ w _ fun i => ?_, Units.ext ?_⟩
  · split_ifs
    · exact hv
    · simp
  have e1 : (tk w' N k).val = Matrix.diagonal fun i : Fin N => (SymplecticTransfer.unif w' ^ (if (i : ℕ) < k then (1 : ℤ) else 0) : (Fv E w')ˣ).val := rfl
  have e2 : (tk w N k).val = Matrix.diagonal fun i : Fin N => (SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0) : (Fv E w)ˣ).val := rfl
  have e3 : ∀ y : Fin N → (Fv E w)ˣ, (SymplecticTransfer.dg y).val = Matrix.diagonal fun i => (y i).val := fun _ => rfl
  rw [val_inv_Jm_eq_transpose_map, Units.val_mul, e1, e2, e3, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases e : i = j
  · subst e
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
    split_ifs
    · simp [v, c]
    · simp
  · simp [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ (Ne.symm e)]
end loc
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section ops
variable (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical)
def InverseHeckeCosets (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) (w : Pl E) (k : ℕ) : Finset (GLv (Fin (n + 1)) w ⧸ Kw w (n + 1)) :=
  ((h1 h0 E w (n + 1) (tk w (n + 1) k)⁻¹).1).toFinset
theorem mem_inverseHeckeCosets_iff {w : Pl E} {k : ℕ} {c : GLv (Fin (n + 1)) w ⧸ Kw w (n + 1)} :
    c ∈ InverseHeckeCosets h0 h1 w k ↔ c ∈ UnitaryTraceComparison.dc (Kw w (n + 1)) (tk w (n + 1) k)⁻¹ := by simp [InverseHeckeCosets]
theorem hT_eq (w : Pl E) (k : ℕ) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) (x : SimpleTraceFormula.GF E (n + 1)) :
    hT w k φ x = ∑ c ∈ InverseHeckeCosets h0 h1 w k, φ (x * finiteAdelicPlaceInclusion w c.out) := by
  unfold hT
  rw [finsum_mem_eq_finite_toFinset_sum _ (h1 h0 E w (n + 1) (tk w (n + 1) k)⁻¹).1]
  exact Finset.sum_congr rfl fun c _ => by rw [inc_eq]
theorem heckeTranslate_eq_sum_inverseHeckeCosets (w : Pl E) (k : ℕ) (f : GLv (Fin (n + 1)) w → ℂ) (x : GLv (Fin (n + 1)) w) :
    hL (tk w (n + 1) k) f x = ∑ c ∈ InverseHeckeCosets h0 h1 w k, f (x * c.out) := by
  unfold hL
  exact finsum_mem_eq_finite_toFinset_sum _ (h1 h0 E w (n + 1) (tk w (n + 1) k)⁻¹).1
theorem heckeTranslate_inv_eq_sum_inverseHeckeCosets (w : Pl E) (k : ℕ) {f : GLv (Fin (n + 1)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (Kw w (n + 1)) f) (x : GLv (Fin (n + 1)) w) :
    hL (tk w (n + 1) k)⁻¹ f x = ∑ c ∈ InverseHeckeCosets h0 h1 w k, f (c.out⁻¹ * x) := by
  rw [((h1 h0 E w (n + 1) (tk w (n + 1) k)⁻¹).2 f hf hb).2.2.2 x]
  exact finsum_mem_eq_finite_toFinset_sum _ (h1 h0 E w (n + 1) (tk w (n + 1) k)⁻¹).1

theorem localEmbedding_mul_comm_of_ne {w w' : Pl E} (hne : w ≠ w') (a : GLv (Fin (n + 1)) w) (b : GLv (Fin (n + 1)) w') :
    finiteAdelicPlaceInclusion w a * finiteAdelicPlaceInclusion w' b = finiteAdelicPlaceInclusion w' b * finiteAdelicPlaceInclusion w a := finiteAdelicGL_ext₂ fun u => by
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [cp_iw_eq_one_of_ne _ hne, mul_one, one_mul]
  · rw [cp_iw_eq_one_of_ne _ e, one_mul, mul_one]

include h0 h1 in
theorem hT_comm {w w' : Pl E} (hne : w ≠ w') (k k' : ℕ) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    hT w k (hT w' k' φ) = hT w' k' (hT w k φ) := by
  funext x
  simp only [hT_eq h0 h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [mul_assoc, mul_assoc, localEmbedding_mul_comm_of_ne hne]

theorem lcc_finset_sum {G : Type} [Group G] [TopologicalSpace G] {ι : Type} (F : Finset ι) (Φ : ι → G → ℂ) (h : ∀ i ∈ F, IsLocallyConstantCompactSupport₂ (Φ i)) :
    IsLocallyConstantCompactSupport₂ (fun x => ∑ i ∈ F, Φ i x) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact locallyConstantCompactSupport_zero₂
  | insert a s ha ih =>
    have := lcc_smul_add 1 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    convert this using 1
    funext x
    simp [Finset.sum_insert ha]

variable [IsTopologicalGroup (SimpleTraceFormula.GF E (n + 1))]
include h0 h1 in
theorem lcc_hT (w : Pl E) (k : ℕ) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : IsLocallyConstantCompactSupport₂ φ) : IsLocallyConstantCompactSupport₂ (hT w k φ) := by
  have : hT w k φ = fun x => ∑ c ∈ InverseHeckeCosets h0 h1 w k, φ (x * finiteAdelicPlaceInclusion w c.out) := funext (hT_eq h0 h1 w k φ)
  rw [this]
  exact lcc_finset_sum _ _ fun c _ => locConstCompact_mul_right _ hφ

def LeftTranslationSum {α : Type} (D : Finset α) (a : α → SimpleTraceFormula.GF E (n + 1)) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) (x : SimpleTraceFormula.GF E (n + 1)) : ℂ :=
  ∑ c ∈ D, ψ (a c * x)

include h0 h1 in
theorem heckeOperator_comm_leftTranslateSum {α : Type} (D : Finset α) (a : α → SimpleTraceFormula.GF E (n + 1)) (w : Pl E) (k : ℕ) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    hT w k (LeftTranslationSum D a ψ) = LeftTranslationSum D a (hT w k ψ) := by
  funext x
  simp only [hT_eq h0 h1, LeftTranslationSum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by rw [mul_assoc]

def wd (l : List (Pl E × ℕ)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : SimpleTraceFormula.GF E (n + 1) → ℂ := l.foldr (fun p ψ => hT p.1 p.2 ψ) φ

theorem wd_nil (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : wd [] φ = φ := rfl
theorem wd_cons (p : Pl E × ℕ) (l : List (Pl E × ℕ)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : wd (p :: l) φ = hT p.1 p.2 (wd l φ) := rfl
theorem wd_append (l l' : List (Pl E × ℕ)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : wd (l ++ l') φ = wd l (wd l' φ) := by
  simp [wd, List.foldr_append]
theorem wd_rep (q : Pl E × ℕ) (m : ℕ) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : wd (List.replicate m q) φ = (hT q.1 q.2)^[m] φ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, wd_cons, ih, Function.iterate_succ_apply']

theorem fold_eq {α : Type} (L : List α) (g : α → Pl E × ℕ) (m : α → ℕ) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    L.foldr (fun p ψ => (hT (g p).1 (g p).2)^[m p] ψ) φ = wd (L.flatMap fun p => List.replicate (m p) (g p)) φ := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [List.foldr_cons, ih, List.flatMap_cons, wd_append, wd_rep]

include h0 h1 in
theorem lcc_wd (l : List (Pl E × ℕ)) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : IsLocallyConstantCompactSupport₂ φ) : IsLocallyConstantCompactSupport₂ (wd l φ) := by
  induction l with
  | nil => exact hφ
  | cons p l ih => exact lcc_hT h0 h1 _ _ ih

include h0 h1 in
theorem heckeWord_comm_leftTranslateSum {α : Type} (D : Finset α) (a : α → SimpleTraceFormula.GF E (n + 1)) (l : List (Pl E × ℕ)) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    wd l (LeftTranslationSum D a ψ) = LeftTranslationSum D a (wd l ψ) := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [wd_cons, wd_cons, ih, heckeOperator_comm_leftTranslateSum h0 h1]

include h0 h1 in
theorem hT_wd (p : Pl E × ℕ) (l : List (Pl E × ℕ)) (h : ∀ q ∈ l, p.1 ≠ q.1) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    hT p.1 p.2 (wd l ψ) = wd l (hT p.1 p.2 ψ) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [wd_cons, wd_cons, hT_comm h0 h1 (h q (by simp)), ih fun r hr => h r (by simp [hr])]

include h0 h1 in
theorem wd_split (P : Pl E × ℕ → Prop) (l : List (Pl E × ℕ)) (h : ∀ p ∈ l, ∀ q ∈ l, P p → ¬ P q → p.1 ≠ q.1)
    (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : wd l φ = wd (l.filter fun p => ¬ P p) (wd (l.filter P) φ) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have ih' := ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb])
    by_cases hp : P p
    · rw [List.filter_cons_of_neg (by simpa using hp), List.filter_cons_of_pos (by simpa using hp), wd_cons, wd_cons, ih',
        hT_wd h0 h1 p _ fun q hq => h p (by simp) q (by simp [(List.mem_filter.1 hq).1]) hp (by simpa using (List.mem_filter.1 hq).2)]
    · rw [List.filter_cons_of_pos (by simpa using hp), List.filter_cons_of_neg (by simpa using hp), wd_cons, wd_cons, ih']

def IsRightInvariantAtPlace (w : Pl E) (Ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) : Prop := ∀ k ∈ Kw w (n + 1), ∀ x, Ψ (x * finiteAdelicPlaceInclusion w k) = Ψ x

theorem rk_rep {w : Pl E} {Ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : IsRightInvariantAtPlace w Ψ) (x : SimpleTraceFormula.GF E (n + 1)) {g g' : GLv (Fin (n + 1)) w}
    (e : (g : GLv (Fin (n + 1)) w ⧸ Kw w (n + 1)) = g') : Ψ (x * finiteAdelicPlaceInclusion w g) = Ψ (x * finiteAdelicPlaceInclusion w g') := by
  have := QuotientGroup.eq.1 e
  have e2 : g' = g * (g⁻¹ * g') := by group
  rw [e2, map_mul, ← mul_assoc, h _ this]

include h0 h1 in
theorem rk_ne {w w' : Pl E} (hne : w ≠ w') (k : ℕ) {Ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : IsRightInvariantAtPlace w Ψ) : IsRightInvariantAtPlace w (hT w' k Ψ) := fun κ hκ x => by
  simp only [hT_eq h0 h1]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_assoc, localEmbedding_mul_comm_of_ne hne, ← mul_assoc, h κ hκ]

include h0 h1 in
theorem rk_same {w : Pl E} (k : ℕ) {Ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : IsRightInvariantAtPlace w Ψ) : IsRightInvariantAtPlace w (hT w k Ψ) := fun κ hκ x => by
  simp only [hT_eq h0 h1]
  refine Finset.sum_equiv (MulAction.toPerm κ) (fun c => ?_) fun c _ => ?_
  · simp only [mem_inverseHeckeCosets_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨κ * u, mul_mem hκ hu, by rw [MulAction.toPerm_apply, MulAction.Quotient.smul_coe]; simp [mul_assoc]⟩
    · rintro ⟨u, hu, e⟩
      refine ⟨κ⁻¹ * u, mul_mem (inv_mem hκ) hu, ?_⟩
      have : c = κ⁻¹ • (κ • c) := by simp
      rw [this]
      rw [MulAction.toPerm_apply] at e
      rw [e, MulAction.Quotient.smul_coe]; simp [mul_assoc]
  · have e : ((κ * c.out : GLv (Fin (n + 1)) w) : GLv (Fin (n + 1)) w ⧸ Kw w (n + 1)) = ((MulAction.toPerm κ c).out : GLv (Fin (n + 1)) w) := by
      rw [QuotientGroup.out_eq', MulAction.toPerm_apply]
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [mul_assoc, ← map_mul]
    exact rk_rep h x e
end ops
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem cc (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w

theorem cp_nrmT_eq_Jm_mul (u : Pl E) (x : SimpleTraceFormula.GF E (n + 1)) :
    cp u (twistedNorm₂ x) = ConjugateTransposeInverse (cc u) (cp (cP u) x) * cp u x := by
  rw [twistedNorm₂, map_mul, map_inv, localComponent_star (cc u), inv_inv]

theorem cp_mul_iw_of_ne {u w : Pl E} (x : SimpleTraceFormula.GF E (n + 1)) (a : GLv (Fin (n + 1)) w) (e : u ≠ w) : cp u (x * finiteAdelicPlaceInclusion w a) = cp u x := by
  rw [map_mul, cp_iw_eq_one_of_ne _ e, mul_one]
theorem cp_mul_iw_self {w : Pl E} (x : SimpleTraceFormula.GF E (n + 1)) (a : GLv (Fin (n + 1)) w) : cp w (x * finiteAdelicPlaceInclusion w a) = cp w x * a := by
  rw [map_mul, cp_iw_self]
theorem cp_iw_mul_of_ne {u w : Pl E} (x : SimpleTraceFormula.GF E (n + 1)) (a : GLv (Fin (n + 1)) w) (e : u ≠ w) : cp u (finiteAdelicPlaceInclusion w a * x) = cp u x := by
  rw [map_mul, cp_iw_eq_one_of_ne _ e, one_mul]
theorem cp_iw_mul_self {w : Pl E} (x : SimpleTraceFormula.GF E (n + 1)) (a : GLv (Fin (n + 1)) w) : cp w (finiteAdelicPlaceInclusion w a * x) = a * cp w x := by
  rw [map_mul, cp_iw_self]

theorem inv_star_localEmbedding {w' w : Pl E} (hw : cP w' = w) (a : GLv (Fin (n + 1)) w') : (star (finiteAdelicPlaceInclusion w' a))⁻¹ = finiteAdelicPlaceInclusion w (ConjugateTransposeInverse hw a) := finiteAdelicGL_ext₂ fun u => by
  rw [map_inv, localComponent_star (cc u), inv_inv]
  by_cases e : u = w
  · subst e
    have : cP u = w' := by rw [← hw, cc]
    subst this
    rw [cp_iw_self, cp_iw_self]
  · rw [cp_iw_eq_one_of_ne _ e, cp_iw_eq_one_of_ne, map_one]
    exact fun h => e (by rw [← cc u, h, hw])

def upd (τ : ProductTestFunction₅ E (n + 1)) (w : Pl E) (g : GLv (Fin (n + 1)) w → ℂ) (hg : IsCompactConjugationInvariant g) : ProductTestFunction₅ E (n + 1) where
  f := Function.update τ.f w g
  cj u := by
    by_cases e : u = w
    · subst e; simpa using hg
    · rw [Function.update_of_ne e]; exact τ.cj u
  ae := by
    filter_upwards [τ.ae, (Set.finite_singleton w).compl_mem_cofinite] with u h1 h2
    rw [Function.update_of_ne h2]; exact h1
theorem update_self₂ (τ : ProductTestFunction₅ E (n + 1)) (w : Pl E) (g : GLv (Fin (n + 1)) w → ℂ) (hg : IsCompactConjugationInvariant g) : (upd τ w g hg).f w = g := by
  simp [upd]
theorem update_testFunction_of_ne (τ : ProductTestFunction₅ E (n + 1)) {w u : Pl E} (g : GLv (Fin (n + 1)) w → ℂ) (hg : IsCompactConjugationInvariant g) (e : u ≠ w) : (upd τ w g hg).f u = τ.f u := by
  simp [upd, Function.update_of_ne e]

variable (W : UnitaryTraceComparison.Half E)
theorem cP_notMem_of_mem_half {w : Pl E} (h : w ∈ W.W) : cP w ∉ W.W := W.disj w h
theorem conjPlace_ne_of_mem_half {w u : Pl E} (hu : u ∈ W.W) (hw : w ∈ W.W) : cP u ≠ w := fun e => cP_notMem_of_mem_half W hu (e ▸ hw)

theorem finite_mulSupport_cp_nrmT (τ : ProductTestFunction₅ E (n + 1)) (x : SimpleTraceFormula.GF E (n + 1)) :
    (Function.mulSupport fun u => τ.f u (cp u (twistedNorm₂ x))).Finite := by
  have : ∀ᶠ u in cofinite, τ.f u (cp u (twistedNorm₂ x)) = 1 := by
    filter_upwards [τ.ae, AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ (twistedNorm₂ x)] with u h1 h2
    rw [h1]; exact if_pos h2
  exact Filter.eventually_cofinite.1 this

def productAwayFromPlace₂ (τ : ProductTestFunction₅ E (n + 1)) (w : Pl E) (x : SimpleTraceFormula.GF E (n + 1)) : ℂ := ∏ᶠ u ∈ W.W \ {w}, τ.f u (cp u (twistedNorm₂ x))

theorem fH_eq_mul_rst {τ : ProductTestFunction₅ E (n + 1)} {x : SimpleTraceFormula.GF E (n + 1)} (hc : ∀ u ∉ W.W, cp u x ∈ Kw u (n + 1)) {w : Pl E} (hw : w ∈ W.W) :
    fH W τ x = τ.f w (cp w (twistedNorm₂ x)) * productAwayFromPlace₂ W τ w x := by
  rw [fH, if_pos hc, productAwayFromPlace₂]
  conv_lhs => rw [← Set.insert_eq_of_mem hw, ← Set.insert_diff_singleton]
  exact finprod_mem_insert' _ (by simp) ((finite_mulSupport_cp_nrmT τ x).subset Set.inter_subset_right)

theorem fH_eq_zero_of_not_forall_mem_Kw {τ : ProductTestFunction₅ E (n + 1)} {x : SimpleTraceFormula.GF E (n + 1)} (hc : ¬ ∀ u ∉ W.W, cp u x ∈ Kw u (n + 1)) : fH W τ x = 0 := if_neg hc

theorem productAway_congr {τ τ' : ProductTestFunction₅ E (n + 1)} {x y : SimpleTraceFormula.GF E (n + 1)} {w : Pl E} (h : ∀ u ∈ W.W, u ≠ w → τ'.f u (cp u (twistedNorm₂ y)) = τ.f u (cp u (twistedNorm₂ x))) :
    productAwayFromPlace₂ W τ' w y = productAwayFromPlace₂ W τ w x :=
  finprod_mem_congr rfl fun u hu => h u hu.1 hu.2

theorem fH_eq_of_local_values_eq {τ τ' : ProductTestFunction₅ E (n + 1)} {x y : SimpleTraceFormula.GF E (n + 1)} (hc : ∀ u ∉ W.W, cp u y ∈ Kw u (n + 1) ↔ cp u x ∈ Kw u (n + 1))
    (h : (∀ u ∉ W.W, cp u x ∈ Kw u (n + 1)) → ∀ u ∈ W.W, τ'.f u (cp u (twistedNorm₂ y)) = τ.f u (cp u (twistedNorm₂ x))) : fH W τ' y = fH W τ x := by
  by_cases hx : ∀ u ∉ W.W, cp u x ∈ Kw u (n + 1)
  · rw [fH, fH, if_pos hx, if_pos fun u hu => (hc u hu).2 (hx u hu)]
    exact finprod_mem_congr rfl (h hx)
  · rw [fH_eq_zero_of_not_forall_mem_Kw W hx, fH_eq_zero_of_not_forall_mem_Kw W fun h' => hx fun u hu => (hc u hu).1 (h' u hu)]

section ops
variable (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical)
include h0 h1 in
theorem heckeOperator_twistedTestFunction_eq_update {τ : ProductTestFunction₅ E (n + 1)} {w : Pl E} (hw : w ∈ W.W) (k : ℕ) (hg : IsCompactConjugationInvariant (hL (tk w (n + 1) k) (τ.f w))) :
    hT w k (fH W τ) = fH W (upd τ w _ hg) := by
  funext x
  rw [hT_eq h0 h1]
  have cnd : ∀ (c : GLv (Fin (n + 1)) w), ∀ u ∉ W.W, cp u (x * finiteAdelicPlaceInclusion w c) = cp u x := fun c u hu => by
    rw [map_mul, cp_iw_eq_one_of_ne _ (show u ≠ w from fun e => hu (e ▸ hw)), mul_one]
  by_cases hx : ∀ u ∉ W.W, cp u x ∈ Kw u (n + 1)
  · rw [fH_eq_mul_rst W hx hw, update_self₂, heckeTranslate_eq_sum_inverseHeckeCosets h0 h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fH_eq_mul_rst W (fun u hu => by rw [cnd _ u hu]; exact hx u hu) hw]
    congr 1
    · congr 1
      rw [cp_nrmT_eq_Jm_mul, cp_nrmT_eq_Jm_mul, cp_mul_iw_of_ne _ _ (conjPlace_ne_of_mem_half W hw hw), cp_mul_iw_self, mul_assoc]
    · refine productAway_congr W fun u hu e => ?_
      rw [update_testFunction_of_ne _ _ _ e]
      congr 1
      rw [cp_nrmT_eq_Jm_mul, cp_nrmT_eq_Jm_mul, cp_mul_iw_of_ne _ _ (conjPlace_ne_of_mem_half W hu hw), cp_mul_iw_of_ne _ _ e]
  · rw [fH_eq_zero_of_not_forall_mem_Kw W hx]
    exact Finset.sum_eq_zero fun c _ => fH_eq_zero_of_not_forall_mem_Kw W fun h => hx fun u hu => by
      rw [← cnd _ u hu]; exact h u hu

theorem Lf_fH_eq_fH_upd {α : Type} (D : Finset α) {τ : ProductTestFunction₅ E (n + 1)} {w : Pl E} (hw : w ∈ W.W) (hb : BiInv (Kw w (n + 1)) (τ.f w))
    (g : GLv (Fin (n + 1)) w → ℂ) (hbg : BiInv (Kw w (n + 1)) g) (hg : IsCompactConjugationInvariant g) (r : α → GLv (Fin (n + 1)) w)
    (hs : ∀ X, ∑ c ∈ D, τ.f w (r c * X) = g X) :
    LeftTranslationSum D (fun c => finiteAdelicPlaceInclusion w (r c)) (fH W τ) = fH W (upd τ w g hg) := by
  funext x
  have cnd : ∀ (c : GLv (Fin (n + 1)) w), ∀ u ∉ W.W, cp u (finiteAdelicPlaceInclusion w c * x) = cp u x := fun c u hu => by
    rw [map_mul, cp_iw_eq_one_of_ne _ (show u ≠ w from fun e => hu (e ▸ hw)), one_mul]
  unfold LeftTranslationSum
  by_cases hx : ∀ u ∉ W.W, cp u x ∈ Kw u (n + 1)
  · have hbK : ConjugateTransposeInverse (cc w) (cp (cP w) x) ∈ Kw w (n + 1) := conjugateTransposeInverse_mem_maximalCompact _ (hx _ (cP_notMem_of_mem_half W hw))
    rw [fH_eq_mul_rst W hx hw, update_self₂, cp_nrmT_eq_Jm_mul, (hbg _ hbK _).1, ← hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fH_eq_mul_rst W (fun u hu => by rw [cnd _ u hu]; exact hx u hu) hw]
    congr 1
    · rw [cp_nrmT_eq_Jm_mul, cp_iw_mul_of_ne _ _ (conjPlace_ne_of_mem_half W hw hw), cp_iw_mul_self, (hb _ hbK _).1]
    · refine productAway_congr W fun u hu e => ?_
      rw [update_testFunction_of_ne _ _ _ e]
      congr 1
      rw [cp_nrmT_eq_Jm_mul, cp_nrmT_eq_Jm_mul, cp_iw_mul_of_ne _ _ (conjPlace_ne_of_mem_half W hu hw), cp_iw_mul_of_ne _ _ e]
  · rw [fH_eq_zero_of_not_forall_mem_Kw W hx]
    exact Finset.sum_eq_zero fun c _ => fH_eq_zero_of_not_forall_mem_Kw W fun h => hx fun u hu => by
      rw [← cnd _ u hu]; exact h u hu

theorem rightInvariant_twistedTestFunction {τ : ProductTestFunction₅ E (n + 1)} {w : Pl E} (hw : w ∈ W.W) (hb : BiInv (Kw w (n + 1)) (τ.f w)) : IsRightInvariantAtPlace (cP w) (fH W τ) := fun κ hκ x => by
  have hne : ∀ u, u ≠ cP w → cp u (x * finiteAdelicPlaceInclusion (cP w) κ) = cp u x := fun u e => by
    rw [map_mul, cp_iw_eq_one_of_ne _ e, mul_one]
  refine fH_eq_of_local_values_eq W (fun u hu => ?_) fun hx u hu => ?_
  · by_cases e : u = cP w
    · subst e
      rw [cp_mul_iw_self, Subgroup.mul_mem_cancel_right _ hκ]
    · rw [hne u e]
  · have e1 : u ≠ cP w := fun e => cP_notMem_of_mem_half W hw (e ▸ hu)
    by_cases e : u = w
    · subst e
      rw [cp_nrmT_eq_Jm_mul, cp_nrmT_eq_Jm_mul, hne _ e1, cp_mul_iw_self, map_mul, mul_assoc]
      have k1 := conjugateTransposeInverse_mem_maximalCompact (cc u) (hx _ (cP_notMem_of_mem_half W hu))
      have k2 := conjugateTransposeInverse_mem_maximalCompact (cc u) hκ
      rw [(hb _ k1 _).1, (hb _ k2 _).1, (hb _ k1 _).1]
    · congr 1
      rw [cp_nrmT_eq_Jm_mul, cp_nrmT_eq_Jm_mul, hne u e1, hne (cP u) (fun h => e (by rw [← cc u, h, cc]))]

include h0 h1 in
theorem tv {w' w : Pl E} (hw : cP w' = w) (k : ℕ) : ∃ r : GLv (Fin (n + 1)) w' ⧸ Kw w' (n + 1) → GLv (Fin (n + 1)) w',
    (∀ c ∈ InverseHeckeCosets h0 h1 w' k, (r c : GLv (Fin (n + 1)) w' ⧸ Kw w' (n + 1)) = c) ∧ ∀ f : GLv (Fin (n + 1)) w → ℂ,
      (∀ κ ∈ Kw w (n + 1), ∀ x, f (κ * x) = f x) → ∀ X, ∑ c ∈ InverseHeckeCosets h0 h1 w' k, f (ConjugateTransposeInverse hw (r c) * X) = ∑ c ∈ InverseHeckeCosets h0 h1 w k, f (c.out⁻¹ * X) := by
  have hw' : cP w = w' := by rw [← hw, cc]
  obtain ⟨κ, hκ, e⟩ := exists_Jm_tk_inv_eq_tk_mul (N := n + 1) hw k
  have b1 := cm_bij (K := Kw w' (n + 1)) (K' := Kw w (n + 1)) (ConjugateTransposeInverse hw) (ConjugateTransposeInverse hw') (Jm_Jm_eq_self hw hw') (Jm_Jm_eq_self hw' hw) (fun _ h => conjugateTransposeInverse_mem_maximalCompact hw h)
    (fun _ h => conjugateTransposeInverse_mem_maximalCompact hw' h) (tk w' (n + 1) k)⁻¹
  rw [map_inv, e, doubleCoset_mul_right_of_mem _ _ hκ] at b1
  have b2 := cm_bij (K := Kw w (n + 1)) (K' := Kw w (n + 1)) (ti w) (ti w) (transposeInv_transposeInv₂ w) (transposeInv_transposeInv₂ w) (fun _ h => transposeInv_mem_maximalCompact w h)
    (fun _ h => transposeInv_mem_maximalCompact w h) (tk w (n + 1) k)
  rw [ti_tk_eq_inv] at b2
  set Φ := cm (K := Kw w' (n + 1)) (K' := Kw w (n + 1)) (ConjugateTransposeInverse hw) (fun _ h => conjugateTransposeInverse_mem_maximalCompact hw h) with hΦ
  have hD1 : (InverseHeckeCosets (n := n) h0 h1 w' k : Set _) = UnitaryTraceComparison.dc (Kw w' (n + 1)) (tk w' (n + 1) k)⁻¹ := by ext c; simp [mem_inverseHeckeCosets_iff]
  have hD2 : (InverseHeckeCosets (n := n) h0 h1 w k : Set _) = UnitaryTraceComparison.dc (Kw w (n + 1)) (tk w (n + 1) k)⁻¹ := by ext c; simp [mem_inverseHeckeCosets_iff]
  have hD : (((InverseHeckeCosets (n := n) h0 h1 w' k).image Φ : Finset _) : Set _) = UnitaryTraceComparison.dc (Kw w (n + 1)) (tk w (n + 1) k) := by
    rw [Finset.coe_image, hD1]; exact b1.image_eq
  obtain ⟨r, hr1, hr2⟩ := common (tk w (n + 1) k) ((InverseHeckeCosets (n := n) h0 h1 w' k).image Φ) (InverseHeckeCosets h0 h1 w k) _
    (fun c hc => by rw [← hD]; exact hc) (by rw [hD, hD2]; exact b2) (fun c hc => (mem_inverseHeckeCosets_iff h0 h1).1 hc)
  refine ⟨fun c => ConjugateTransposeInverse hw' (r (Φ c)), fun c hc => ?_, fun f hf X => ?_⟩
  · have h3 := hr1 (Φ c) (Finset.mem_image_of_mem _ hc)
    have h4 := congrArg (cm (K := Kw w (n + 1)) (K' := Kw w' (n + 1)) (ConjugateTransposeInverse hw') (fun _ h => conjugateTransposeInverse_mem_maximalCompact hw' h)) h3
    rw [cm_mk] at h4
    rw [h4]
    induction c using QuotientGroup.induction_on with | _ c =>
    rw [hΦ, cm_mk, cm_mk, Jm_Jm_eq_self]
  · have inj : Set.InjOn Φ (InverseHeckeCosets (n := n) h0 h1 w' k : Set _) := by rw [hD1]; exact b1.2.1
    rw [← hr2 f hf X, Finset.sum_image inj]
    exact Finset.sum_congr rfl fun c _ => by rw [Jm_Jm_eq_self]
end ops
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.ExpansionSeparation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
section tm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {X : SpectralExpansionFamily E (n + 1)} {W : UnitaryTraceComparison.Half E} {R S : Finset (Pl E)}
  (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) (ok : X.Ok W R) (hRS : R ⊆ S)

def lt (X : SpectralExpansionFamily E (n + 1)) (W : UnitaryTraceComparison.Half E) (i : X.ι) (w : Pl E) : Multiset ℂ :=
  if w ∈ W.W then sg X i w else (sg X i (cP w)).map (·⁻¹)
def ee (X : SpectralExpansionFamily E (n + 1)) (W : UnitaryTraceComparison.Half E) (i : X.ι) (p : Pl E × ℕ) : ℂ := ev p.1 (n + 1) p.2 (lt X W i p.1)

def Spn (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (τ τ' : ProductTestFunction₅ E (n + 1)) : Prop :=
  (∀ w ∈ S, τ'.f w = τ.f w) ∧ ∀ w ∈ W.W, w ∉ S → BiInv (Kw w (n + 1)) (τ'.f w)

include h0 h1 in
theorem cj_and_biInv_hL {w : Pl E} (t : GLv (Fin (n + 1)) w) {f : GLv (Fin (n + 1)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (Kw w (n + 1)) f) :
    IsCompactConjugationInvariant (hL t f) ∧ BiInv (Kw w (n + 1)) (hL t f) := by
  have a := (h1 h0 E w (n + 1) t).2 f hf hb
  exact ⟨((h1 h0 E w (n + 1) 1).2 _ a.2.1 a.2.2.1).1, a.2.2.1⟩

theorem span_up₂ {τ τ' : ProductTestFunction₅ E (n + 1)} (hs : Spn W S τ τ') {w : Pl E} (hS : w ∉ S) {g : GLv (Fin (n + 1)) w → ℂ} (hg : IsCompactConjugationInvariant g)
    (hb : BiInv (Kw w (n + 1)) g) : Spn W S τ (upd τ' w g hg) := by
  refine ⟨fun u hu => ?_, fun u hu hs' => ?_⟩
  · rw [update_testFunction_of_ne _ _ _ (fun e => hS (by subst e; exact hu))]; exact hs.1 u hu
  · by_cases e : u = w
    · subst e; rw [update_self₂]; exact hb
    · rw [update_testFunction_of_ne _ _ _ e]; exact hs.2 u hu hs'

include ok hRS in
theorem term_update_eq_mul_of_character_eq {τ' : ProductTestFunction₅ E (n + 1)} {w : Pl E} (hw : w ∈ W.W) (hs : w ∉ S) (hb : BiInv (Kw w (n + 1)) (τ'.f w))
    {g : GLv (Fin (n + 1)) w → ℂ} (hg : IsCompactConjugationInvariant g) (hgb : BiInv (Kw w (n + 1)) g) (x : ℂ) (i : X.ι)
    (hx : ∀ α, X.s i w = some α → X.θ i w g = x * X.θ i w (τ'.f w)) :
    X.tm W i (upd τ' w g hg) = x * X.tm W i τ' := by
  have hR : w ∉ R := fun h => hs (hRS h)
  refine fp_step W.W _ _ w x hw (fun u _ e => by rw [update_testFunction_of_ne _ _ _ e]) ?_ (fs ok i τ')
  rw [update_self₂]
  cases h : X.s i w with
  | none => rw [ok.nsp i w hw hR h g hg hgb, ok.nsp i w hw hR h _ (τ'.cj w) hb, mul_zero]
  | some α => exact hx α h

include h0 h1 ok hRS in
theorem term_update_heckeTranslate_eq_mul {τ' : ProductTestFunction₅ E (n + 1)} {w : Pl E} (hw : w ∈ W.W) (hs : w ∉ S) (hb : BiInv (Kw w (n + 1)) (τ'.f w)) {k : ℕ} (hk : k ≤ n + 1)
    (hg : IsCompactConjugationInvariant (hL (tk w (n + 1) k) (τ'.f w))) (i : X.ι) :
    X.tm W i (upd τ' w _ hg) = ee X W i (w, k) * X.tm W i τ' := by
  refine term_update_eq_mul_of_character_eq ok hRS hw hs hb hg (cj_and_biInv_hL h0 h1 _ (τ'.cj w).1 hb).2 _ i fun α h => ?_
  have := ((ok.sph i w hw (fun h => hs (hRS h)) α h).2.2.2 _ (τ'.cj w) hb k hk).1
  rw [this]
  simp [ee, lt, hw, sg, h]

include h0 h1 ok hRS in
theorem tm_upd_eq_ee_mul_tm {τ' : ProductTestFunction₅ E (n + 1)} {w w' : Pl E} (hcw : cP w' = w) (hw : w ∈ W.W) (hs : w ∉ S) (hb : BiInv (Kw w (n + 1)) (τ'.f w)) {k : ℕ} (hk : k ≤ n + 1)
    (hg : IsCompactConjugationInvariant (hL (tk w (n + 1) k)⁻¹ (τ'.f w))) (i : X.ι) :
    X.tm W i (upd τ' w _ hg) = ee X W i (w', k) * X.tm W i τ' := by
  refine term_update_eq_mul_of_character_eq ok hRS hw hs hb hg (cj_and_biInv_hL h0 h1 _ (τ'.cj w).1 hb).2 _ i fun α h => ?_
  have := ((ok.sph i w hw (fun h => hs (hRS h)) α h).2.2.2 _ (τ'.cj w) hb k hk).2
  rw [this]
  have hn : w' ∉ W.W := by
    have := cP_notMem_of_mem_half W hw
    rwa [← hcw, cc] at this
  have hq : SymplecticTransfer.qv w' = SymplecticTransfer.qv w := by rw [← hcw, UnitaryConverseTheorem.qv_conjPlace₂]
  congr 1
  simp only [ee, lt, hn, if_false, hcw, sg, h, ev, hq, Option.getD_some]

theorem prod_split {α : Type} (P : α → Prop) (e : α → ℂ) (l : List α) :
    (l.map e).prod = ((l.filter fun p => ¬ P p).map e).prod * ((l.filter P).map e).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hp : P p <;> simp [List.filter_cons, hp, ih] <;> ring
variable [IsTopologicalGroup (SimpleTraceFormula.GF E (n + 1))]
include h0 h1 ok hRS in
theorem wW {τ : ProductTestFunction₅ E (n + 1)} (l : List (Pl E × ℕ)) (hl : ∀ p ∈ l, p.1 ∈ W.W ∧ p.1 ∉ S ∧ p.2 ≤ n + 1) (τ' : ProductTestFunction₅ E (n + 1)) (hs : Spn W S τ τ') :
    ∃ τ'', Spn W S τ τ'' ∧ wd l (fH W τ') = fH W τ'' ∧ ∀ i, X.tm W i τ'' = (l.map (ee X W i)).prod * X.tm W i τ' := by
  induction l with
  | nil => exact ⟨τ', hs, rfl, fun i => by simp⟩
  | cons p l ih =>
    obtain ⟨τ₁, s1, e1, t1⟩ := ih fun q hq => hl q (by simp [hq])
    obtain ⟨hw, hS, hk⟩ := hl p (by simp)
    have hb := s1.2 _ hw hS
    have o := cj_and_biInv_hL h0 h1 (tk p.1 (n + 1) p.2) (τ₁.cj p.1).1 hb
    refine ⟨upd τ₁ p.1 _ o.1, span_up₂ s1 hS o.1 o.2, ?_, fun i => ?_⟩
    · rw [wd_cons, e1]; exact heckeOperator_twistedTestFunction_eq_update W h0 h1 hw _ _
    · rw [term_update_heckeTranslate_eq_mul h0 h1 ok hRS hw hS hb hk, t1, List.map_cons, List.prod_cons, mul_assoc]
end tm
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.ExpansionSeparation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
section dd
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (S0 : UnitaryBaseChange.SoftAt (A0 E n)) (hP : UnitaryBaseChange.EllipticOrbitsProperAt (A0 E n)) (hF : UnitaryBaseChange.FinAt (A0 E n))
  (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hμ1 : μ.IsHaarMeasure) (hμ2 : μ.IsMulRightInvariant)
  (M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (I : Module.End ℂ M.Y) (hI : ∀ x, I * M.π x = M.π (star x)⁻¹ * I)
  (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) [IsTopologicalGroup (SimpleTraceFormula.GF E (n + 1))]

include S0 hP hF hμ1 hμ2 hM in
theorem distribution_zero : DD l μ M I (0 : SimpleTraceFormula.GF E (n + 1) → ℂ) = 0 := by
  have := distribution_smul_add S0 hP hF l μ hμ1 hμ2 M hM I (φ := 0) (φ' := 0) (-1) locallyConstantCompactSupport_zero₂ locallyConstantCompactSupport_zero₂
  simpa using this

include S0 hP hF hμ1 hμ2 hM in
theorem distribution_smul {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (c : ℂ) (hf : IsLocallyConstantCompactSupport₂ φ) : DD l μ M I (c • φ) = c * DD l μ M I φ := by
  have := distribution_smul_add S0 hP hF l μ hμ1 hμ2 M hM I (φ := φ) (φ' := 0) c hf locallyConstantCompactSupport_zero₂
  rw [distribution_zero S0 hP hF l μ hμ1 hμ2 M hM I, add_zero, add_zero] at this
  exact this

include S0 hP hF hμ1 hμ2 hM in
theorem distribution_sum {ι : Type} (F : Finset ι) (Φ : ι → SimpleTraceFormula.GF E (n + 1) → ℂ) (h : ∀ i ∈ F, IsLocallyConstantCompactSupport₂ (Φ i)) :
    DD l μ M I (fun x => ∑ i ∈ F, Φ i x) = ∑ i ∈ F, DD l μ M I (Φ i) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact distribution_zero S0 hP hF l μ hμ1 hμ2 M hM I
  | insert a s ha ih =>
    have i1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := distribution_smul_add S0 hP hF l μ hμ1 hμ2 M hM I 1 (h a (Finset.mem_insert_self _ _))
      (lcc_finset_sum s Φ fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [i1, one_mul] at this
    rw [Finset.sum_insert ha, ← this]
    congr 1
    funext x
    simp [Finset.sum_insert ha]

include S0 hP hF hμ1 hμ2 hM hI in
theorem distribution_right_translate_eq_left_translate {w' w : Pl E} (hw : cP w' = w) (c : GLv (Fin (n + 1)) w') {Ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hΨ : IsLocallyConstantCompactSupport₂ Ψ) :
    DD l μ M I (fun x => Ψ (x * finiteAdelicPlaceInclusion w' c)) = DD l μ M I (fun x => Ψ (finiteAdelicPlaceInclusion w (ConjugateTransposeInverse hw c) * x)) := by
  have := distribution_twistedConj S0 hP l μ hμ1 hμ2 M hM I hI (φ := fun x => Ψ (x * finiteAdelicPlaceInclusion w' c)) (locConstCompact_mul_right _ hΨ) (finiteAdelicPlaceInclusion w' c)⁻¹
  rw [← this]
  congr 1
  funext x
  rw [star_inv, inv_star_localEmbedding hw, inv_mul_cancel_right]

include S0 hP hF hμ1 hμ2 hM hI h0 h1 in
theorem distribution_heckeOperator_eq_leftTranslateSum {w' w : Pl E} (hw : cP w' = w) (k : ℕ) (r : GLv (Fin (n + 1)) w' ⧸ Kw w' (n + 1) → GLv (Fin (n + 1)) w')
    (hr : ∀ c ∈ InverseHeckeCosets h0 h1 w' k, (r c : GLv (Fin (n + 1)) w' ⧸ Kw w' (n + 1)) = c) {Ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hΨ : IsLocallyConstantCompactSupport₂ Ψ) (hR : IsRightInvariantAtPlace w' Ψ) :
    DD l μ M I (hT w' k Ψ) = DD l μ M I (LeftTranslationSum (InverseHeckeCosets h0 h1 w' k) (fun c => finiteAdelicPlaceInclusion w (ConjugateTransposeInverse hw (r c))) Ψ) := by
  have e1 : hT w' k Ψ = fun x => ∑ c ∈ InverseHeckeCosets h0 h1 w' k, Ψ (x * finiteAdelicPlaceInclusion w' (r c)) := by
    funext x
    rw [hT_eq h0 h1]
    refine Finset.sum_congr rfl fun c hc => rk_rep hR x ?_
    rw [QuotientGroup.out_eq', hr c hc]
  have e2 : LeftTranslationSum (InverseHeckeCosets h0 h1 w' k) (fun c => finiteAdelicPlaceInclusion w (ConjugateTransposeInverse hw (r c))) Ψ = fun x => ∑ c ∈ InverseHeckeCosets h0 h1 w' k, Ψ (finiteAdelicPlaceInclusion w (ConjugateTransposeInverse hw (r c)) * x) := rfl
  rw [e1, e2, distribution_sum S0 hP hF l μ hμ1 hμ2 M hM I _ _ fun c _ => locConstCompact_mul_right _ hΨ,
    distribution_sum S0 hP hF l μ hμ1 hμ2 M hM I _ _ fun c _ => locConstCompact_mul_left _ hΨ]
  exact Finset.sum_congr rfl fun c _ => distribution_right_translate_eq_left_translate S0 hP hF l μ hμ1 hμ2 M hM I hI hw _ hΨ

include h0 h1 in
theorem wd_rk {w' : Pl E} (l' : List (Pl E × ℕ)) {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : IsRightInvariantAtPlace w' ψ) : IsRightInvariantAtPlace w' (wd l' ψ) := by
  induction l' with
  | nil => exact h
  | cons p l' ih =>
    rw [wd_cons]
    by_cases e : w' = p.1
    · rw [← e]; exact rk_same h0 h1 _ (by rw [e] at ih ⊢; exact ih)
    · exact rk_ne h0 h1 e _ ih

variable {X : SpectralExpansionFamily E (n + 1)} {W : UnitaryTraceComparison.Half E} {R S : Finset (Pl E)} (ok : X.Ok W R) (hRS : R ⊆ S) (hl : ∀ τ' : ProductTestFunction₅ E (n + 1), IsLocallyConstantCompactSupport₂ (fH W τ'))

include S0 hP hF hμ1 hμ2 hM hI h0 h1 ok hRS hl in
theorem exists_testFunction_distribution_eq {τ : ProductTestFunction₅ E (n + 1)} (L : List (Pl E × ℕ)) (hL' : ∀ p ∈ L, cP p.1 ∈ W.W ∧ cP p.1 ∉ S ∧ p.2 ≤ n + 1) (τ' : ProductTestFunction₅ E (n + 1)) (hs : Spn W S τ τ') :
    ∃ τ'', Spn W S τ τ'' ∧ DD l μ M I (wd L (fH W τ')) = DD l μ M I (fH W τ'') ∧
      ∀ i, X.tm W i τ'' = (L.map (ee X W i)).prod * X.tm W i τ' := by
  induction L generalizing τ' with
  | nil => exact ⟨τ', hs, rfl, fun i => by simp⟩
  | cons p L ih =>
    obtain ⟨hw, hS, hk⟩ := hL' p (by simp)
    have hb := hs.2 _ hw hS
    obtain ⟨r, hr1, hr2⟩ := tv (n := n) h0 h1 (rfl : cP p.1 = cP p.1) p.2
    have o := cj_and_biInv_hL h0 h1 (tk (cP p.1) (n + 1) p.2)⁻¹ (τ'.cj (cP p.1)).1 hb
    have hR : IsRightInvariantAtPlace p.1 (fH W τ') := by
      have := rightInvariant_twistedTestFunction W hw hb
      rwa [cc] at this
    obtain ⟨τ'', s2, e2, t2⟩ := ih (fun q hq => hL' q (by simp [hq])) (upd τ' (cP p.1) _ o.1) (span_up₂ hs hS o.1 o.2)
    refine ⟨τ'', s2, ?_, fun i => ?_⟩
    · rw [wd_cons, distribution_heckeOperator_eq_leftTranslateSum S0 hP hF l μ hμ1 hμ2 M hM I hI h0 h1 rfl p.2 r hr1 (lcc_wd h0 h1 _ (hl τ')) (wd_rk h0 h1 _ hR),
        ← heckeWord_comm_leftTranslateSum h0 h1, Lf_fH_eq_fH_upd W _ hw hb _ o.2 o.1 _ fun X' => ?_]
      · exact e2
      · rw [hr2 _ (fun κ hκ x => (hb κ hκ x).1), heckeTranslate_inv_eq_sum_inverseHeckeCosets h0 h1 _ _ (τ'.cj _).1 hb]
    · rw [t2, tm_upd_eq_ee_mul_tm h0 h1 ok hRS rfl hw hS hb hk, List.map_cons, List.prod_cons]
      ring

include S0 hP hF hμ1 hμ2 hM hI h0 h1 ok hRS hl in
theorem wAll {τ : ProductTestFunction₅ E (n + 1)} (L : List (Pl E × ℕ))
    (hL' : ∀ p ∈ L, (p.1 ∈ W.W ∧ p.1 ∉ S ∨ cP p.1 ∈ W.W ∧ cP p.1 ∉ S) ∧ p.2 ≤ n + 1) (τ' : ProductTestFunction₅ E (n + 1)) (hs : Spn W S τ τ') :
    ∃ τ'', Spn W S τ τ'' ∧ DD l μ M I (wd L (fH W τ')) = DD l μ M I (fH W τ'') ∧
      ∀ i, X.tm W i τ'' = (L.map (ee X W i)).prod * X.tm W i τ' := by
  obtain ⟨τ₁, s1, e1, t1⟩ := wW (X := X) h0 h1 ok hRS (L.filter fun p => p.1 ∈ W.W) (fun p hp => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hp
    have b' : p.1 ∈ W.W := by simpa using b
    obtain ⟨⟨c, d⟩ | ⟨c, d⟩, e⟩ := hL' p a
    · exact ⟨c, d, e⟩
    · exact absurd c (cP_notMem_of_mem_half W b')) τ' hs
  obtain ⟨τ'', s2, e2, t2⟩ := exists_testFunction_distribution_eq S0 hP hF l μ hμ1 hμ2 M hM I hI h0 h1 ok hRS hl (L.filter fun p => ¬ p.1 ∈ W.W) (fun p hp => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hp
    have b' : p.1 ∉ W.W := by simpa using b
    obtain ⟨⟨c, d⟩ | ⟨c, d⟩, e⟩ := hL' p a
    · exact absurd c b'
    · exact ⟨c, d, e⟩) τ₁ s1
  refine ⟨τ'', s2, ?_, fun i => ?_⟩
  · rw [wd_split h0 h1 (fun p => p.1 ∈ W.W) L (fun p _ q _ h h' e => h' (e ▸ h)), e1]
    exact e2
  · rw [t2, t1, prod_split (fun p : Pl E × ℕ => p.1 ∈ W.W) (ee X W i) L]
    ring
end dd
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.ExpansionSeparation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
section lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem vol_ne (μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hμ1 : μ.IsHaarMeasure) : μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} ≠ 0 := by
  have e : {x | e0 E (n + 1) x ∈ EverywhereIntegralSet E (n + 1)} = (e0 E (n + 1)) ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) : Set (SimpleTraceFormula.GF E (n + 1))) := by
    ext x; exact UnitaryOrbitalIntegral.mem_adelicMaximalCompact_iff₂
  rw [e]
  have ho : IsOpen ((e0 E (n + 1)) ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) : Set (SimpleTraceFormula.GF E (n + 1)))) :=
    LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage (e0 E (n + 1)).continuous
  have hc : IsCompact ((e0 E (n + 1)) ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) : Set (SimpleTraceFormula.GF E (n + 1)))) :=
    ((e0 E (n + 1)).toHomeomorph.isCompact_preimage).2 AutomorphicRepresentationsGL.Loc.Kf_compact
  have hn : ((e0 E (n + 1)) ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) : Set (SimpleTraceFormula.GF E (n + 1)))).Nonempty :=
    ⟨1, by simp [one_mem]⟩
  exact (ENNReal.toReal_ne_zero).2 ⟨(ho.measure_pos μ hn).ne', hc.measure_lt_top.ne⟩

theorem principalCongruenceSubgroup_le_maximalCompact₄ (h0 : LocalOrbitalIntegralBasics) (w : Pl E) (N m : ℕ) : PrincipalCongruenceSubgroup₆ w N m ≤ Kw w N := fun g hg =>
  ((((h0 E w N).2.2.2.2.2.1 m).2.2.1 g).1 hg).1

theorem Jm_mem_Km (h0 : LocalOrbitalIntegralBasics) {w u : Pl E} (hc : cP w = u) {N m : ℕ} {x : GLv (Fin N) w} (hx : x ∈ PrincipalCongruenceSubgroup₆ w N m) : ConjugateTransposeInverse hc x ∈ PrincipalCongruenceSubgroup₆ u N m := by
  have c1 := ((h0 E w N).2.2.2.2.2.1 m).2.2.1
  have c2 := ((h0 E u N).2.2.2.2.2.1 m).2.2.1
  have hi : x⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m := inv_mem hx
  have hq : SymplecticTransfer.qv u = SymplecticTransfer.qv w := by rw [← hc, UnitaryConverseTheorem.qv_conjPlace₂]
  refine (c2 _).2 ⟨conjugateTransposeInverse_mem_maximalCompact hc ((c1 _).1 hx).1, fun i j => ?_⟩
  have := ((c1 _).1 hi).2 j i
  rw [hq]
  refine le_trans (le_of_eq ?_) this
  rw [val_conjugateTransposeInverse, ← UnitaryConverseTheorem.norm_cL hc]
  congr 1
  simp [Matrix.sub_apply, Matrix.one_apply, eq_comm, map_sub, apply_ite (UnitaryLift.cL hc)]

theorem lev_bi (h0 : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)) (m : Pl E → ℕ) (hc : ∀ w, m (cP w) = m w)
    (hm : ∀ w ∈ W.W, BiInv (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) (τ.f w)) : BiInv (Lev (n + 1) m) (fH W τ) := fun k hk x => by
  have hk' : ∀ w, cp w k ∈ PrincipalCongruenceSubgroup₆ w (n + 1) (m w) := fun w => (Subgroup.mem_iInf.1 hk) w
  have hK : ∀ w, cp w k ∈ Kw w (n + 1) := fun w => principalCongruenceSubgroup_le_maximalCompact₄ h0 _ _ _ (hk' w)
  have hJ : ∀ w, ConjugateTransposeInverse (cc w) (cp (cP w) k) ∈ PrincipalCongruenceSubgroup₆ w (n + 1) (m w) := fun w => by
    have := Jm_mem_Km h0 (cc w) (hk' (cP w))
    rwa [hc] at this
  constructor
  · refine fH_eq_of_local_values_eq W (fun u hu => ?_) fun hx u hu => ?_
    · rw [map_mul, Subgroup.mul_mem_cancel_left _ (hK u)]
    · have hb := conjugateTransposeInverse_mem_maximalCompact (cc u) (hx _ (cP_notMem_of_mem_half W hu))
      set b := ConjugateTransposeInverse (cc u) (cp (cP u) x) with hbd
      have e : cp u (twistedNorm₂ (k * x)) = ConjugateTransposeInverse (cc u) (cp (cP u) k) * (b * cp u k * b⁻¹) * (b * cp u x) := by
        rw [cp_nrmT_eq_Jm_mul, map_mul, map_mul, map_mul, hbd]; group
      have hn := ((h0 E u (n + 1)).2.2.2.2.2.1 (m u)).2.2.2 b hb _ (hk' u)
      rw [e, mul_assoc, (hm u hu _ (hJ u) _).1, (hm u hu _ hn _).1, cp_nrmT_eq_Jm_mul]
  · refine fH_eq_of_local_values_eq W (fun u hu => ?_) fun hx u hu => ?_
    · rw [map_mul, Subgroup.mul_mem_cancel_right _ (hK u)]
    · have hb := conjugateTransposeInverse_mem_maximalCompact (cc u) (hx _ (cP_notMem_of_mem_half W hu))
      set b := ConjugateTransposeInverse (cc u) (cp (cP u) x) with hbd
      have e : cp u (twistedNorm₂ (x * k)) = (b * ConjugateTransposeInverse (cc u) (cp (cP u) k) * b⁻¹) * (b * cp u x) * cp u k := by
        rw [cp_nrmT_eq_Jm_mul, map_mul, map_mul, map_mul, hbd]; group
      have hn := ((h0 E u (n + 1)).2.2.2.2.2.1 (m u)).2.2.2 b hb _ (hJ u)
      rw [e, (hm u hu _ (hk' u) _).2, (hm u hu _ hn _).1, cp_nrmT_eq_Jm_mul]
end lev
section sel
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem exists_mvPolynomial_evP_eq_one_and_eq_zero (T : Finset (Pl E → Multiset ℂ)) (s : Pl E → Multiset ℂ) (A : Set (Pl E))
    (hT : ∀ pt ∈ T, ∃ w ∈ A, ∃ k : Fin (n + 1), ev w (n + 1) (k + 1) (pt w) ≠ ev w (n + 1) (k + 1) (s w)) :
    ∃ (V : Finset (Pl E)) (P : MvPolynomial (V × Fin (n + 1)) ℂ), (∀ w ∈ V, w ∈ A) ∧ evP V P s = 1 ∧ ∀ pt ∈ T, evP V P pt = 0 := by
  have h' : ∀ a : T, ∃ w, w ∈ A ∧ ∃ k : Fin (n + 1), ev w (n + 1) (k + 1) (a.1 w) ≠ ev w (n + 1) (k + 1) (s w) := fun a => by
    obtain ⟨w, hw, k, hk⟩ := hT a.1 a.2
    exact ⟨w, hw, k, hk⟩
  choose ww hww kk hkk using h'
  let V : Finset (Pl E) := Finset.univ.image ww
  have hV : ∀ a, ww a ∈ V := fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)
  let ca : T → ℂ := fun a => ev (ww a) (n + 1) (kk a + 1) (a.1 (ww a))
  let cb : T → ℂ := fun a => ev (ww a) (n + 1) (kk a + 1) (s (ww a))
  let P : MvPolynomial (V × Fin (n + 1)) ℂ := ∏ a : T, (MvPolynomial.C (cb a - ca a)⁻¹ * (MvPolynomial.X (⟨ww a, hV a⟩, kk a) - MvPolynomial.C (ca a)))
  have ev1 : ∀ q, evP V P q = ∏ a : T, (cb a - ca a)⁻¹ * (ev (ww a) (n + 1) (kk a + 1) (q (ww a)) - ca a) := fun q => by
    simp [evP, P, map_prod]
  refine ⟨V, P, fun w hw => ?_, ?_, fun pt hp => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
    exact hww a
  · rw [ev1]
    refine Finset.prod_eq_one fun a _ => inv_mul_cancel₀ (sub_ne_zero.2 fun h => hkk a h.symm)
  · rw [ev1]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨pt, hp⟩ : T)) ?_
    simp [ca]
end sel
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.ExpansionSeparation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
theorem flat_prod {α β : Type} (L : List α) (g : α → β) (m : α → ℕ) (e : β → ℂ) :
    ((L.flatMap fun p => List.replicate (m p) (g p)).map e).prod = (L.map fun p => e (g p) ^ m p).prod := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [List.flatMap_cons, ih]

theorem sep_ev {E : Type} [Field E] [NumberField E] {n : ℕ} {w : Pl E} {a b : Multiset ℂ} (ha : Multiset.card a = n + 1)
    (hb : Multiset.card b = n + 1) (h : a ≠ b) : ∃ k : Fin (n + 1), ev w (n + 1) (k + 1) a ≠ ev w (n + 1) (k + 1) b := by
  by_contra hno
  push Not at hno
  refine h (multiset_eq_of_esymm_eq₄ ha hb fun k hk => ?_)
  cases k with
  | zero => simp [Multiset.esymm]
  | succ j =>
    have := hno ⟨j, by omega⟩
    have q : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
    exact mul_left_cancel₀ (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto) this

section dd
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (S0 : UnitaryBaseChange.SoftAt (A0 E n)) (hP : UnitaryBaseChange.EllipticOrbitsProperAt (A0 E n)) (hF : UnitaryBaseChange.FinAt (A0 E n))
  (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hμ1 : μ.IsHaarMeasure) (hμ2 : μ.IsMulRightInvariant)
  (M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (I : Module.End ℂ M.Y) (hI : ∀ x, I * M.π x = M.π (star x)⁻¹ * I)
  (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) [IsTopologicalGroup (SimpleTraceFormula.GF E (n + 1))]
  {X : SpectralExpansionFamily E (n + 1)} {W : UnitaryTraceComparison.Half E} {R S : Finset (Pl E)} (ok : X.Ok W R) (hRS : R ⊆ S) (hl : ∀ τ' : ProductTestFunction₅ E (n + 1), IsLocallyConstantCompactSupport₂ (fH W τ'))

include S0 hP hF hμ1 hμ2 hM hI h0 h1 ok hRS hl in
theorem distribution_heckePolynomial_eq_mul_sum {τ : ProductTestFunction₅ E (n + 1)} (hτ : Spn W S τ τ) (V : Finset (Pl E)) (P : MvPolynomial (V × Fin (n + 1)) ℂ)
    (hV : ∀ w ∈ V, w ∈ W.W ∧ w ∉ S ∨ cP w ∈ W.W ∧ cP w ∉ S) (c : ℂ)
    (hval : ∀ τ', Spn W S τ τ' → DD l μ M I (fH W τ') = c * X.val W τ') (F : Finset X.ι)
    (hFs : ∀ i, X.c i * X.tm W i τ ≠ 0 → i ∈ F) :
    DD l μ M I (UnitaryTraceFormula.hP V P (fH W τ)) = c * ∑ i ∈ F, X.c i * X.tm W i τ * evP V P (lt X W i) := by
  let g : V × Fin (n + 1) → Pl E × ℕ := fun p => (p.1.1, p.2 + 1)
  let G : ((V × Fin (n + 1)) →₀ ℕ) → SimpleTraceFormula.GF E (n + 1) → ℂ := fun m =>
    (Finset.univ.toList).foldr (fun p ψ => (hT p.1.1 (p.2 + 1))^[m p] ψ) (fH W τ)
  have hG : ∀ m, G m = wd ((Finset.univ.toList).flatMap fun p => List.replicate (m p) (g p)) (fH W τ) := fun m =>
    fold_eq (Finset.univ.toList) g m _
  have hGl : ∀ m, IsLocallyConstantCompactSupport₂ (G m) := fun m => by rw [hG]; exact lcc_wd h0 h1 _ (hl τ)
  have key : ∀ m, DD l μ M I (G m) = c * ∑ i ∈ F, (∏ p, ee X W i (g p) ^ m p) * (X.c i * X.tm W i τ) := fun m => by
    obtain ⟨τ'', s2, e2, t2⟩ := wAll S0 hP hF l μ hμ1 hμ2 M hM I hI h0 h1 ok hRS hl
      ((Finset.univ.toList).flatMap fun p => List.replicate (m p) (g p)) (fun p hp => by
        obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hp
        obtain rfl := List.eq_of_mem_replicate hq
        exact ⟨hV _ q.1.2, by have := q.2.2; show (q.2 : ℕ) + 1 ≤ n + 1; omega⟩) τ hτ
    rw [hG, e2, hval τ'' s2]
    congr 1
    unfold SpectralExpansionFamily.val
    have ee1 : ∀ i, X.c i * X.tm W i τ'' = (∏ p, ee X W i (g p) ^ m p) * (X.c i * X.tm W i τ) := fun i => by
      rw [t2, flat_prod, Finset.prod_map_toList]; ring
    simp_rw [ee1]
    refine finsum_eq_sum_of_support_subset _ fun i hi => hFs i (right_ne_zero_of_mul hi)
  have e1 : UnitaryTraceFormula.hP V P (fH W τ) = fun x => ∑ m ∈ P.support, (P.coeff m • G m) x := by
    funext x
    simp only [UnitaryTraceFormula.hP, Finset.sum_apply]
    rfl
  rw [e1, distribution_sum S0 hP hF l μ hμ1 hμ2 M hM I _ _ fun m _ => ?_]
  · simp_rw [distribution_smul S0 hP hF l μ hμ1 hμ2 M hM I _ (hGl _), key]
    simp only [evP, MvPolynomial.eval_eq', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    have : ∀ p : V × Fin (n + 1), ee X W i (g p) = ev p.1.1 (n + 1) (p.2 + 1) (lt X W i p.1.1) := fun p => rfl
    simp only [this]
    ring
  · simpa using lcc_smul_add (P.coeff m) (hGl m) locallyConstantCompactSupport_zero₂
end dd
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.ExpansionSeparation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedDistributionEigensystem
section dd
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (S0 : UnitaryBaseChange.SoftAt (A0 E n)) (hP : UnitaryBaseChange.EllipticOrbitsProperAt (A0 E n)) (hF : UnitaryBaseChange.FinAt (A0 E n))
  (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hμ1 : μ.IsHaarMeasure) (hμ2 : μ.IsMulRightInvariant)
  (M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (I : Module.End ℂ M.Y) (hI : ∀ x, I * M.π x = M.π (star x)⁻¹ * I)
  (h0 : LocalOrbitalIntegralBasics) (h1 : HeckePreservesSpherical) [IsTopologicalGroup (SimpleTraceFormula.GF E (n + 1))]
  {X : SpectralExpansionFamily E (n + 1)} {W : UnitaryTraceComparison.Half E} {R S : Finset (Pl E)} (ok : X.Ok W R) (hRS : R ⊆ S) (hl : ∀ τ' : ProductTestFunction₅ E (n + 1), IsLocallyConstantCompactSupport₂ (fH W τ'))

def lvl (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (m : Pl E → ℕ) (w : Pl E) : ℕ :=
  if w ∈ W.W ∧ w ∈ S then m w else if cP w ∈ W.W ∧ cP w ∈ S then m (cP w) else 0

theorem lvl_c (m : Pl E → ℕ) (w : Pl E) : lvl W S m (cP w) = lvl W S m w := by
  unfold lvl
  by_cases a : w ∈ W.W ∧ w ∈ S
  · have : ¬ (cP w ∈ W.W ∧ cP w ∈ S) := fun h => cP_notMem_of_mem_half W a.1 h.1
    rw [if_neg this, if_pos (by rw [cc]; exact a), if_pos a, cc]
  · by_cases b : cP w ∈ W.W ∧ cP w ∈ S
    · rw [if_pos b, if_neg a, if_pos b]
    · rw [if_neg b, if_neg (by rw [cc]; exact a), if_neg a, if_neg b]

theorem lvl_0 (m : Pl E → ℕ) {w : Pl E} (h : w ∈ W.W ∧ w ∉ S ∨ cP w ∈ W.W ∧ cP w ∉ S) : lvl W S m w = 0 := by
  unfold lvl
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_neg fun h => b h.2, if_neg fun h => cP_notMem_of_mem_half W a h.1]
  · have : w ∉ W.W := by
      have := cP_notMem_of_mem_half W a
      rwa [cc] at this
    rw [if_neg fun h => this h.1, if_neg fun h => b h.2]

theorem lvl_i (m : Pl E → ℕ) {w : Pl E} (h : cP w = w) : lvl W S m w = 0 := by
  have hw : w ∉ W.W := fun a => cP_notMem_of_mem_half W a (by rw [h]; exact a)
  unfold lvl
  rw [if_neg fun a => hw a.1, if_neg fun a => hw (by rw [← h]; exact a.1)]

theorem lvl_ae (m : Pl E → ℕ) : ∀ᶠ w in cofinite, lvl W S m w = 0 := by
  have : ((S ∪ S.image cP : Finset (Pl E)) : Set (Pl E)).Finite := Finset.finite_toSet _
  filter_upwards [this.compl_mem_cofinite] with w hw
  have a : w ∉ S := fun h => hw (by simp [h])
  have b : cP w ∉ S := fun h => hw (by
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe, Set.mem_image]
    exact Or.inr ⟨cP w, h, cc w⟩)
  unfold lvl
  rw [if_neg fun h => a h.2, if_neg fun h => b h.2]

include h0 in
theorem lvl_bi (m : Pl E → ℕ) (τ : ProductTestFunction₅ E (n + 1)) (hm : ∀ w, BiInv (PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) (τ.f w))
    (hτ : ∀ w ∈ W.W, w ∉ S → τ.f w = one w (n + 1)) : ∀ w ∈ W.W, BiInv (PrincipalCongruenceSubgroup₆ w (n + 1) (lvl W S m w)) (τ.f w) := fun w hw => by
  by_cases hs : w ∈ S
  · have : lvl W S m w = m w := if_pos ⟨hw, hs⟩
    rw [this]; exact hm w
  · rw [lvl_0 m (Or.inl ⟨hw, hs⟩), hτ w hw hs, (h0 E w (n + 1)).2.2.2.2.1]
    exact one_bi w

include S0 hP hF hμ1 hμ2 hM hI h0 h1 ok hRS hl in
theorem core (hcard : ∀ (B : AutomorphicTensorProduct.Isob E) (w : Pl E), AutomorphicTensorProduct.SphI B w → Multiset.card (AutomorphicTensorProduct.satI B w) = AutomorphicTensorProduct.rank B)
    (hS : SpecAt l μ M I) {τ : ProductTestFunction₅ E (n + 1)} {u : Pl E} (huS : u ∈ S) (huW : u ∈ W.W) (hreg : SupportedOnRegularSemisimple (τ.f u))
    (hτ1 : ∀ w ∈ W.W, w ∉ S → τ.f w = one w (n + 1)) {c : ℂ} (hc : c ≠ 0)
    (hval : ∀ τ', Spn W S τ τ' → DD l μ M I (fH W τ') = c * X.val W τ') {lam : Pl E → Multiset ℂ}
    (hNC : ¬ IsNoncuspidalSystem W (wt l) lam) : X.part W S lam τ = 0 := by
  have hτ : Spn W S τ τ := ⟨fun _ _ => rfl, fun w hw hs => by rw [hτ1 w hw hs]; exact one_bi w⟩
  have hfin := fin_supp h0 ok τ
  set F := hfin.toFinset with hFd
  have hFi : ∀ i, X.c i * X.tm W i τ ≠ 0 ↔ i ∈ F := fun i => by simp [hFd]
  by_cases hex : ∃ i0 ∈ F, X.In W S lam i0
  swap
  · unfold SpectralExpansionFamily.part
    refine finsum_mem_of_eqOn_zero fun i hi => ?_
    by_contra h
    exact hex ⟨i, (hFi i).1 h, hi⟩
  obtain ⟨i0, hi0, hin0⟩ := hex
  obtain ⟨m, hmae, hmb⟩ := lev h0 τ
  have hg : ∀ i ∈ F, Gd X W S i := fun i hi => parametersDefinedOutside_of_ne_zero h0 h1 ok hRS τ hτ1 ((hFi i).2 hi)
  have clam : ∀ w ∈ W.W, w ∉ S → Multiset.card (lam w) = n + 1 := fun w hw hs =>
    (ok.sph i0 w hw (fun h => hs (hRS h)) _ (hin0 w hw hs)).1
  obtain ⟨𝒟, h𝒟, hbd⟩ := hS (lvl W S m) (lvl_ae m) (lvl_c m) (fun w h => lvl_i m h)
  let A : Set (Pl E) := {w | w ∈ W.W ∧ w ∉ S ∨ cP w ∈ W.W ∧ cP w ∉ S}
  let s : Pl E → Multiset ℂ := fun w => if w ∈ W.W then lam w else (lam (cP w)).map (·⁻¹)
  have sW : ∀ w, w ∈ W.W → s w = lam w := fun w h => if_pos h
  have sC : ∀ w, w ∈ W.W → s (cP w) = (lam w).map (·⁻¹) := fun w h => by
    show (if cP w ∈ W.W then _ else _) = _
    rw [if_neg (cP_notMem_of_mem_half W h), cc]
  let T : Finset (Pl E → Multiset ℂ) := (F.filter fun i => ¬ X.In W S lam i).image (lt X W) ∪ 𝒟.image AutomorphicTensorProduct.satI
  have hT : ∀ pt ∈ T, ∃ w ∈ A, ∃ k : Fin (n + 1), ev w (n + 1) (k + 1) (pt w) ≠ ev w (n + 1) (k + 1) (s w) := fun pt hpt => by
    rcases Finset.mem_union.1 hpt with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hiF, hnI⟩ := Finset.mem_filter.1 hi
      unfold SpectralExpansionFamily.In at hnI
      push Not at hnI
      obtain ⟨w, hw, hs, hne⟩ := hnI
      have g := hg i hiF
      have e1 : lt X W i w = sg X i w := if_pos hw
      refine ⟨w, Or.inl ⟨hw, hs⟩, ?_⟩
      rw [e1, sW w hw]
      exact sep_ev (card_satakeMultiset_eq_rank ok hRS g hw hs) (clam w hw hs) fun e => hne (by rw [← e]; exact s_eq_some_sg_of_isSome (g w hw hs))
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨b2, br, bi, bs⟩ := h𝒟 B hB
      have hnot : ¬ ∀ᶠ w in cofinite, w ∈ W.W → AutomorphicTensorProduct.satI B w = lam w ∧ AutomorphicTensorProduct.satI B (cP w) = (lam w).map (·⁻¹) :=
        fun hev => hNC ⟨B, b2, br, bi, hev⟩
      have hSf : ∀ᶠ w in cofinite, w ∉ S := S.finite_toSet.eventually_cofinite_notMem
      obtain ⟨w, h1', hs⟩ := ((Filter.not_eventually.1 hnot).and_eventually hSf).exists
      push Not at h1'
      obtain ⟨hw, h2⟩ := h1'
      have hAw : w ∈ A := Or.inl ⟨hw, hs⟩
      have hAc : cP w ∈ A := Or.inr ⟨by rw [cc]; exact hw, by rw [cc]; exact hs⟩
      have c1 : Multiset.card (AutomorphicTensorProduct.satI B w) = n + 1 := by
        rw [hcard B w (bs w (lvl_0 m hAw)), br]
      have c2 : Multiset.card (AutomorphicTensorProduct.satI B (cP w)) = n + 1 := by
        rw [hcard B _ (bs _ (lvl_0 m hAc)), br]
      by_cases e : AutomorphicTensorProduct.satI B w = lam w
      · refine ⟨cP w, hAc, ?_⟩
        rw [sC w hw]
        exact sep_ev c2 (by rw [Multiset.card_map]; exact clam w hw hs) (h2 e)
      · refine ⟨w, hAw, ?_⟩
        rw [sW w hw]
        exact sep_ev c1 (clam w hw hs) e
  obtain ⟨V, P, hVA, hP1, hP0⟩ := exists_mvPolynomial_evP_eq_one_and_eq_zero T s A hT
  have hin : ∀ i ∈ F, X.In W S lam i → evP V P (lt X W i) = 1 := fun i hi hI' => by
    refine ?_
    have hpt : ∀ p : V × Fin (n + 1), lt X W i p.1.1 = s p.1.1 := ?_
    · rw [← hP1]
      unfold evP
      simp only [hpt]
    intro p
    have hA := hVA _ p.1.2
    by_cases hw : p.1.1 ∈ W.W
    · have hs : p.1.1 ∉ S := by
        rcases hA with ⟨_, b⟩ | ⟨a, _⟩
        · exact b
        · exact absurd a (cP_notMem_of_mem_half W hw)
      rw [sW _ hw]
      have : lt X W i p.1.1 = sg X i p.1.1 := if_pos hw
      rw [this]
      simp [sg, hI' _ hw hs]
    · obtain ⟨a, b⟩ : cP p.1.1 ∈ W.W ∧ cP p.1.1 ∉ S := by
        rcases hA with ⟨a, _⟩ | h
        · exact absurd a hw
        · exact h
      have e1 : lt X W i p.1.1 = (sg X i (cP p.1.1)).map (·⁻¹) := if_neg hw
      have e2 : s p.1.1 = (lam (cP p.1.1)).map (·⁻¹) := if_neg hw
      rw [e1, e2]
      simp [sg, hI' _ a b]
  have hout : ∀ i ∈ F, ¬ X.In W S lam i → evP V P (lt X W i) = 0 := fun i hi hI' =>
    hP0 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hi, hI'⟩)))
  have part : X.part W S lam τ = ∑ i ∈ F.filter (fun i => X.In W S lam i), X.c i * X.tm W i τ := by
    unfold SpectralExpansionFamily.part
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext i
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.coe_filter]
    exact ⟨fun h => ⟨⟨(hFi i).1 h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have vk : ∀ k ≥ 1, DD l μ M I (UnitaryTraceFormula.hP V (P ^ k) (fH W τ)) = c * X.part W S lam τ := fun k hk => by
    rw [distribution_heckePolynomial_eq_mul_sum S0 hP hF l μ hμ1 hμ2 M hM I hI h0 h1 ok hRS hl hτ V (P ^ k) hVA c hval F fun i => (hFi i).1, part,
      Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have e : evP V (P ^ k) (lt X W i) = evP V P (lt X W i) ^ k := map_pow _ _ _
    rw [e]
    by_cases h : X.In W S lam i
    · rw [hin i hi h, one_pow, mul_one, if_pos h]
    · rw [hout i hi h, zero_pow (by omega), mul_zero, if_neg h]
  have hcu : cP u ≠ u := fun e => cP_notMem_of_mem_half W huW (by rw [e]; exact huW)
  have hVc : ∀ w ∈ V, lvl W S m w = 0 ∧ cP w ≠ w ∧ w ≠ u ∧ w ≠ cP u := fun w hw => by
    have hA := hVA w hw
    refine ⟨lvl_0 m hA, ?_, ?_, ?_⟩
    · rcases hA with ⟨a, _⟩ | ⟨a, _⟩
      · exact fun e => cP_notMem_of_mem_half W a (by rw [e]; exact a)
      · exact fun e => cP_notMem_of_mem_half W a (by rw [cc, ← e]; exact a)
    · rcases hA with ⟨_, b⟩ | ⟨a, _⟩
      · exact fun e => b (e ▸ huS)
      · intro e
        subst e
        exact cP_notMem_of_mem_half W huW a
    · rcases hA with ⟨a, _⟩ | ⟨_, b⟩
      · exact fun e => cP_notMem_of_mem_half W huW (e ▸ a)
      · intro e
        subst e
        exact b (by rw [cc]; exact huS)
  have hbi := lev_bi h0 W τ (lvl W S m) (lvl_c m) (lvl_bi h0 m τ hmb hτ1)
  have hrg : ∀ x, fH W τ x ≠ 0 → (cp u (twistedNorm₂ x)).val.charpoly.Separable := fun x hx => by
    by_cases hc' : ∀ u ∉ W.W, cp u x ∈ Kw u (n + 1)
    · rw [fH_eq_mul_rst W hc' huW] at hx
      exact hreg _ (left_ne_zero_of_mul hx)
    · exact absurd (fH_eq_zero_of_not_forall_mem_Kw W hc') hx
  obtain ⟨C, hC⟩ := hbd u V (fH W τ) P hcu hVc (hl τ) hbi hrg
    (fun B hB => hP0 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hB))) (1 / 2) (by norm_num)
  have lim : Tendsto (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul C
  have le0 : ‖c * X.part W S lam τ‖ ≤ 0 := ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun k hk => by
    rw [← vk k hk]; exact hC k)
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 le0)).resolve_left hc
end dd
end UnitaryTraceFormula.TwistedDistributionEigensystem
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.ExpansionSeparation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TwistedDistributionEigensystem
theorem expansion_of_empty {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {X : SpectralExpansionFamily E N} {W : UnitaryTraceComparison.Half E} (R : Finset (Pl E))
    (ok : X.Ok W ∅) : X.Ok W R :=
  ⟨ok.lin, fun i w hw _ => ok.nsp i w hw (by simp), fun i w hw _ => ok.sph i w hw (by simp), ok.ae, ok.fin⟩

theorem card_sat {E : CharactersWithLocalConditions.Fld} [NumberField E] (B : AutomorphicTensorProduct.Isob E) (w : Pl E) (s : AutomorphicTensorProduct.SphI B w) :
    Multiset.card (AutomorphicTensorProduct.satI B w) = AutomorphicTensorProduct.rank B := by
  simp only [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.rank, Multiset.card_bind]
  refine congrArg _ (Multiset.map_congr rfl fun π m => ?_)
  obtain ⟨⟨α, -, e⟩, -⟩ := (BaseChangeAndInduction.Main.glob E _ π.f w π.2).2.2.2.2.2.2.2.2.2.1 (s π m)
  simp [e, AutomorphicRepresentationsGL.ms]
end TwistedDistributionEigensystem
open TwistedDistributionEigensystem
theorem sYS : SatakeSystemsOfInputs := fun hIn h1 hSEP hCnt E _ _ n hBs l μ M I W c hSpec hX X R hok hrep S u lam τ hRS huS huW hGt => by
  obtain ⟨-, -, h0, ts, sf, prp⟩ := hIn
  have S0 : UnitaryBaseChange.SoftAt (A0 E n) := sf E (StandardMatrixAlgebra E (n + 1)) (n + 1) (A0 E n) (Nat.succ_pos n)
  obtain ⟨q, -⟩ := (fR0.1 E n).2
  obtain ⟨hP, hF⟩ := prp ts sf E (n + 1) (StandardMatrixAlgebra E (n + 1)) (A0 E n) q (Nat.succ_pos n)
  haveI : IsTopologicalGroup (SimpleTraceFormula.GF E (n + 1)) := (ts E (n + 1)).lgF.toIsTopologicalGroup
  obtain ⟨hμ1, hμ2⟩ := hX.haar
  have hl : ∀ τ' : ProductTestFunction₅ E (n + 1), IsLocallyConstantCompactSupport₂ (fH W τ') := fun τ' => (hX.tr τ').1
  have okH : (hex c).Ok W R := expansion_of_empty R hX.ok
  set a := (n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) with ha
  let Y : Bool → SpectralExpansionFamily E (n + 1) := fun b => cond b X (hex c)
  let z : Bool → ℂ := fun b => cond b (2 ^ (a + 1)) (-1)
  have hY : ∀ b, (Y b).Ok W R := fun b => by cases b; exacts [okH, hok]
  have hsumValid : (SpectralExpansionFamily.sum z Y).Ok W R := spectralExpansionFamily_sum_ok z Y hY
  obtain ⟨hreg, hτ1⟩ := hGt
  set V : ℂ := (μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} : ℂ) with hV
  have hV0 : V ≠ 0 := by
    simpa [hV] using TwistedDistributionEigensystem.vol_ne (E := E) (n := n) μ hμ1
  have val : ∀ τ' : ProductTestFunction₅ E (n + 1), (SpectralExpansionFamily.sum z Y).val W τ' = 2 ^ (a + 1) * X.val W τ' - (hex c).val W τ' := fun τ' => by
    rw [sum_val z Y h0 hY τ', Fintype.sum_bool]
    simp only [z, Y, cond_true, cond_false]
    ring
  have part : (SpectralExpansionFamily.sum z Y).part W S lam τ = 2 ^ (a + 1) * X.part W S lam τ - (hex c).part W S lam τ := by
    rw [sum_part z Y h0 hY τ S lam, Fintype.sum_bool]
    simp only [z, Y, cond_true, cond_false]
    ring
  have hval : ∀ τ', Spn W S τ τ' → DD l μ M I (fH W τ') = V * (SpectralExpansionFamily.sum z Y).val W τ' := fun τ' hs => by
    have e1 := hCnt E n hBs.1 l μ hμ1 hμ2 W τ'
    have e2 := (hX.tr τ').2
    have e3 := hrep τ' ⟨u, huW, by rw [hs.1 u huS]; exact hreg⟩
    unfold DD
    rw [e1, e2, e3, val, ← ha, ← hV, pow_succ]
    ring
  refine ⟨fun hNC => ?_, fun ⟨w, hwS, hwW, hcu⟩ => ?_⟩
  · have := core S0 hP hF l μ hμ1 hμ2 M hX.hm I hX.int h0 h1 hsumValid hRS hl (card_sat (E := E)) hSpec huS huW hreg hτ1 hV0 hval hNC
    rw [part] at this
    exact sub_eq_zero.1 this
  · have hz := ((hSEP h0 h1 E (n + 1) W R).1 (SpectralExpansionFamily.sum z Y) S τ hsumValid hRS hτ1).2.2 (fun τ' e1 e2 => by
      have e3 := hX.cusp τ' ⟨u, huW, by rw [e1 u huS]; exact hreg⟩ ⟨w, hwW, by rw [e1 w hwS]; exact hcu⟩
      rw [hval τ' ⟨e1, e2⟩] at e3
      exact (mul_eq_zero.1 e3).resolve_left hV0) lam
    rw [part] at hz
    exact sub_eq_zero.1 hz
end UnitaryTraceFormula
end
end
