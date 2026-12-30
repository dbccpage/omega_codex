import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.FibreFamily
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Kf
open ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kd ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def KfAdj : Prop := BilinearSpectralMeasure → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) Φ Rop, IsCalc Z Sg Φ Rop → ∀ β, IsAdelicTestFunction₂ Sg β →
  (∀ f ∈ SphericalClosedSpan Z Sg, Rop β f ∈ SphericalClosedSpan Z Sg) ∧
  ∀ a ∈ SphericalClosedSpan Z Sg, ∀ b ∈ SphericalClosedSpan Z Sg, inner ℂ (Rop (fun g => star (β g⁻¹)) a) b = inner ℂ a (Rop β b)

def KfEv : Prop := BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ),
  (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) → ∀ Φ Rop, IsCalc Z Sg Φ Rop →
  (∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) → ∃ ev, IsEvaluationFamily Z Sg (KdT Z Φ Rop m β) ev

def IsFibreFamily₂ [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ))
    (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z) (E : Dat k × ℂ → RamanujanSelberg.G k r → ℂ) : Prop :=
  Measurable (Function.uncurry E) ∧ (∀ᵐ g ∂Z.μ, MemLp (fun p => E p g) 2 ν) ∧
  (∀ᵐ g ∂Z.μ, ∀ φ : Lp ℂ 2 ν, ∫ p, E p g * φ p ∂ν = ev g (U φ)) ∧
  (∀ p g, ∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, E p (g * RamanujanSelberg.finitePlaceEmbedding v y) = E p g) ∧
  ∀ᵐ p ∂ν, ∀ a : RationalGeneralLinear k r, ∀ᵐ g ∂Z.μ, E p (a.1 * g) = E p g

def KfGr : Prop := Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → HaarPolynomialVolumeGrowth → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) ev, IsEvaluationFamily Z Sg T ev →
  ∀ (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z), IsFiniteMeasure ν → ∀ E, IsFibreFamily₂ Z Sg ev ν U E →
  ∀ᵐ p ∂ν, ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A C : ℝ, ∀ a ∈ Ω, ∀ g, IsArchimedeanElement g →
    IntegrableOn (fun h => E p (a * g * h)) Ω Z.μ ∧ ∫ h in Ω, ‖E p (a * g * h)‖ ∂Z.μ ≤ C * htI g ^ A

def KfEq : Prop := BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ),
  (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) → ∀ Φ Rop, IsCalc Z Sg Φ Rop →
  (∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) → ∀ ev, IsEvaluationFamily Z Sg (KdT Z Φ Rop m β) ev →
  ∀ (u : FundamentalDomainL2 Z) (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z), IsJointSpectralRepresentation Z Sg Φ (KdT Z Φ Rop m β) u ν U →
  ∀ E, IsFibreFamily₂ Z Sg ev ν U E → ∀ᵐ p ∂ν, AdjointMulConvolutionSum Z m β p.1 (E p) =ᵐ[Z.μ] p.2 • E p

end ArtinGalois.AutomorphicHeckeAnalysis.Kf

namespace ArtinGaloisProofs.SmoothingAdjointKey
open ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kd ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.Kf ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fibrewiseOfVolumeGrowth_of_fibreFamily (hA : KfAdj) (hE : KfEv) (hV : MeasurableFibreFamilyExists) (hH : FibreHeckeEigenvalues) : ArtinGalois.AutomorphicHeckeAnalysis.Kx.FibrewiseOfVolumeGrowth := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Kx.FibrewiseOfVolumeGrowth FibrewiseWeakEigenfunction
  intro hVol _ hS hSat hGE hSp2 hKer hAp hUn _ k _ _ _ r Z hr Sg n m β F hF hmβ Φ Rop hC hW w hw ν U hR hN
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI : IsFiniteMeasure ν := hR.1
  set w0 := hw.2.2.2.toLp w with hw0
  set u := Φ (indicatorNeZero F) w0 with hu
  set T := KdT Z Φ Rop m β with hT
  obtain ⟨ev, hev⟩ := hE hSp2 hKer hAp hUn k r Z hr Sg n m β hmβ Φ Rop hC hW
  obtain ⟨E, hEm, hEwk, hEL2, hMatrixUnit_operator_eq_sum_smul⟩ := hV hGE hSp2 hKer hAp hUn hVol k r Z hr Sg n m β hmβ Φ Rop hC hW ev hev u ν U hR
  have hHk := hH hS hSat hSp2 hKer hAp hUn k r Z hr Sg n m β hmβ Φ Rop hC hW ev hev u ν U hR E hEm hEwk hEL2 hMatrixUnit_operator_eq_sum_smul
  have hBM1 : IsBoundedMeasurable₃ (1 : Dat k × ℂ → ℂ) := ⟨measurable_const, 1, fun _ => by simp⟩
  have hBMi : IsBoundedMeasurable₃ (indicatorNeZero F) := by
    refine ⟨?_, 1, fun x => ?_⟩
    · unfold indicatorNeZero
      exact Measurable.ite (hF.1 (measurableSet_singleton 0)) measurable_const measurable_const
    · unfold indicatorNeZero; split_ifs <;> simp
  have hmem : ∀ φ : Dat k × ℂ → ℂ, IsBoundedMeasurable₃ φ → MemLp φ 2 ν := fun φ hφ =>
    MemLp.of_bound hφ.1.aestronglyMeasurable hφ.2.choose (Filter.Eventually.of_forall hφ.2.choose_spec)
  have hLv : ∀ φ (hφ : IsBoundedMeasurable₃ φ), SquareIntegrableClass ν φ = (hmem φ hφ).toLp φ := fun φ hφ => by
    unfold SquareIntegrableClass; rw [dif_pos (hmem φ hφ)]
  have hinj : ∀ a b, U a = U b → a = b := fun a b h => by
    have h2 : ‖U (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    rw [hR.2.1] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  have hFae : ∀ᵐ p ∂ν, F p.1 ≠ 0 := by
    have hBMc : IsBoundedMeasurable₃ (fun y : Dat k × ℂ => indicatorNeZero F y.1 * (1 : Dat k × ℂ → ℂ) y) := by
      refine ⟨(hBMi.1.comp measurable_fst).mul measurable_const, 1, fun y => ?_⟩
      simp only [Pi.one_apply, mul_one]; unfold indicatorNeZero; split_ifs <;> simp
    have h1 := hR.2.2.2.2.1 (indicatorNeZero F) 1 hBMi hBM1
    rw [hR.2.2.2.2.2.2, hu, ← ContinuousLinearMap.mul_apply, ← hC.1 _ _ hBMi hBMi] at h1
    have hii : indicatorNeZero F * indicatorNeZero F = indicatorNeZero F := by
      funext x; simp only [Pi.mul_apply]; unfold indicatorNeZero; split_ifs <;> simp
    rw [hii, ← hu, ← hR.2.2.2.2.2.2] at h1
    have h2 := hinj _ _ h1
    rw [hLv _ hBMc, hLv _ hBM1, MemLp.toLp_eq_toLp_iff] at h2
    filter_upwards [h2] with y hy
    intro h0
    simp [indicatorNeZero, h0] at hy
  have hWw : w0 ∈ SphericalClosedSpan Z Sg := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  have huW : u ∈ SphericalClosedSpan Z Sg := hW _ hBMi _ hWw
  have hRW : ∀ i f, f ∈ SphericalClosedSpan Z Sg → Rop (β i) f ∈ SphericalClosedSpan Z Sg := fun i f hf =>
    (hA hSp2 hAp hUn k r Z hr Sg Φ Rop hC (β i) (hmβ i).2).1 f hf
  set Nu := ∑ i, Φ (m i) (Rop (β i) u) with hNu
  have hNuW : Nu ∈ SphericalClosedSpan Z Sg := Submodule.sum_mem _ fun i _ => hW _ (hmβ i).1 _ (hRW i u huW)
  have hTu : T u = ∑ j, Rop (fun g => star (β j g⁻¹)) (Φ (star (m j)) Nu) := by
    rw [hT, KdT, ContinuousLinearMap.comp_apply, KdN, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.comp_apply, hNu]
  have hTu0 : T u ≠ 0 := by
    intro h0
    have hin : inner ℂ u (T u) = inner ℂ Nu Nu := by
      rw [hTu, inner_sum]
      conv_rhs => rw [hNu, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjW : Φ (star (m j)) Nu ∈ SphericalClosedSpan Z Sg := by
        obtain ⟨hmj, Bj, hBj⟩ := (hmβ j).1
        exact hW _ ⟨continuous_star.measurable.comp hmj, Bj, fun x => by
          show ‖star (m j x)‖ ≤ Bj; rw [norm_star]; exact hBj x⟩ _ hNuW
      have had := (hA hSp2 hAp hUn k r Z hr Sg Φ Rop hC (β j) (hmβ j).2).2 _ hjW u huW
      rw [← inner_conj_symm, had, inner_conj_symm, hC.2.1 _ (hmβ j).1, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h0, inner_zero_right] at hin
    exact hN (inner_self_eq_zero.1 hin.symm)
  have hgood : ∀ᵐ p ∂ν, (IsWeakFibreFamily Z Sg m β p.1 p.2 (E p) ∧
      ∀ v ∉ Sg, ∀ y, ∀ᵐ g ∂Z.μ, RamanujanSelberg.hecke v y (E p) g = evX p.1 v y⁻¹ * E p g) ∧ F p.1 ≠ 0 := by
    filter_upwards [hEwk, hHk, hFae] with p h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
  by_contra hne
  have hnull : ∀ᵐ p ∂ν, p.2 ≠ 0 → E p =ᵐ[Z.μ] 0 := by
    filter_upwards [hgood] with p hp hτ
    by_contra hnn
    obtain ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hk⟩, hFp⟩ := hp
    exact hne ⟨p.1, hFp, p.2, E p, hτ, a1, a2, a3, a4, a5, a6, hk, a7, hnn⟩
  set φ : Dat k × ℂ → ℂ := fun p => if p.2 = 0 then 0 else 1 with hφ
  have hBMφ : IsBoundedMeasurable₃ φ := by
    refine ⟨Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const measurable_const, 1,
      fun p => ?_⟩
    simp only [hφ]; split_ifs <;> simp
  have hEm' : Measurable fun x : (Dat k × ℂ) × RamanujanSelberg.G k r => E x.1 x.2 := hEm
  have hms : MeasurableSet {x : (Dat k × ℂ) × RamanujanSelberg.G k r | E x.1 x.2 * φ x.1 = 0} :=
    measurableSet_eq_fun (hEm'.mul (hBMφ.1.comp measurable_fst)) measurable_const
  have hpg : ∀ᵐ p ∂ν, ∀ᵐ g ∂Z.μ, E p g * φ p = 0 := by
    filter_upwards [hnull] with p hp
    by_cases h0 : p.2 = 0
    · exact Filter.Eventually.of_forall fun g => by simp [hφ, h0]
    · filter_upwards [hp h0] with g hg
      simp [hg]
  have hz : ∀ᵐ g ∂Z.μ, ∫ p, E p g * φ p ∂ν = 0 := by
    filter_upwards [(Measure.ae_ae_comm hms).1 hpg] with g hg
    exact integral_eq_zero_of_ae hg
  have hev0 : ∀ᵐ g ∂Z.μ, ev g (U (SquareIntegrableClass ν φ)) = 0 := by
    filter_upwards [hMatrixUnit_operator_eq_sum_smul φ hBMφ, hz] with g h1 h2
    rw [← h1, h2]
  obtain ⟨hL, hLT⟩ := hev.2.2 _ (hR.2.2.1 (SquareIntegrableClass ν φ))
  have hT0 : T (U (SquareIntegrableClass ν φ)) = 0 := by
    rw [← hLT]
    have h3 : hL.2.2.2.toLp (fun g => ev g (U (SquareIntegrableClass ν φ))) =
        (MemLp.zero : MemLp (0 : RamanujanSelberg.G k r → ℂ) 2 (Z.μ.restrict Z.D)).toLp 0 :=
      (MemLp.toLp_eq_toLp_iff _ _).2 (ae_restrict_of_ae (by filter_upwards [hev0] with g hg; simp [hg]))
    rw [h3, MemLp.toLp_zero]
  have e1 := hR.2.2.2.2.2.1 φ hBMφ
  have e2 := hR.2.2.2.2.2.1 1 hBM1
  have hfeq : (fun y : Dat k × ℂ => y.2 * φ y) = fun y => y.2 * (1 : Dat k × ℂ → ℂ) y := by
    funext y; by_cases h : y.2 = 0 <;> simp [hφ, h]
  apply hTu0
  rw [← hR.2.2.2.2.2.2, ← e2, ← hfeq, e1, hT0]

end ArtinGaloisProofs.SmoothingAdjointKey
