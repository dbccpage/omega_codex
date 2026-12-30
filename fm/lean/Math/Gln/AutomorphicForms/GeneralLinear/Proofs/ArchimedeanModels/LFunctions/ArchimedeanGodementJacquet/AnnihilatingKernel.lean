import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Transfer

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCuspidalClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart (co_tr fourierCoeff_zero)
open GeneralLinearForms.Proofs₂.AdmissibilityTransfer

theorem adX (hnz : ArchimedeanParameters.St_nz) (hcj : KernelOperatorPreservesInvariantSpace) (htr : KernelAnnihilationTransfer) (hU : WhittakerCoefficientCommutesWithKernel) (hV : ClassWhittakerCoefficientNonzero)
    (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (c : ℤ) (L : ι → List CharacterEntry) (i : ι) (F : GL (Fin f.n) 𝕜 → ℂ)
    (hSD : IsSelfDualMeasure μ) (hc : c = 1 ∨ c = -1) (hCS : IsClosedInvariantFormSpace f M 𝒰) (hM : HasPrincipalSeriesWhittakerModel μ A c L 𝒰) (hL : ∀ i, (L i).length = f.n) (hF : IsRapidlyIntegrableKernel μ F)
    (hkill : ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (L i), ∀ a b, GeneralLinearIntegral μ (fun x => F x * Wf μ (c : 𝕜) (L i) φ (a * x * b)) = 0) :
    ∀ v, InCuspidalClass f v → ∀ g, cJ μ A i F v g = 0 := by
  have hck : (c : k) ≠ 0 := by rcases hc with rfl | rfl <;> simp
  have hc𝕜 : (c : 𝕜) ≠ 0 := by rcases hc with rfl | rfl <;> simp
  choose φ hφ hφ1 using fun j => hnz 𝕜 μ hSD f.n (c : 𝕜) (L j) hc𝕜 (hL j)
  obtain ⟨κ, ⟨y0, hy0, hκ⟩, hmd⟩ := hM
  obtain ⟨v0, hv0, -, -, hco⟩ := hmd φ hφ
  have hne : v0 ≠ 0 := by
    intro h
    have h1 := hco y0 1 hy0
    rw [h] at h1
    have h2 : co (c : k) 0 ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) (y0 * jE 1) = 0 := by
      show coF (c : k) ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) _ _ = 0
      rw [BoundedContinuousFunction.coe_zero, fourierCoeff_zero]; rfl
    rw [h2] at h1
    simp only [map_one] at h1
    exact mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun j _ => hφ1 j) h1.symm
  have hcl : InCuspidalClass f v0 := ((hCS.2 v0 hv0).1).resolve_left hne
  refine htr k 𝕜 μ ι A f hSD.1 i F v0 hF hcl ?_
  intro g' g
  set x' := glInfiniteComponent g' with hx'
  set gf := (jE x')⁻¹ * g' with hgf
  have hgf1 : glInfiniteComponent gf = 1 := by rw [hgf, map_mul, map_inv, ginf_jE_eq_self, ← hx', inv_mul_cancel]
  have hg' : g' = gf * jE x' := by rw [mul_infGroupEmbedding_comm hgf1, hgf, mul_inv_cancel_left]
  have hv1 : RightTranslationOperator₂ (jE x') v0 ∈ 𝒰 := (hCS.2 v0 hv0).2.2.2 x'
  obtain ⟨⟨w, hw, hwe⟩, -⟩ := hcj k 𝕜 μ ι A f M 𝒰 hSD.1 hCS i F hF _ hv1
  have hw0 : w = 0 := by
    by_contra hwn
    obtain ⟨h, hh⟩ := hV k f c hck w (((hCS.2 w hw).1).resolve_left hwn)
    apply hh
    rw [hwe, hU k 𝕜 μ ι A f.n c i F hSD.1 hF]
    set x0 := glInfiniteComponent h with hx0
    set y := h * (jE x0)⁻¹ with hy
    have hy1 : glInfiniteComponent y = 1 := by rw [hy, map_mul, map_inv, ginf_jE_eq_self, ← hx0, mul_inv_cancel]
    have hhy : h = y * jE x0 := by rw [hy, inv_mul_cancel_right]
    have key : ∀ x, F x * co (c : k) 0 (RightTranslationOperator₂ (jE x') v0) (h * jA A i x) =
        (κ y * ∏ j ∈ Finset.univ.erase i, Wf μ (c : 𝕜) (L j) (φ j) (A.gI j x0 * A.gI j x')) *
          (F x * Wf μ (c : 𝕜) (L i) (φ i) (A.gI i x0 * x * A.gI i x')) := fun x => by
      have e1 : h * jA A i x * jE x' = y * jE (x0 * A.infinitePlaceEmbedding₃ i x * x') := by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← hhy]; rfl
      rw [co_tr, e1, hco y _ hy1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have e2 : ∏ j ∈ Finset.univ.erase i, Wf μ (c : 𝕜) (L j) (φ j) (A.gI j (x0 * A.infinitePlaceEmbedding₃ i x * x')) =
          ∏ j ∈ Finset.univ.erase i, Wf μ (c : 𝕜) (L j) (φ j) (A.gI j x0 * A.gI j x') :=
        Finset.prod_congr rfl fun j hj => by
          rw [map_mul, map_mul, placeProjection_placeInclusion_of_ne A (Finset.ne_of_mem_erase hj), mul_one]
      rw [e2, map_mul, map_mul, placeProjection_placeInclusion]
      ring
    simp only [key]
    rw [IG_const_mul, hkill (φ i) (hφ i), mul_zero]
  have e3 : cJ μ A i F (fun y => v0 (y * g')) g = cJ μ A i F (RightTranslationOperator₂ (jE x') v0) (g * gf) := by
    unfold cJ
    congr 1; funext x
    congr 1
    show v0 (g * jA A i x * g') = v0 (g * gf * jA A i x * jE x')
    congr 1
    have : gf * jA A i x = jA A i x * gf := mul_infGroupEmbedding_comm hgf1 (A.infinitePlaceEmbedding₃ i x)
    rw [mul_assoc g gf, this]
    conv_lhs => rw [hg']
    simp only [mul_assoc]
  rw [e3, ← hwe, hw0]; rfl

end GeneralLinearForms.Proofs₂.GodementJacquetCuspidalClass
