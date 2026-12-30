import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.Orthogonality
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz

section lin
variable {k : Fld} [NumberField k] [IsCMField k]

def IsBoundedContinuous₆ {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) : Prop := Continuous φ ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C

theorem boundedContinuous_of_mem_Sp {N : ℕ} {f φ : RamanujanSelberg.G k N → ℂ} (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) : IsBoundedContinuous₆ φ := by
  unfold ArtinGalois.Aut.SatakeSpan at h
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨hx.2.1.cont, hx.2.1.bdd⟩
  | zero => exact ⟨continuous_const, 0, fun x => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, C1, h1⟩ := hx
    obtain ⟨c2, C2, h2⟩ := hy
    exact ⟨c1.add c2, C1 + C2, fun z => (norm_add_le _ _).trans (add_le_add (h1 z) (h2 z))⟩
  | smul a x _ hx =>
    obtain ⟨c1, C1, h1⟩ := hx
    refine ⟨continuous_const.mul c1, ‖a‖ * C1, fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h1 z) (norm_nonneg _)

theorem boundedContinuous_of_mem_memberSpace {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    (h : IsVectorOfMember τ φ) : IsBoundedContinuous₆ φ := by
  obtain ⟨f, _, hf⟩ := h
  exact boundedContinuous_of_mem_Sp hf

theorem integrableOn_mul_conj_of_boundedContinuous (g : GlobalChoices k) {N : ℕ} (φ ψ : RamanujanSelberg.G k N → ℂ) (hv : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) (h1 : IsBoundedContinuous₆ φ) (h2 : IsBoundedContinuous₆ ψ) :
    IntegrableOn (fun x => φ x * conj (ψ x)) ((g.Z N).D ∩ determinantSlab₂) (g.Z N).μ := by
  have : IsFiniteMeasure ((g.Z N).μ.restrict ((g.Z N).D ∩ determinantSlab₂)) := isFiniteMeasure_restrict.2 (ne_of_lt hv)
  obtain ⟨c1, C₁, hC₁⟩ := h1
  obtain ⟨c2, C₂, hC₂⟩ := h2
  have hc : Continuous fun x => φ x * conj (ψ x) := c1.mul (Complex.continuous_conj.comp c2)
  refine Integrable.of_bound hc.aestronglyMeasurable (C₁ * C₂) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) (le_trans (norm_nonneg _) (hC₁ x))

theorem petersson_sub_smul_left (g : GlobalChoices k) {N : ℕ} (φ φ' ψ : RamanujanSelberg.G k N → ℂ) (a : ℂ) (hv : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤)
    (h1 : IsBoundedContinuous₆ φ) (h2 : IsBoundedContinuous₆ φ') (h3 : IsBoundedContinuous₆ ψ) : peterssonProduct g (φ - a • φ') ψ = peterssonProduct g φ ψ - a * peterssonProduct g φ' ψ := by
  unfold peterssonProduct
  have e : (fun x => (φ - a • φ') x * conj (ψ x)) = fun x => φ x * conj (ψ x) - a * (φ' x * conj (ψ x)) := by
    funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, integral_sub (integrableOn_mul_conj_of_boundedContinuous g φ ψ hv h1 h3) ((integrableOn_mul_conj_of_boundedContinuous g φ' ψ hv h2 h3).const_mul a), integral_const_mul]

theorem petersson_sum_right₂ (g : GlobalChoices k) {N m : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (ψ : Fin m → RamanujanSelberg.G k N → ℂ) (hv : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤)
    (h1 : IsBoundedContinuous₆ φ) (h2 : ∀ j, IsBoundedContinuous₆ (ψ j)) : peterssonProduct g φ (∑ j, ψ j) = ∑ j, peterssonProduct g φ (ψ j) := by
  unfold peterssonProduct
  have e : (fun x => φ x * conj ((∑ j, ψ j) x)) = fun x => ∑ j, φ x * conj (ψ j x) := by
    funext x; simp only [Finset.sum_apply, map_sum, Finset.mul_sum]
  rw [e, integral_finsetSum _ (fun j _ => integrableOn_mul_conj_of_boundedContinuous g φ (ψ j) hv h1 (h2 j))]
end lin

theorem orthogonality_of_finiteVolume_of_heckeOrthogonality (hF : FinVol) (hH : HeckeOrth2) : MassChainOrthogonality := by
  intro H k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hTw S i ψ hψ hθ τ φ hφ
  have : Fintype (ArtinGalois.PW.Mem Tw i) := Fintype.ofFinite _
  have hv := hF H k g (2 * n + 1)
  have hbφ := boundedContinuous_of_mem_memberSpace hφ
  have hint : ∀ τ', IntegrableOn (fun x => ψ τ' x * conj (φ x)) ((g.Z (2 * n + 1)).D ∩ determinantSlab₂) (g.Z (2 * n + 1)).μ :=
    fun τ' => integrableOn_mul_conj_of_boundedContinuous g _ _ hv (boundedContinuous_of_mem_memberSpace (hψ τ')) hbφ
  have hzero : ∀ τ', τ' ≠ τ → peterssonProduct g (ψ τ') φ = 0 := fun τ' hne =>
    hH H k k' L K hS T gc hB g n O hn Tw hTw i τ τ' (ψ τ') φ hne (hψ τ') hφ
  have hsum : peterssonProduct g (g.θ (S.Φ i 0)) φ = ∑ τ' : ArtinGalois.PW.Mem Tw i, peterssonProduct g (ψ τ') φ := by
    unfold peterssonProduct
    have e : (fun x => g.θ (S.Φ i 0) x * conj (φ x)) = fun x => ∑ τ' : ArtinGalois.PW.Mem Tw i, ψ τ' x * conj (φ x) := by
      funext x
      rw [hθ x, finsum_eq_sum_of_fintype, Finset.sum_mul]
    rw [e, integral_finsetSum _ (fun τ' _ => hint τ')]
  rw [hsum, Finset.sum_eq_single τ (fun τ' _ hne => hzero τ' hne) (fun h => absurd (Finset.mem_univ τ) h)]
end ArtinGaloisProofs.MeanTestSpectralIdentity
