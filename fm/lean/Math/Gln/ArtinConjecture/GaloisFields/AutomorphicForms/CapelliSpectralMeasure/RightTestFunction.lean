import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.TransposedOperator
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def IsRightTestFunction₂ (Sg : Finset (RamanujanSelberg.Pl k)) (φ : RamanujanSelberg.G k r → ℂ) : Prop := IsSmoothAtInfinity₃ φ ∧ HasCompactSupport φ ∧ (∃ L, 0 < L ∧ Lev L φ) ∧
  ∀ v ∉ Sg, (∀ g, φ g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) ∧ ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g

lemma of_testF {Sg : Finset (RamanujanSelberg.Pl k)} {α : RamanujanSelberg.G k r → ℂ} (hα : IsAdelicTestFunction₂ Sg α) : IsRightTestFunction₂ Sg α := by
  obtain ⟨L, hL, lα, -⟩ := hα.2.2.2.1
  exact ⟨hα.1, hα.2.2.1, ⟨L, hL, lα⟩, hα.2.2.2.2⟩

lemma rightTestFunction_evalWords {Sg : Finset (RamanujanSelberg.Pl k)} {α : RamanujanSelberg.G k r → ℂ} (hα : IsAdelicTestFunction₂ Sg α) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) :
    IsRightTestFunction₂ Sg (ev s α) := by
  obtain ⟨h1, h2⟩ := sc_ev α ⟨hα.1, hα.2.2.1⟩ s
  obtain ⟨L, hL, lα, -⟩ := hα.2.2.2.1
  refine ⟨h1, h2, ⟨L, hL, lev_ev L α lα s⟩, fun v hv => ⟨fun g hg => ?_, fun x hx g => ?_⟩⟩
  · obtain ⟨q, hq, hq0⟩ : ∃ q ∈ s, der q.2 α g ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hg
      show (s.map fun q => q.1 * der q.2 α g).sum = 0
      rw [List.map_congr_left (fun q hq => by rw [hall q hq, mul_zero])]; simp
    exact der_unit α v (hα.2.2.2.2 v hv).1 q.2 g hq0
  · show (s.map fun q => q.1 * der q.2 α (g * RamanujanSelberg.finitePlaceEmbedding v x)).sum = (s.map fun q => q.1 * der q.2 α g).sum
    congr 1
    apply List.map_congr_left
    intro q _
    rw [derivativeWord_right_invariant α (RamanujanSelberg.finitePlaceEmbedding v x) (ArtinGaloisProofs.EigenfunctionModule₂.jFin_fst v x) ((hα.2.2.2.2 v hv).2 x hx) q.2 g]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma testFunction_convolution (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {γ φ : RamanujanSelberg.G k r → ℂ} (hγ : IsAdelicTestFunction₂ Sg γ) (hφ : IsRightTestFunction₂ Sg φ) :
    IsAdelicTestFunction₂ Sg (conv Z γ φ) := by
  have cγ := continuous_of_Smo hγ.1
  have sγ : HasCompactSupport γ := hγ.2.2.1
  have cφ := continuous_of_Smo hφ.1
  have sφ : HasCompactSupport φ := hφ.2.1
  have cφ' : Continuous fun g => φ g⁻¹ := cφ.comp continuous_inv
  have sφ' : HasCompactSupport fun g => φ g⁻¹ := sφ.comp_homeomorph (Homeomorph.inv (RamanujanSelberg.G k r))
  have hinv : (fun g => conv Z γ φ g⁻¹) = conv Z (fun g => φ g⁻¹) (fun g => γ g⁻¹) := by
    funext h; rw [conv_inv]
  obtain ⟨Lγ, hLγ, -, lγ'⟩ := hγ.2.2.2.1
  obtain ⟨Lφ, hLφ, lφ⟩ := hφ.2.2.1
  have lφ2 : Lev (Lγ * Lφ) φ := by
    rw [mul_comm]; exact lev_mono hLγ φ lφ
  have lγ2 : Lev (Lγ * Lφ) (fun g => γ g⁻¹) := lev_mono hLφ _ lγ'
  refine ⟨smo_conv_of_hasCompactSupport Z γ φ cγ sγ hφ.1, ?_, ?_, ⟨Lγ * Lφ, by positivity, ?_, ?_⟩, ?_⟩
  · rw [hinv]; exact smo_conv_of_hasCompactSupport Z _ _ cφ' sφ' hγ.2.1
  · refine HasCompactSupport.intro (sγ.mul sφ) fun h hh => ?_
    unfold conv
    have : (fun y => γ y * φ (y⁻¹ * h)) = fun _ => 0 := by
      funext y
      by_contra hne
      apply hh
      exact ⟨y, subset_tsupport _ (left_ne_zero_of_mul hne), y⁻¹ * h, subset_tsupport _ (right_ne_zero_of_mul hne),
        by simp only [mul_inv_cancel_left]⟩
    rw [this, integral_zero]
  · intro u hu hv g
    unfold conv
    congr 1; funext y
    rw [← mul_assoc, lφ2 u hu hv]
  · rw [hinv]
    intro u hu hv g
    unfold conv
    congr 1; funext y
    simp only [← mul_assoc]
    rw [show (y⁻¹ * g * u)⁻¹ = ((y⁻¹ * g) * u)⁻¹ from rfl]
    exact congrArg _ (lγ2 u hu hv (y⁻¹ * g))
  · intro v hv
    refine ⟨fun g hg => ?_, fun x hx g => ?_⟩
    · obtain ⟨y, hy⟩ : ∃ y, γ y * φ (y⁻¹ * g) ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hg
        unfold conv
        exact integral_eq_zero_of_ae (ae_of_all _ hall)
      have hy1 := (hγ.2.2.2.2 v hv).1 _ (left_ne_zero_of_mul hy)
      have hy2 := (hφ.2.2.2 v hv).1 _ (right_ne_zero_of_mul hy)
      have e : cpt v g = cpt v y * cpt v (y⁻¹ * g) := by
        rw [← map_mul, mul_inv_cancel_left]
      rw [e]
      exact mul_mem hy1 hy2
    · unfold conv
      congr 1; funext y
      rw [← mul_assoc, (hφ.2.2.2 v hv).2 x hx]

end ArtinGaloisProofs.CapelliSmoothing
