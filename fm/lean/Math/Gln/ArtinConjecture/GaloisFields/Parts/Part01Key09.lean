import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key08
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Kd

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

def ConvolutionCombination (Z : Fix k r) {n : ℕ} (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ) (x : Dat k) (e : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.G k r → ℂ := fun g => ∑ i, m i x * cv Z.μ e (fun y => β i y⁻¹) g

def PS {n : ℕ} (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ) (x : Dat k) (τ : ℂ) : RamanujanSelberg.G k r → ℂ :=
  fun y => τ⁻¹ * ∑ j, star (m j x) * star (β j y)

theorem one_isArchimedean : IsArchimedeanElement (1 : RamanujanSelberg.G k r) := fun v => map_one _

theorem testFunction_continuous {Sg : Finset (RamanujanSelberg.Pl k)} {β : RamanujanSelberg.G k r → ℂ} (h : IsAdelicTestFunction₂ Sg β) : Continuous β := (h.1 []).1

theorem testFunction_continuous_comp_inv {Sg : Finset (RamanujanSelberg.Pl k)} {β : RamanujanSelberg.G k r → ℂ} (h : IsAdelicTestFunction₂ Sg β) : Continuous (fun y => β y⁻¹) :=
  (h.2.1 []).1

theorem testFunction_hasCompactSupport_comp_inv {Sg : Finset (RamanujanSelberg.Pl k)} {β : RamanujanSelberg.G k r → ℂ} (h : IsAdelicTestFunction₂ Sg β) : HasCompactSupport (fun y => β y⁻¹) :=
  h.2.2.1.comp_homeomorph (Homeomorph.inv _)

theorem locInt (Z : Fix k r) {e : RamanujanSelberg.G k r → ℂ}
    (hmod : ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A C : ℝ, ∀ a ∈ Ω, ∀ g, IsArchimedeanElement g →
      IntegrableOn (fun h => e (a * g * h)) Ω Z.μ ∧ ∫ h in Ω, ‖e (a * g * h)‖ ∂Z.μ ≤ C * htI g ^ A) :
    LocallyIntegrable e Z.μ := by
  intro y
  obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y
  obtain ⟨A, C, hAC⟩ := hmod (insert 1 K) (hK.insert 1)
  have h1 := (hAC 1 (mem_insert 1 K) 1 one_isArchimedean).1
  simp only [mul_one, one_mul] at h1
  exact ⟨K, hKy, h1.mono_set (subset_insert _ _)⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem continuous_UU (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} (m : Fin n → Dat k → ℂ) {β : Fin n → RamanujanSelberg.G k r → ℂ}
    (hβ : ∀ i, IsAdelicTestFunction₂ Sg (β i)) (x : Dat k) {e : RamanujanSelberg.G k r → ℂ} (he : LocallyIntegrable e Z.μ) :
    Continuous (ConvolutionCombination Z m β x e) := by
  haveI : T2Space (RamanujanSelberg.Ad k) := by first | exact (GT.San.Xi (K := k)).symm.t2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.Ad k) := by
    first | exact (GT.San.Xi (K := k)).secondCountableTopology | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstance
  haveI : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Pi.t2Space
  haveI : T2Space (RamanujanSelberg.G k r) := by first | exact Units.instT2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.glSecondCountable | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.gl_closedEmb.locallyCompactSpace | infer_instance
  haveI : BorelSpace (RamanujanSelberg.G k r) := by first | exact ⟨rfl⟩ | infer_instance
  haveI := Z.h
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_convolution_of_locallyIntegrable he (testFunction_continuous_comp_inv (hβ i)) (testFunction_hasCompactSupport_comp_inv (hβ i)))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem hasCompactSupport_combinedKernel {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} (m : Fin n → Dat k → ℂ) {β : Fin n → RamanujanSelberg.G k r → ℂ}
    (hβ : ∀ i, IsAdelicTestFunction₂ Sg (β i)) (x : Dat k) (τ : ℂ) : HasCompactSupport (PS m β x τ) := by
  haveI : T2Space (RamanujanSelberg.Ad k) := by first | exact (GT.San.Xi (K := k)).symm.t2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.Ad k) := by
    first | exact (GT.San.Xi (K := k)).secondCountableTopology | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstance
  haveI : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Pi.t2Space
  haveI : T2Space (RamanujanSelberg.G k r) := by first | exact Units.instT2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.glSecondCountable | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.gl_closedEmb.locallyCompactSpace | infer_instance
  haveI : BorelSpace (RamanujanSelberg.G k r) := by first | exact ⟨rfl⟩ | infer_instance
  have h := cpt_sum Finset.univ (φ := fun j y => star (m j x) * star (β j y))
    (fun j => ((hβ j).2.2.1.comp_left (g := star) (star_zero _)).mul_left)
  exact h.mul_left

theorem continuous_combinedKernel {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} (m : Fin n → Dat k → ℂ) {β : Fin n → RamanujanSelberg.G k r → ℂ}
    (hβ : ∀ i, IsAdelicTestFunction₂ Sg (β i)) (x : Dat k) (τ : ℂ) : Continuous (PS m β x τ) :=
  continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_const.mul (testFunction_continuous (hβ j)).star)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem aSmo_PS {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} (m : Fin n → Dat k → ℂ) {β : Fin n → RamanujanSelberg.G k r → ℂ}
    (hβ : ∀ i, IsAdelicTestFunction₂ Sg (β i)) (x : Dat k) (τ : ℂ) : IsSmoothAlongFlows Pt (PS m β x τ) := by
  haveI : T2Space (RamanujanSelberg.Ad k) := by first | exact (GT.San.Xi (K := k)).symm.t2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.Ad k) := by
    first | exact (GT.San.Xi (K := k)).secondCountableTopology | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstance
  haveI : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Pi.t2Space
  haveI : T2Space (RamanujanSelberg.G k r) := by first | exact Units.instT2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.glSecondCountable | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.gl_closedEmb.locallyCompactSpace | infer_instance
  haveI : BorelSpace (RamanujanSelberg.G k r) := by first | exact ⟨rfl⟩ | infer_instance
  exact aSmo_const_mul (isSmoothAlongFlows_sum Finset.univ (φ := fun j y => star (m j x) * star (β j y))
    fun j => aSmo_const_mul (isSmoothAlongFlows_star (hβ j).1) _) _

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem nn_eq (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} (m : Fin n → Dat k → ℂ) {β : Fin n → RamanujanSelberg.G k r → ℂ}
    (hβ : ∀ i, IsAdelicTestFunction₂ Sg (β i)) (x : Dat k) (τ : ℂ) {e : RamanujanSelberg.G k r → ℂ} (he : LocallyIntegrable e Z.μ) :
    τ⁻¹ • AdjointMulConvolutionSum Z m β x e = cv Z.μ (ConvolutionCombination Z m β x e) (PS m β x τ) := by
  haveI : T2Space (RamanujanSelberg.Ad k) := by first | exact (GT.San.Xi (K := k)).symm.t2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.Ad k) := by
    first | exact (GT.San.Xi (K := k)).secondCountableTopology | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstance
  haveI : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Pi.t2Space
  haveI : T2Space (RamanujanSelberg.G k r) := by first | exact Units.instT2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.glSecondCountable | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.gl_closedEmb.locallyCompactSpace | infer_instance
  haveI : BorelSpace (RamanujanSelberg.G k r) := by first | exact ⟨rfl⟩ | infer_instance
  haveI := Z.h
  have hsum : (∑ i, m i x • Z.R (β i) e) = ConvolutionCombination Z m β x e := by
    funext g
    simp [ConvolutionCombination, Finset.sum_apply, smoothing_eq_convolution₂]
  have hint : ∀ j g, Integrable (fun h => ConvolutionCombination Z m β x e h * star (β j (h⁻¹ * g))) Z.μ := fun j g =>
    integrable_convolution_integrand₂ (ψ := fun y => star (β j y)) (continuous_UU Z m hβ x he).locallyIntegrable (testFunction_continuous (hβ j)).star
      ((hβ j).2.2.1.comp_left (g := star) (star_zero _)) g
  unfold AdjointMulConvolutionSum
  rw [hsum]
  funext g
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, smoothing_eq_convolution₂, inv_inv]
  unfold cv PS
  have e1 : (fun h => ConvolutionCombination Z m β x e h * (τ⁻¹ * ∑ j, star (m j x) * star (β j (h⁻¹ * g)))) =
      fun h => τ⁻¹ * ∑ j, star (m j x) * (ConvolutionCombination Z m β x e h * star (β j (h⁻¹ * g))) := by
    funext h
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, integral_const_mul, integral_finset_sum _ fun j _ => (hint j g).const_mul _]
  simp only [integral_const_mul]

end ArtinGaloisProofs.BoundedMeasurableKey
