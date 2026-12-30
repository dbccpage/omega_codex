import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.HeckeWordsLinear
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TranslatesRemainSquareIntegrable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem lintegral_rightTranslate_eq (Z : Fix k r) (f : RamanujanSelberg.G k r → ENNReal) (hinv : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) (y : RamanujanSelberg.G k r) :
    ∫⁻ g in Z.D, f (g * y) ∂Z.μ = ∫⁻ g in Z.D, f g ∂Z.μ := by
  have := Z.h
  have : Z.μ.IsMulRightInvariant := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  set s : Set (RamanujanSelberg.G k r) := (fun g => g * y⁻¹) ⁻¹' Z.D with hsdef
  have hmp : MeasurePreserving (· * y) Z.μ Z.μ := measurePreserving_mul_right Z.μ y
  have hemb : MeasurableEmbedding (· * y : RamanujanSelberg.G k r → RamanujanSelberg.G k r) := (Homeomorph.mulRight y).measurableEmbedding
  have h1 := hmp.setLIntegral_comp_preimage_emb hemb f s
  have hpre : (· * y) ⁻¹' s = Z.D := by
    ext g; simp [s]
  rw [hpre] at h1
  rw [h1]
  have hs : IsFundamentalDomain (RationalGeneralLinear k r) s Z.μ :=
    Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ y⁻¹).quasiMeasurePreserving Function.bijective_id
      (fun g x => by show g.1 * x * y⁻¹ = g.1 * (x * y⁻¹); exact mul_assoc _ _ _)
  have : Countable (RationalGeneralLinear k r) := by
    have : Countable (GL (Fin r) k) := Function.Injective.countable
      (f := fun g : GL (Fin r) k => (fun i j => g.val i j : Fin r → Fin r → k))
      fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
    exact (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype
  exact hs.setLIntegral_eq Z.fd f (fun a g => hinv a g)

theorem memLp_rightTranslate₂ (Z : Fix k r) {w : RamanujanSelberg.G k r → ℂ} (hc : Continuous w) (hinv : ∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g)
    (hw : MemLp w 2 (Z.μ.restrict Z.D)) (y : RamanujanSelberg.G k r) : MemLp (fun g => w (g * y)) 2 (Z.μ.restrict Z.D) := by
  have hm : AEStronglyMeasurable (fun g => w (g * y)) (Z.μ.restrict Z.D) :=
    (hc.comp (continuous_mul_const y)).aestronglyMeasurable
  rw [MeasureTheory.memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  have := lintegral_rightTranslate_eq Z (fun g => ‖w g‖ₑ ^ (2 : ENNReal).toReal) (fun a g => by simp only [hinv]) y
  rw [this, ← eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hw.aestronglyMeasurable]
  exact MeasureTheory.memLp_iff.1 hw

theorem word_L2 (Z : Fix k r) (l : LocalElementWord k r) {w : RamanujanSelberg.G k r → ℂ} (hc : Continuous w)
    (hinv : ∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) (hw : MemLp w 2 (Z.μ.restrict Z.D)) :
    MemLp (hkW l w) 2 (Z.μ.restrict Z.D) ∧ ArtinGaloisProofs.SpectralMeasureMeasurability.Good (hkW l w) := by
  induction l with
  | nil => exact ⟨hw, hc, hinv⟩
  | cons p l ih =>
    have hg : ArtinGaloisProofs.SpectralMeasureMeasurability.Good (hkW (p :: l) w) := ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_good p.1 p.2 ih.2
    refine ⟨?_, hg⟩
    have e : hkW (p :: l) w = fun g => ∑ h ∈ (ArtinGaloisProofs.SpectralMeasureMeasurability.orbit_finite p.1 p.2).toFinset,
        hkW l w (g * RamanujanSelberg.finitePlaceEmbedding p.1 h.out) := funext (ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq p.1 p.2 _)
    rw [e]
    exact memLp_finsetSum _ fun h _ => memLp_rightTranslate₂ Z ih.2.1 ih.2.2 ih.1 _

theorem hecke_list (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) {α : Type} (L : List α) (c : α → ℂ)
    (φ : α → RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v t (fun g => (L.map fun p => c p * φ p g).sum) = fun g => (L.map fun p => c p * RamanujanSelberg.hecke v t (φ p) g).sum := by
  funext g
  simp only [ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq]
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]

end ArtinGaloisProofs.TranslatesRemainSquareIntegrable
