import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
open LocalHarmonicAnalysis.FlathNumberField (φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)

theorem exists_emb_of (E : Emb K L) (a : Lˣ) (h : ∀ x, χa a (E.A x) = 1) : ∃ E' : Emb K L, E'.δ = a := by
  have half (x) : trI ((φK L a).1 * E.R x) ≠ 2⁻¹ := fun e => by
    have : LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK L ((φK L a).1 * E.R x, (φK L a).2 * E.F 0) = 1 := h (x, 0)
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap] at this
    simp only [e, map_zero, mul_zero, show 2 * Real.pi * 2⁻¹ = Real.pi by ring] at this
    norm_num at this
  have tr (x) : trI ((φK L a).1 * E.R x) = 0 := by_contra fun z => half ((2⁻¹ / trI ((φK L a).1 * E.R x)) • x) <| by
    have sm (r : ℝ) (y : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct L) : trI (r • y) = r * trI y := by simp [trI, mul_add, Finset.mul_sum, mul_left_comm]
    rw [E.R_smul, mul_smul_comm, sm, div_mul_cancel₀ _ z]
  obtain ⟨b, hb⟩ := E.nd (E.δ⁻¹ * a : Lˣ) (by rwa [← Units.val_mul, mul_inv_cancel_left])
  have ea : (a : L) = E.δ * algebraMap K L b := by rw [hb, ← Units.val_mul, mul_inv_cancel_left]
  refine ⟨{ E with δ := a, nd := fun y hy => ?_, trR := tr, prodAdditiveCharacterTrivial := fun v x => ?_, trA := h }, rfl⟩
  · obtain ⟨c, hc⟩ := E.nd (algebraMap K L b * y) (by rwa [← mul_assoc, ← ea])
    exact ⟨c / b, by rw [map_div₀, hc, mul_div_cancel_left₀ _ (hb ▸ Units.ne_zero _)]⟩
  · refine (Finset.prod_congr rfl fun w _ => ?_).trans (E.prodAdditiveCharacterTrivial v (algebraMap K _ b * x))
    have ex : CMBaseChange.lcm w (algebraMap K _ b) = algebraMap L _ (algebraMap K L b) := (exists_completion_hom_of_mem_plOv w.2).choose_spec.2 b
    rw [ea, RingHom.map_mul, RingHom.map_mul, mul_assoc, ex]

end ArtinSoluble.X.A12.Per
