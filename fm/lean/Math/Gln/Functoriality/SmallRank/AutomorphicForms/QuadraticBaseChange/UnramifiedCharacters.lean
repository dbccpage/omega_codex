import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL WeilDeligneTheory
open Polynomial
variable {x : Pt}
theorem q_cast (x : Pt) : ((x.q : ℕ) : ℂ) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) := by
  rw [← ClassFieldsTheory.H.residueCard_cast_eq]; simp
theorem nu_apply (z : ℂ) (a : x.Kˣ) : (nu x z a : ℂ) = (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)) ^ (E.F.od a) := by
  rw [← Complex.cpow_int_mul]; show ((x.q : ℕ) : ℂ) ^ _ = _; rw [q_cast]; congr 1; ring
theorem nu_unif (z : ℂ) : (nu x z (SymplecticTransfer.unif x.v) : ℂ) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) := by
  rw [nu_apply, show E.F.od (SymplecticTransfer.unif x.v) = 1 from LocalCoefficients.Loc.od_uniformizer x, zpow_one]
theorem exists_evalAtQ_X_eq {y : ℂ} (hy : y ≠ 0) : ∃ s, evq x.v (X : ℂ[X]) s = y := by
  obtain ⟨s, hs⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.X_surj (v := x.v) hy
  exact ⟨s, by rw [← hs]; simp [evq]; rfl⟩
theorem exists_q (x : Pt) {c : ℂ} (hc : c ≠ 0) : ∃ z : ℂ, ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) = c := by
  obtain ⟨s, hs⟩ := exists_evalAtQ_X_eq (x := x) hc
  exact ⟨s, by rw [← hs]; simp [evq]⟩
theorem nu_unit' (z : ℂ) {u : x.Kˣ} (hu : u ∈ F.CompletionUnits x.v) : nu x z u = 1 := by
  have : E.F.od u = 0 := by
    show F.od u = 0
    exact F.mem_completionUnits_iff_ord.1 hu
  exact Units.ext (by rw [nu_apply, this, zpow_zero]; rfl)
theorem unr_of {φ : Chr x} (h : ∀ u ∈ F.CompletionUnits x.v, φ u = 1) : ∃ z, φ = nu x z := by
  obtain ⟨z, hz⟩ := exists_q x (φ (SymplecticTransfer.unif x.v)).ne_zero
  refine ⟨z, MonoidHom.ext fun a => Units.ext ?_⟩
  set n := F.od a
  have hu : a * SymplecticTransfer.unif x.v ^ (-n) ∈ F.CompletionUnits x.v := F.split (LocalCoefficients.Loc.od_uniformizer x) a
  have e : ∀ ψ : Chr x, ψ a = ψ (a * SymplecticTransfer.unif x.v ^ (-n)) * ψ (SymplecticTransfer.unif x.v) ^ n := fun ψ => by
    rw [← map_zpow, ← map_mul, mul_assoc, ← _root_.zpow_add, neg_add_cancel, _root_.zpow_zero, mul_one]
  rw [e φ, e (nu x z), h _ hu, nu_unit' z hu, one_mul, one_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, ← hz, nu_unif]
end BaseChangeAndInduction.QuadraticBaseChangeDatum
