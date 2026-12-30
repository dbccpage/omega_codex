import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.ApproximateIdentities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DerivativeStability.PoincareSeries
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelSubspaceApproximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem lev_R (Z : Fix k r) {L : ℕ} {α v : RamanujanSelberg.G k r → ℂ} (hα : Lev L (fun g => α g⁻¹)) : Lev L (Z.R α v) := by
  intro u hu hv g
  have := Z.h
  have hα' : ∀ h, α (u⁻¹ * h) = α h := fun h => by
    have := hα u hu hv h⁻¹
    simpa [mul_inv_rev] using this
  unfold Fix.R
  have e := integral_mul_left_eq_self (μ := Z.μ) (fun h => α (u⁻¹ * h) * v (g * h)) u
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at e
  rw [e]
  congr 1; funext h; rw [hα']

section arch
variable [IsTotallyComplex k]

theorem der_add_of (Z : Fix k r) {j : ℕ} {B B' : ℝ} {f f' : RamanujanSelberg.G k r → ℂ} (hf : Z.Sob j B f) (hf' : Z.Sob j B' f') :
    ∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ j → der l (f + f') = der l f + der l f'
  | [], _ => rfl
  | a :: l, hl => by
    have hl' : l.length < j := by simp at hl; omega
    have ih := der_add_of Z hf hf' l hl'.le
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (f + f')) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) + RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f')
    rw [ih]; funext g
    simp only [RamanujanSelberg.lie, Pi.add_apply]
    exact deriv_add (((hf l hl'.le).2.2 hl') a g) (((hf' l hl'.le).2.2 hl') a g)

theorem sobolev_bound_add (Z : Fix k r) {j : ℕ} {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {f f' : RamanujanSelberg.G k r → ℂ}
    (hf : Z.Sob j B f) (hf' : Z.Sob j B' f') : Z.Sob j (B + B') (f + f') := by
  intro l hl
  rw [der_add_of Z hf hf' l hl]
  obtain ⟨c1, n1, d1⟩ := hf l hl
  obtain ⟨c2, n2, d2⟩ := hf' l hl
  refine ⟨c1.add c2, ?_, fun hlt a g => ?_⟩
  · refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [ENNReal.ofReal_add hB hB']
    exact add_le_add n1 n2
  · exact (d1 hlt a g).add (d2 hlt a g)

theorem sobolev_bound_mono_order (Z : Fix k r) {j j' : ℕ} {B : ℝ} {w : RamanujanSelberg.G k r → ℂ} (H : Z.Sob j B w) (hj : j' ≤ j) :
    Z.Sob j' B w := fun l hl => by
  obtain ⟨a, b, c⟩ := H l (hl.trans hj)
  exact ⟨a, b, fun hlt => c (lt_of_lt_of_le hlt hj)⟩

end arch

theorem lev_sub {L : ℕ} {f f' : RamanujanSelberg.G k r → ℂ} (hf : Lev L f) (hf' : Lev L f') : Lev L (fun g => f g - f' g) :=
  fun u hu hv g => by simp only [hf u hu hv g, hf' u hu hv g]

theorem inH_sub [IsCMField k] (hr : 0 < r) (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {f f' : RamanujanSelberg.G k r → ℂ}
    (hf : Z.InPoincareClosure Sg f) (hf' : Z.InPoincareClosure Sg f') : Z.InPoincareClosure Sg (fun g => f g - f' g) := by
  obtain ⟨c1, i1, s1, m1, a1⟩ := hf
  obtain ⟨c2, i2, s2, m2, a2⟩ := hf'
  refine ⟨c1.sub c2, fun a g => by simp only [i1 a g, i2 a g], fun v hv x hx g => by simp only [s1 v hv x hx g, s2 v hv x hx g],
    m1.sub m2, fun e he => ?_⟩
  obtain ⟨h1, hc1, hs1, hk1, hn1⟩ := a1 (e / 2) (by linarith)
  obtain ⟨h2, hc2, hs2, hk2, hn2⟩ := a2 (e / 2) (by linarith)
  have hP : Z.P (h1 + (-1 : ℂ) • h2) = Z.P h1 + (-1 : ℂ) • Z.P h2 := by
    rw [(ArtinGaloisProofs.DerivativeStability.poincareMeasurableAdditive_holds k r Z hr h1 ((-1 : ℂ) • h2) hc1 hs1 (continuous_const.smul hc2) hs2.smul_left).2,
      ArtinGaloisProofs.DerivativeStability.P_smul]
  refine ⟨h1 + (-1 : ℂ) • h2, hc1.add (continuous_const.smul hc2), hs1.add hs2.smul_left, fun v hv x hx => ?_, ?_⟩
  · exact fun g => ⟨by simp [(hk1 v hv x hx g).1, (hk2 v hv x hx g).1],
      by simp [(hk1 v hv x hx g).2, (hk2 v hv x hx g).2]⟩
  · have e1 : ((fun g => f g - f' g) - Z.P (h1 + (-1 : ℂ) • h2)) = (f - Z.P h1) - (f' - Z.P h2) := by
      rw [hP]; funext g; simp; ring
    rw [e1]
    have cP1 := ArtinGaloisProofs.DerivativeStability.continuous_poincareSeries Z hc1 hs1
    have cP2 := ArtinGaloisProofs.DerivativeStability.continuous_poincareSeries Z hc2 hs2
    refine (CompatibilityTheory.MeasureTheory.eLpNorm_sub_le (c1.sub cP1).aestronglyMeasurable (c2.sub cP2).aestronglyMeasurable (by norm_num)).trans ?_
    refine (add_le_add hn1 hn2).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact le_of_eq (by congr 1; ring)

end ArtinGaloisProofs.LevelSubspaceApproximation
