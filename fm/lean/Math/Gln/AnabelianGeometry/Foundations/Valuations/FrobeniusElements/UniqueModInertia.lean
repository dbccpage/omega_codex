import Gln.AnabelianGeometry.Foundations.LFunctions.TrivialZeros.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.LeastDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.Residue

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDegreeLemmas

open B HR AffineCurveCorrespondences TrivialZeroRoots

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]

theorem dg {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (h : HE.Fr p g w n) : HasFrobeniusDegree₃ p g n :=
  AffineCurveCorrespondences.InertiaConjugation₂.hasFrobeniusDegree_of_frobenius p h

theorem dvd (Y : Cv K) (a : ℕ) (hY : Y.IsAdmissibleCurve p a) {g : HE.GK K} (hg : g ∈ Y.G)
    {w : ValuationSubring (HE.Cl K)} {n : ℕ} (h : HE.Fr p g w n) : a ∣ n :=
  FrobeniusDegreeAndResidue.deg_dvd p Y a hY hg h

theorem Dg_of_Fb {Y : Cv K} {w : ValuationSubring (HE.Cl K)} {g : Y.G} {n : ℕ} (h : IsFrobeniusAtGoodPlace p Y w g n) : HasFrobeniusDegree₃ p g.1 n :=
  dg p h.2

theorem dvd_of_Fb {Y : Cv K} {a : ℕ} (hY : Y.IsAdmissibleCurve p a) {w : ValuationSubring (HE.Cl K)} {g : Y.G} {n : ℕ}
    (h : IsFrobeniusAtGoodPlace p Y w g n) : a ∣ n :=
  dvd p Y a hY g.2 h.2

theorem one_le_of_Fb {Y : Cv K} {w : ValuationSubring (HE.Cl K)} {g : Y.G} {n : ℕ} (h : IsFrobeniusAtGoodPlace p Y w g n) : 1 ≤ n := h.2.1

theorem inert {g g' : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hg : HE.Fr p g w n) (hg' : HE.Fr p g' w n) :
    HE.InertAt (g⁻¹ * g') w := by
  haveI := FrobeniusDegreeAndResidue.charP_closure (K := K) p
  have hinv : ∀ x, g⁻¹ x ∈ w ↔ x ∈ w := fun x => by
    have := hg.2.1 (g⁻¹ x)
    rw [show g (g⁻¹ x) = x from by simp] at this; exact this.symm
  have hmul : ∀ x, (g⁻¹ * g') x = g⁻¹ (g' x) := fun x => rfl
  refine ⟨fun x => by rw [hmul, hinv, hg'.2.1], fun a ha => ?_⟩
  rw [hmul]
  set b := g⁻¹ (g' a) with hb
  have hbw : b ∈ w := (hinv _).2 ((hg'.2.1 a).2 ha)
  have hgb : g b = g' a := by simp [hb]
  have h1 := hg.2.2 b hbw
  have h2 := hg'.2.2 a ha
  rw [hgb] at h1
  have e : (b - a) ^ p ^ n = (g' a - a ^ p ^ n) - (g' a - b ^ p ^ n) := by
    rw [sub_pow_char_pow]; ring
  have h3 : w.valuation ((b - a) ^ p ^ n) < 1 := by
    rw [e]; exact lt_of_le_of_lt (w.valuation.map_sub _ _) (max_lt h2 h1)
  rw [Valuation.map_pow] at h3
  by_contra hc
  exact absurd h3 (not_lt.2 (one_le_pow₀ (not_lt.1 hc)))

theorem inert_nn {Y : Cv K} {g g' : HE.GK K} (hg0 : g ∈ Y.G) (hg0' : g' ∈ Y.G) {w : ValuationSubring (HE.Cl K)} {n : ℕ}
    (hw : Gd Y.F Y.S w) (hg : HE.Fr p g w n) (hg' : HE.Fr p g' w n) : g⁻¹ * g' ∈ GeometricProLKernelSet p l Y :=
  fun _ _ _ _ hI _ => hI w hw _ (Y.G.mul_mem (Y.G.inv_mem hg0) hg0') (inert p hg hg')

theorem frobenius_unique_mod_inertia {Y : Cv K} {w : ValuationSubring (HE.Cl K)} {g g' : Y.G} {n : ℕ} (hg : IsFrobeniusAtGoodPlace p Y w g n) (hg' : IsFrobeniusAtGoodPlace p Y w g' n) :
    g.1⁻¹ * g'.1 ∈ GeometricProLKernelSet p l Y :=
  inert_nn p l g.2 g'.2 hg.1 hg.2 hg'.2

end FrobeniusDegreeLemmas
end G
end PadicSections
