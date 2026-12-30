import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.PlaceLimit.DerivativeValuation

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_mul_mul_eq_mul_sum {ι R : Type} [CommRing R] (s : Finset ι) (c f : ι → R) (x : R) :
    ∑ l ∈ s, c l * (x * f l) = x * ∑ l ∈ s, c l * f l := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_mul_weighted_linear_combination {ι R : Type} [CommRing R] (s : Finset ι) (c w f g : ι → R) (x y : R) :
    ∑ l ∈ s, c l * (w l * (x * f l + y * g l)) =
      x * ∑ l ∈ s, c l * (w l * f l) + y * ∑ l ∈ s, c l * (w l * g l) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_mul_weighted_mul_eq_mul_sum {ι R : Type} [CommRing R] (s : Finset ι) (c w f : ι → R) (x : R) :
    ∑ l ∈ s, c l * (w l * (x * f l)) = x * ∑ l ∈ s, c l * (w l * f l) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem tendsto_quotient_zero {CC : Type} [NormedField CC] {𝒰 : Filter ℕ} {τ a c R : ℕ → CC} {La Lc LR : CC} (k : ℕ)
    (hτ : Tendsto τ 𝒰 (𝓝 0)) (ha : Tendsto a 𝒰 (𝓝 La)) (hc : Tendsto c 𝒰 (𝓝 Lc))
    (hR : Tendsto R 𝒰 (𝓝 LR)) (hR0 : LR ≠ 0) :
    Tendsto (fun N => τ N ^ (k + 1) * a N * c N / R N) 𝒰 (𝓝 0) := by
  convert (((hτ.pow (k + 1)).mul ha).mul hc).div hR hR0 using 2
  all_goals first | rfl | rw [zero_pow (Nat.succ_ne_zero k), zero_mul, zero_mul, zero_div]

end
end AbsoluteGrothendieck.W82.En
