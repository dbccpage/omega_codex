import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Eigenfunctions

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}

structure torsionPointLeafProperties (L : LeafModule₂ p CC m h R f) : Prop where
  auxiliaryDerivationDatum : ∀ r, ∑ l, L.T l r * L.d l = WeightedEulerOperator L.w (L.d r)
  dρ : ∀ k, ∑ r, L.ρ k r * L.d r = 0
  ρth : ∀ k, ∃ μ : PS m CC, constantCoeff μ = 1 ∧
    ∀ r, WeightedEulerOperator L.w (L.ρ k r) + ∑ l, L.T r l * L.ρ k l = μ * L.ρ k r
  uni : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → PS m CC, ∀ l,
    ∑ i, u i * L.ρ l i = if l = k then L.d r else 0
  lift : ∀ (x : Fin R → CC) (k : ℤ) (q0 : Fin f → CC),
    (∀ r, ∑ l, constantCoeff (L.T r l) * x l - (k : CC) * x r = ∑ j, q0 j * constantCoeff (L.ρ j r)) →
    ∃ (v : Fin R → PS m CC) (q : Fin f → PS m CC), (∀ r, constantCoeff (v r) = x r) ∧
      ∀ r, WeightedEulerOperator L.w (v r) + ∑ l, L.T r l * v l - C (k : CC) * v r = ∑ j, q j * L.ρ j r
  ss : ∃ l : List ℤ, l.Nodup ∧ ∀ x : Fin R → CC, ∃ q : Fin f → CC, ∀ r,
    (l.foldr (fun (w : ℤ) (y : Fin R → CC) => fun i => ∑ j, constantCoeff (L.T i j) * y j - (w : CC) * y i) x) r =
      ∑ j, q j * constantCoeff (L.ρ j r)

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
