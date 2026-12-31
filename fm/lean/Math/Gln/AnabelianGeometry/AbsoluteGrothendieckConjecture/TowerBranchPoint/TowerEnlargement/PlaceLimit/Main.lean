import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.PlaceLimit.Normalisation

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Field F] [Algebra (RatFunc (Qb p)) F] [FiniteDimensional (RatFunc (Qb p)) F]
  [Algebra (Qb p) F] [IsScalarTower (Qb p) (RatFunc (Qb p)) F]
  {n : ℕ} (G : GaussField₂ p n) (b : Place (Qb p) F) (𝒰 : Ultrafilter ℕ) (io : ℕ → (F →+* G.CC))
  (hov : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ s : Qb p, io N (algebraMap (Qb p) F s) = G.io (algebraMap (Qb p) ℂ_[p] s))
  (hlim : ∀ z, b.1.valuation z < 1 → Tendsto (fun N => io N z) 𝒰 (𝓝 0))
  {m : ℕ} (ι : Fin m ↪ Fin n) (hU : (𝒰 : Filter ℕ) ≤ atTop)
  (hbd : ∀ z ∈ b.1, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N z‖ ≤ C)
include hov hlim hU hbd

theorem tendsto_mul_div_derivative_sum_zero {t : F} (ht : IsUnif b t) (Gf : Fin n → F) (hne : ∃ j, Gf (ι j) ≠ 0)
    (hz : ∀ᶠ N in (𝒰 : Filter ℕ), ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (Gf l)) = 0)
    (hpole : ∀ l, Gf l ≠ 0 → -1 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l)) (j k : Fin m) :
    Tendsto (fun N => io N (Gf (ι j)) * io N (Gf (ι k)) /
      ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (derivativeWrtParameter p t (Gf l)))) 𝒰 (𝓝 0) := by
  obtain ⟨K, nA, L, hL, tR, hGK, hKl, hZ⟩ := exists_normalisation_at_place G b 𝒰 io hov hlim ι hU hbd ht Gf hne hz hpole
  obtain ⟨Lj, tj⟩ := hKl j
  obtain ⟨Lk, tk⟩ := hKl k
  have hdt : dx (Qb p) F t ≠ 0 := dx_ne_zero_of_uniformiser b ht
  have tτ : Tendsto (fun N => io N t) 𝒰 (𝓝 0) := hlim t ht.2.1
  refine (tendsto_quotient_zero nA tτ tj tk tR hL).congr' (hZ.mono fun N hN => ?_)
  have hτ : io N t ≠ 0 := (map_ne_zero _).2 ht.1
  have hD : ∀ l, io N (derivativeWrtParameter p t (Gf l)) = (nA : G.CC) * io N t ^ (nA - 1) * io N (K l) +
      io N t ^ nA * io N (derivativeWrtParameter p t (K l)) := fun l => by
    rw [hGK l, placeDerivative_pow_mul hdt, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast]
  have hDen : ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (derivativeWrtParameter p t (Gf l))) =
      (nA : G.CC) * io N t ^ (nA - 1) * ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (K l)) +
        io N t ^ nA * ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (derivativeWrtParameter p t (K l))) := by
    simp only [hD]; exact sum_mul_weighted_linear_combination Finset.univ _ _ _ _ _ _
  have hR : ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (t * derivativeWrtParameter p t (K l))) =
      io N t * ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (derivativeWrtParameter p t (K l))) := by
    simp only [map_mul]; exact sum_mul_weighted_mul_eq_mul_sum Finset.univ _ _ _ _
  simp only
  rw [hDen, hN, mul_zero, zero_add, hR, hGK (ι j), hGK (ι k), map_mul, map_mul, map_pow]
  by_cases hS : ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (derivativeWrtParameter p t (K l))) = 0
  · simp [hS]
  · field_simp
    ring

end
end
end AbsoluteGrothendieck.W82.En
