import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.PlaceLimit.LeadingOrder

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem scaled_sum_eq_sum_add_pow_mul_sum {n m : ℕ} (G : GaussField₂ p n) (ι : Fin m ↪ Fin n) (f : Fin n → G.CC) (N : ℕ) :
    ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * f l) =
      ∑ l ∈ Finset.univ.map ι, G.θ l * f l + (p : G.CC) ^ N * ∑ l ∈ (Finset.univ.map ι)ᶜ, G.θ l * f l := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map ι), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hl
    rw [scalingFactorImage_eq_one_of_mem G N (Set.mem_range_self j), one_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have : l ∉ Set.range ι := fun ⟨j, hj⟩ => Finset.mem_compl.1 hl (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
    rw [scaleFactor_of_not_mem G N this]; ring

section
variable {F : Type} [Field F] [Algebra (RatFunc (Qb p)) F] [FiniteDimensional (RatFunc (Qb p)) F]
  [Algebra (Qb p) F] [IsScalarTower (Qb p) (RatFunc (Qb p)) F] (b : Place (Qb p) F)

theorem ord_uniformizer_pow₂ {t : F} (ht : IsUnif b t) (k : ℕ) : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (t ^ k) = k := by
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_pow, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_unif b ht, mul_one]

theorem ord_div_uniformizer_pow {t : F} (ht : IsUnif b t) (k : ℕ) {g : F} (hg : g ≠ 0) :
    AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (g / t ^ k) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b g - k := by
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_div b hg (pow_ne_zero k ht.1), ord_uniformizer_pow₂ b ht]

theorem mem_place_of_ord_nonneg {f : F} (h : f = 0 ∨ 0 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b f) : f ∈ b.1 := by
  rcases h with h | h
  · rw [h]; exact zero_mem _
  · exact (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord b f).2 h

theorem not_valuation_lt_one_of_ord_eq_zero {f : F} (hf : f ≠ 0) (h : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b f = 0) : ¬ b.1.valuation f < 1 := by
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.val_lt_one_iff]
  rintro (h1 | h1)
  · exact hf h1
  · omega

theorem valuation_uniformizer_mul_lt_one {t z : F} (ht : IsUnif b t) (hz : z ∈ b.1) : b.1.valuation (t * z) < 1 := by
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le ht.2.1 ((b.1.valuation_le_one_iff _).2 hz)

theorem valuation_uniformizer_mul_derivative_lt_one {t z : F} (ht : IsUnif b t) (hz : z ∈ b.1) : b.1.valuation (t * derivativeWrtParameter p t z) < 1 :=
  valuation_uniformizer_mul_lt_one b ht (AbsoluteGrothendieck.TowerFormsPoints.S8.dx_div_dx_uniformiser_mem b ht hz)

end
end
end AbsoluteGrothendieck.W82.En
