import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.BoundedConnection.TaylorFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.ShiftedOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.PolesAndLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.LeafBounds

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

def isBoundedLaurentComponent (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (a : Fin (m + 1) → Fin h → ℤ_[p])
    (y : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ (B : ℕ) (g : PS m CC), y = (sK m CC)⁻¹ ^ B * ik (br β a * g) ∧ HasGaussNormLe r g (K * r 0 ^ B)

theorem smul_eq_fraction_C_mul (c : CC) (y : LeafSeriesFractionField m CC) : c • y = ik (C c) * y := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply CC (PS m CC) (LeafSeriesFractionField m CC)]
  rfl

theorem CL_big (G : Rg β r) {a : Fin (m + 1) → Fin h → ℤ_[p]} {y : LeafSeriesFractionField m CC} {K : ℝ} (hy : isBoundedLaurentComponent β r a y K) :
    ∃ B0 : ℕ, ∀ B, B0 ≤ B → ∃ g : PS m CC, y = (sK m CC)⁻¹ ^ B * ik (br β a * g) ∧ HasGaussNormLe r g (K * r 0 ^ B) := by
  obtain ⟨B0, g, e, hg⟩ := hy
  refine ⟨B0, fun B hB => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hB
  refine ⟨X 0 ^ c * g, ?_, ?_⟩
  · have h1 : (sK m CC)⁻¹ ^ c * sK m CC ^ c = 1 := by rw [← mul_pow, inv_mul_cancel₀ sK_ne, one_pow]
    rw [mul_left_comm (br β a), ik_X_zero_pow_mul, e, pow_add]
    linear_combination (-(sK m CC)⁻¹ ^ B0 * ik (br β a * g)) * h1
  · exact gaussLe_mono (gaussLe_mul (radius_nonneg_of_Rg G) (Le_X_pow (radius_nonneg_of_Rg G) 0 c) hg) (le_of_eq (by ring))

theorem CL_mono (G : Rg β r) (a : Fin (m + 1) → Fin h → ℤ_[p]) (y : LeafSeriesFractionField m CC) (K K' : ℝ) (hy : isBoundedLaurentComponent β r a y K)
    (hK : K ≤ K') : isBoundedLaurentComponent β r a y K' := by
  obtain ⟨B, g, e, hg⟩ := hy
  exact ⟨B, g, e, gaussLe_mono hg (mul_le_mul_of_nonneg_right hK (pow_nonneg (radius_nonneg_of_Rg G 0) B))⟩

theorem isBoundedLaurentComponent_add (G : Rg β r) (a : Fin (m + 1) → Fin h → ℤ_[p]) (y y' : LeafSeriesFractionField m CC) (K : ℝ) (hy : isBoundedLaurentComponent β r a y K)
    (hy' : isBoundedLaurentComponent β r a y' K) : isBoundedLaurentComponent β r a (y + y') K := by
  obtain ⟨B, hB⟩ := CL_big G hy
  obtain ⟨B', hB'⟩ := CL_big G hy'
  obtain ⟨g, e, hg⟩ := hB _ (le_max_left B B')
  obtain ⟨g', e', hg'⟩ := hB' _ (le_max_right B B')
  exact ⟨max B B', g + g', by rw [e, e', mul_add, map_add, mul_add], by simpa using gaussLe_add (radius_nonneg_of_Rg G) hg hg'⟩

theorem CL_smul (G : Rg β r) (a : Fin (m + 1) → Fin h → ℤ_[p]) (c : CC) (y : LeafSeriesFractionField m CC) (K : ℝ)
    (hy : isBoundedLaurentComponent β r a y K) : isBoundedLaurentComponent β r a (c • y) (‖c‖ * K) := by
  obtain ⟨B, g, e, hg⟩ := hy
  refine ⟨B, C c * g, ?_, by rw [mul_assoc]; exact gaussLe_mul (radius_nonneg_of_Rg G) (gaussLe_C c) hg⟩
  rw [smul_eq_fraction_C_mul, e]
  simp only [map_mul]
  ring

theorem isBoundedLaurentComponent_zero (a : Fin (m + 1) → Fin h → ℤ_[p]) (K : ℝ) (hK : 0 ≤ K) : isBoundedLaurentComponent β r a 0 K :=
  ⟨0, 0, by simp, gaussLe_zero r (by simpa using hK)⟩

theorem CL_NLe (G : Rg β r) {a : Fin (m + 1) → Fin h → ℤ_[p]} {y : LeafSeriesFractionField m CC} {K : ℝ} (hy : isBoundedLaurentComponent β r a y K) :
    NLe β r y K := by
  obtain ⟨B, g, e, hg⟩ := hy
  refine ⟨B, br β a * g, ?_, HLe_ex (β := β) a hg⟩
  rw [e, mul_right_comm, ← mul_pow, inv_mul_cancel₀ sK_ne, one_pow, one_mul]

theorem CL_dec (G : Rg β r) (hS : Sys β r Ξ) {x : LeafSeriesFractionField m CC} {K : ℝ} (hK : 0 ≤ K) (hx : NLe β r x K) :
    ∃ y : (Fin (m + 1) → Fin h → ℤ_[p]) → LeafSeriesFractionField m CC, x = ∑ a ∈ Fintype.piFinset Ξ, y a ∧ ∀ a, isBoundedLaurentComponent β r a (y a) K := by
  obtain ⟨B, g, e, hg⟩ := hx
  obtain ⟨c, h1, h2⟩ := exists_components_normLe_of_holomorphicNormLe G hS (mul_nonneg hK (pow_nonneg (radius_nonneg_of_Rg G 0) B)) hg
  refine ⟨fun a => (sK m CC)⁻¹ ^ B * ik (br β a * c a), ?_, fun a => ⟨B, c a, rfl, h2 a⟩⟩
  rw [← Finset.mul_sum, ← map_sum, ← h1, ← e, mul_left_comm, ← mul_pow, inv_mul_cancel₀ sK_ne, one_pow, mul_one]

theorem CL_uniq (G : Rg β r) (hS : Sys β r Ξ) (y y' : (Fin (m + 1) → Fin h → ℤ_[p]) → LeafSeriesFractionField m CC)
    (hy : ∀ a ∈ Fintype.piFinset Ξ, (∃ K, isBoundedLaurentComponent β r a (y a) K) ∧ ∃ K, isBoundedLaurentComponent β r a (y' a) K)
    (e : ∑ a ∈ Fintype.piFinset Ξ, y a = ∑ a ∈ Fintype.piFinset Ξ, y' a) : ∀ a ∈ Fintype.piFinset Ξ, y a = y' a := by
  have h1 : ∀ a, ∃ B0 : ℕ, ∀ B, B0 ≤ B → ∃ g : PS m CC, a ∈ Fintype.piFinset Ξ →
      y a - y' a = (sK m CC)⁻¹ ^ B * ik (br β a * g) ∧ IsRestricted r g := fun a => by
    by_cases ha : a ∈ Fintype.piFinset Ξ
    · obtain ⟨⟨K, h⟩, K', h'⟩ := hy a ha
      obtain ⟨B, hB⟩ := CL_big G h
      obtain ⟨B', hB'⟩ := CL_big G h'
      refine ⟨max B B', fun B1 h1 => ?_⟩
      obtain ⟨g, e, hg⟩ := hB _ ((le_max_left B B').trans h1)
      obtain ⟨g', e', hg'⟩ := hB' _ ((le_max_right B B').trans h1)
      exact ⟨g - g', fun _ => ⟨by rw [e, e', mul_sub (br β a), map_sub, mul_sub], restr_sub hg.1 hg'.1⟩⟩
    · exact ⟨0, fun _ _ => ⟨0, fun h => absurd h ha⟩⟩
  choose B0 hB0 using h1
  have h2 : ∀ a, ∃ g : PS m CC, a ∈ Fintype.piFinset Ξ → y a - y' a =
      (sK m CC)⁻¹ ^ (Fintype.piFinset Ξ).sup B0 * ik (br β a * g) ∧ IsRestricted r g := fun a => by
    by_cases ha : a ∈ Fintype.piFinset Ξ
    · exact hB0 a _ (Finset.le_sup ha)
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using h2
  have h3 : ∑ a ∈ Fintype.piFinset Ξ, br β a * g a = 0 := by
    have h4 := sub_eq_zero.2 e
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun a ha => (hg a ha).1, ← Finset.mul_sum, ← map_sum] at h4
    exact toFraction_injective₂ (((mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ (inv_ne_zero sK_ne))).trans
      (map_zero _).symm)
  intro a ha
  rw [← sub_eq_zero, (hg a ha).1, components_eq_zero_of_sum_bracket_mul_eq_zero G hS g (fun a ha => (hg a ha).2) h3 a ha]
  simp

def eulerSubOneDivVariable (w : Fin (m + 1) → ℤ) : Module.End CC (LeafSeriesFractionField m CC) where
  toFun x := (sK m CC)⁻¹ * (EulerDerivationFractionField w x - x)
  map_add' x y := by rw [fractionEuler_add]; ring
  map_smul' c x := by rw [smul_eq_fraction_C_mul, RingHom.id_apply, smul_eq_fraction_C_mul, fractionEuler_C_mul]; ring

theorem CL_step (L : LeafModule₂ p CC m h R f) (G : Rg L.β r) (hw : L.w = Fin.cons 1 0) {μ : ℝ} (h1 : 1 ≤ μ * r 0)
    (a : Fin (m + 1) → Fin h → ℤ_[p]) (y : LeafSeriesFractionField m CC) (K : ℝ) (hy : isBoundedLaurentComponent L.β r a y K) :
    isBoundedLaurentComponent L.β r a ((eulerSubOneDivVariable L.w - L.β 0 (a 0) • 1 : Module.End CC (LeafSeriesFractionField m CC)) y) (μ * K) := by
  obtain ⟨B, g, e, hg⟩ := hy
  have hw0 : L.w 0 = 1 := by rw [hw]; rfl
  have h2 := normLe_shiftedOperatorCoefficient L (radius_nonneg_of_Rg G) h1 (fun i b => by
    rw [hw]; simpa using zero_le_one.trans h1) a B hg
  have h3 := gaussLe_mono hg (le_mul_of_one_le_left (Le_nonneg (radius_nonneg_of_Rg G) hg) h1)
  refine ⟨B + 1, shiftedOperatorCoefficient L a B g - g, ?_, gaussLe_mono (gaussLe_sub (radius_nonneg_of_Rg G) h2 h3) (le_of_eq (by rw [max_self]; ring))⟩
  have h4 := th_scalar L hw0 a B g
  rw [← e] at h4
  rw [mul_sub (br L.β a), map_sub, mul_sub, ← h4, pow_succ', mul_assoc, ← e, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, smul_eq_fraction_C_mul]
  change (sK m CC)⁻¹ * (EulerDerivationFractionField L.w y - y) - _ = _
  ring

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
