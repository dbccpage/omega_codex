import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {m h : ℕ} {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

def hasSameComponents (β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (x y : LeafSeriesFractionField m CC) : Prop :=
  ∃ (B : ℕ) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC), (∀ a, MvPowerSeries.IsRestricted r (g a)) ∧
    x * sK m CC ^ B = ik (∑ a ∈ Fintype.piFinset Ξ, br β1 a * g a) ∧
    y * sK m CC ^ B = ik (∑ a ∈ Fintype.piFinset Ξ, br β a * g a)

structure commonRepresentativeSystem (β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) : Prop where
  hU : Uniq_Cut p
  hN : Norm_Cut p
  rg0 : Rg β r
  rg1 : Rg β1 r
  s0 : Sys β r Ξ
  s1 : Sys β1 r Ξ

theorem commonRepresentativeSystem.symm (S : commonRepresentativeSystem β β1 r Ξ) : commonRepresentativeSystem β1 β r Ξ := ⟨S.hU, S.hN, S.rg1, S.rg0, S.s1, S.s0⟩
theorem commonRepresentativeSystem.hr (S : commonRepresentativeSystem β β1 r Ξ) : ∀ i, 0 ≤ r i := fun i => (S.rg0.gen i).1.le
theorem hasSameComponents.symm {x y : LeafSeriesFractionField m CC} (hx : hasSameComponents β β1 r Ξ x y) : hasSameComponents β1 β r Ξ y x :=
  let ⟨B, g, a, b, c⟩ := hx; ⟨B, g, a, c, b⟩

theorem holomorphicNormLe_sum_components (hr : ∀ i, 0 ≤ r i) {g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC} {K : ℝ}
    (hg : ∀ a ∈ Fintype.piFinset Ξ, HasGaussNormLe r (g a) K) : HLe β r (∑ a ∈ Fintype.piFinset Ξ, br β a * g a) K :=
  ⟨_, g, rfl, hg⟩

theorem components_normLe_of_localizedNormLe (S : commonRepresentativeSystem β β1 r Ξ) {x : LeafSeriesFractionField m CC} {B : ℕ} {g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    (hg : ∀ a, MvPowerSeries.IsRestricted r (g a))
    (e : x * sK m CC ^ B = ik (∑ a ∈ Fintype.piFinset Ξ, br β1 a * g a)) {K : ℝ} (hK : 0 ≤ K) (hx : NLe β1 r x K) :
    ∀ a ∈ Fintype.piFinset Ξ, HasGaussNormLe r (g a) (K * r 0 ^ B) := by
  choose K0 h0 h1 using fun a => Le_of_restr (hg a)
  have h2 : ∑ a ∈ Fintype.piFinset Ξ, br β1 a * g a ∈ HolomorphicFunctions β1 r := ⟨∑ a ∈ Fintype.piFinset Ξ, K0 a,
    holomorphicNormLe_sum_components S.hr fun a ha => gaussLe_mono (h1 a) (Finset.single_le_sum (fun b _ => h0 b) ha)⟩
  have h3 := (S.hN CC m h β1 r S.rg1).1 x K B _ hK hx e h2
  obtain ⟨u1, u2⟩ := (S.hU CC m h β1 r S.rg1).2.2.2 Ξ S.s1
  obtain ⟨g', e', h4⟩ := u1 _ _ (mul_nonneg hK (pow_nonneg (S.hr 0) B)) h3
  intro a ha
  have := u2 (fun a => g a - g' a) (fun b _ => (gaussLe_sub S.hr (h1 b) (h4 b)).1) (by
    simp only [mul_sub, Finset.sum_sub_distrib, ← e', sub_self]) a ha
  rw [sub_eq_zero.1 this]
  exact h4 a

theorem localizedNormLe_of_hasSameComponents (S : commonRepresentativeSystem β β1 r Ξ) {x y : LeafSeriesFractionField m CC} (hx : hasSameComponents β β1 r Ξ x y) {K : ℝ} (hK : 0 ≤ K)
    (h1 : NLe β1 r x K) : NLe β r y K :=
  let ⟨B, _, a, b, c⟩ := hx; ⟨B, _, c, holomorphicNormLe_sum_components S.hr (components_normLe_of_localizedNormLe S a b hK h1)⟩

theorem exists_hasSameComponents (S : commonRepresentativeSystem β β1 r Ξ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β1 r x) : ∃ y, hasSameComponents β β1 r Ξ x y := by
  obtain ⟨K, B, G, e, hG⟩ := hx
  obtain ⟨g, rfl, h4⟩ := ((S.hU CC m h β1 r S.rg1).2.2.2 Ξ S.s1).1 _ _ (le_max_right _ 0)
    (HLe_mono hG (le_max_left _ _))
  exact ⟨_ / sK m CC ^ B, B, g, fun a => (h4 a).1, e, div_mul_cancel₀ _ (pow_ne_zero _ fractionCoord_ne_zero)⟩

theorem restr_mul (hr : ∀ i, 0 ≤ r i) {g g' : PS m CC} (hg : MvPowerSeries.IsRestricted r g)
    (hg' : MvPowerSeries.IsRestricted r g') : MvPowerSeries.IsRestricted r (g * g') :=
  let ⟨_, _, a⟩ := Le_of_restr hg; let ⟨_, _, b⟩ := Le_of_restr hg'; (gaussLe_mul hr a b).1

theorem restr_add (hr : ∀ i, 0 ≤ r i) {g g' : PS m CC} (hg : MvPowerSeries.IsRestricted r g)
    (hg' : MvPowerSeries.IsRestricted r g') : MvPowerSeries.IsRestricted r (g + g') :=
  let ⟨_, _, a⟩ := Le_of_restr hg; let ⟨_, _, b⟩ := Le_of_restr hg'; (gaussLe_add hr a b).1

theorem sameComponents_add (hr : ∀ i, 0 ≤ r i) {x y x' y' : LeafSeriesFractionField m CC} (hx : hasSameComponents β β1 r Ξ x y) (hx' : hasSameComponents β β1 r Ξ x' y') :
    hasSameComponents β β1 r Ξ (x + x') (y + y') := by
  obtain ⟨B, g, a, b, c⟩ := hx
  obtain ⟨B', g', a', b', c'⟩ := hx'
  have e : ∀ γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, ∑ a ∈ Fintype.piFinset Ξ, br γ a *
      (MvPowerSeries.X 0 ^ B' * g a + MvPowerSeries.X 0 ^ B * g' a) =
      MvPowerSeries.X 0 ^ B' * ∑ a ∈ Fintype.piFinset Ξ, br γ a * g a +
        MvPowerSeries.X 0 ^ B * ∑ a ∈ Fintype.piFinset Ξ, br γ a * g' a := fun γ => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨B + B', fun a => MvPowerSeries.X 0 ^ B' * g a + MvPowerSeries.X 0 ^ B * g' a, fun t => restr_add hr
    (restr_mul hr (Le_X_pow hr 0 B').1 (a t)) (restr_mul hr (Le_X_pow hr 0 B).1 (a' t)), ?_, ?_⟩
  · rw [e, map_add, map_mul, map_mul, ← b, ← b', map_pow, map_pow, ← fractionCoord_eq_algebraMap_X]; ring
  · rw [e, map_add, map_mul, map_mul, ← c, ← c', map_pow, map_pow, ← fractionCoord_eq_algebraMap_X]; ring

theorem sameComponents_mul_restricted (hr : ∀ i, 0 ≤ r i) {x y : LeafSeriesFractionField m CC} (hx : hasSameComponents β β1 r Ξ x y) {u : PS m CC}
    (hu : MvPowerSeries.IsRestricted r u) : hasSameComponents β β1 r Ξ (ik u * x) (ik u * y) := by
  obtain ⟨B, g, a, b, c⟩ := hx
  refine ⟨B, fun a => u * g a, fun t => restr_mul hr hu (a t), ?_, ?_⟩
  · rw [mul_assoc, b, ← map_mul, Finset.mul_sum]
    exact congrArg ik (Finset.sum_congr rfl fun _ _ => by ring)
  · rw [mul_assoc, c, ← map_mul, Finset.mul_sum]
    exact congrArg ik (Finset.sum_congr rfl fun _ _ => by ring)

theorem sameComponents_inv_s_mul {x y : LeafSeriesFractionField m CC} (hx : hasSameComponents β β1 r Ξ x y) :
    hasSameComponents β β1 r Ξ ((sK m CC)⁻¹ * x) ((sK m CC)⁻¹ * y) := by
  obtain ⟨B, g, a, b, c⟩ := hx
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  exact ⟨B + 1, g, a, by rw [← b]; field_simp; ring, by rw [← c]; field_simp; ring⟩

theorem sameComponents_neg (hr : ∀ i, 0 ≤ r i) {x y : LeafSeriesFractionField m CC} (hx : hasSameComponents β β1 r Ξ x y) : hasSameComponents β β1 r Ξ (-x) (-y) := by
  simpa using sameComponents_mul_restricted hr hx (gaussLe_C (r := r) (-1 : CC)).1

theorem hasSameComponents_right_unique (S : commonRepresentativeSystem β β1 r Ξ) {x y y' : LeafSeriesFractionField m CC} (h1 : hasSameComponents β β1 r Ξ x y) (h2 : hasSameComponents β β1 r Ξ x y') :
    y = y' := by
  have := sameComponents_add S.hr h1 (sameComponents_neg S.hr h2)
  rw [add_neg_cancel, ← sub_eq_add_neg] at this
  exact sub_eq_zero.1 (eq_zero_of_NLe (fun i => (S.rg0.gen i).1) le_rfl (localizedNormLe_of_hasSameComponents S this le_rfl NLe_zero))

open Classical in
def componentTransferMap (β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (x : LeafSeriesFractionField m CC) : LeafSeriesFractionField m CC :=
  if hx : ∃ y, hasSameComponents β β1 r Ξ x y then hx.choose else 0

theorem i_spec (S : commonRepresentativeSystem β β1 r Ξ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β1 r x) : hasSameComponents β β1 r Ξ x (componentTransferMap β β1 r Ξ x) := by
  rw [componentTransferMap, dif_pos (exists_hasSameComponents S hx)]
  exact (exists_hasSameComponents S hx).choose_spec

theorem componentTransferMap_eq_of_hasSameComponents (S : commonRepresentativeSystem β β1 r Ξ) {x y : LeafSeriesFractionField m CC} (hx : hasSameComponents β β1 r Ξ x y) : componentTransferMap β β1 r Ξ x = y := by
  rw [componentTransferMap, dif_pos ⟨y, hx⟩]
  exact hasSameComponents_right_unique S (Exists.choose_spec ⟨y, hx⟩) hx

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
