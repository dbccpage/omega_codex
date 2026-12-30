import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.ExponentRestrictionsAndShifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.Uniqueness

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

def seriesComponents (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (g : PS m CC) : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC :=
  Classical.epsilon (isComponentDecomposition β r Ξ g)
def holomorphicComponentPart (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (x : LeafSeriesFractionField m CC) (a : Fin (m + 1) → Fin h → ℤ_[p]) : PS m CC :=
  divSPowPart (Classical.epsilon fun q : ℕ × PS m CC => q.2 ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ q.1 = ik q.2).1
    (seriesComponents β r Ξ (Classical.epsilon fun q : ℕ × PS m CC => q.2 ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ q.1 = ik q.2).2 a)

theorem additiveBoundedGenericRadii_forall_pos (hR : Rg β r) : ∀ i, 0 < r i := fun i => (hR.gen i).1
theorem additiveBoundedGenericRadii_forall_nonneg (hR : Rg β r) : ∀ i, 0 ≤ r i := fun i => (hR.gen i).1.le
theorem restr_sub {f g : PS m CC} (hf : IsRestricted r f) (hg : IsRestricted r g) : IsRestricted r (f - g) := by
  rw [sub_eq_add_neg]; exact isRestricted.add r hf (isRestricted.neg r hg)
theorem components_unique_on_piFinset (hR : Rg β r) (hS : Sys β r Ξ) {g : PS m CC} {c c' : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    (h1 : isComponentDecomposition β r Ξ g c) (h2 : isComponentDecomposition β r Ξ g c') : ∀ a ∈ Fintype.piFinset Ξ, c a = c' a := fun a ha =>
  sub_eq_zero.mp (components_eq_zero_of_sum_bracket_mul_eq_zero hR hS (fun a => c a - c' a) (fun b hb => restr_sub (h1.2 b hb) (h2.2 b hb))
    (by simp only [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (h1.1.symm.trans h2.1)) a ha)
theorem component_spec (hR : Rg β r) (hS : Sys β r Ξ) {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) :
    isComponentDecomposition β r Ξ g (seriesComponents β r Ξ g) := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨c, h1, h2⟩ := exists_components_normLe_of_holomorphicNormLe hR hS (le_max_right K 0) (HLe_mono hK (le_max_left K 0))
  exact Classical.epsilon_spec (p := isComponentDecomposition β r Ξ g) ⟨c, h1, fun a _ => (h2 a).1⟩
theorem component_eq_of_decomposition (hR : Rg β r) (hS : Sys β r Ξ) {g : PS m CC} {c : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    (h1 : isComponentDecomposition β r Ξ g c) : ∀ a ∈ Fintype.piFinset Ξ, seriesComponents β r Ξ g a = c a :=
  components_unique_on_piFinset hR hS (component_spec hR hS (mem_holomorphic_of_componentDecomposition h1)) h1
theorem component_le_of_HLe (hR : Rg β r) (hS : Sys β r Ξ) {g : PS m CC} {K : ℝ} (hK : 0 ≤ K) (hg : HLe β r g K) :
    ∀ a ∈ Fintype.piFinset Ξ, HasGaussNormLe r (seriesComponents β r Ξ g a) K := fun a ha => by
  obtain ⟨c, h1, h2⟩ := exists_components_normLe_of_holomorphicNormLe hR hS hK hg
  rw [component_eq_of_decomposition hR hS ⟨h1, fun a _ => (h2 a).1⟩ a ha]; exact h2 a
theorem isComponents_sub {g g' : PS m CC} {c c' : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    (h1 : isComponentDecomposition β r Ξ g c) (h2 : isComponentDecomposition β r Ξ g' c') : isComponentDecomposition β r Ξ (g - g') (fun a => c a - c' a) :=
  ⟨by simp only [mul_sub, Finset.sum_sub_distrib]; rw [← h1.1, ← h2.1],
    fun a ha => restr_sub (h1.2 a ha) (h2.2 a ha)⟩
theorem cmp_X (hR : Rg β r) (k : ℕ) {g : PS m CC} {c : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    (h1 : isComponentDecomposition β r Ξ g c) : isComponentDecomposition β r Ξ (X 0 ^ k * g) (fun a => X 0 ^ k * c a) :=
  ⟨by rw [h1.1, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _,
    fun a ha => isRestricted.mul r (Le_X_pow (additiveBoundedGenericRadii_forall_nonneg hR) 0 k).1 (h1.2 a ha)⟩
theorem ik_X_zero_pow_mul (k : ℕ) (g : PS m CC) : (ik (X 0 ^ k * g) : LeafSeriesFractionField m CC) = sK m CC ^ k * ik g := by
  rw [map_mul, map_pow, fractionCoord_eq_algebraMap_X]
theorem X_pow_mul_eq_of_two_representations {x : LeafSeriesFractionField m CC} {B B' : ℕ} {g g' : PS m CC} (e : x * sK m CC ^ B = ik g)
    (e' : x * sK m CC ^ B' = ik g') : X 0 ^ B' * g = X 0 ^ B * g' :=
  toFraction_injective₂ (by rw [ik_X_zero_pow_mul, ik_X_zero_pow_mul, ← e, ← e']; ring)
theorem holomorphicComponentPart_eq_divSPowPart (hR : Rg β r) (hS : Sys β r Ξ) {x : LeafSeriesFractionField m CC} {B : ℕ} {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r)
    (e : x * sK m CC ^ B = ik g) : ∀ a ∈ Fintype.piFinset Ξ, holomorphicComponentPart β r Ξ x a = divSPowPart B (seriesComponents β r Ξ g a) := by
  intro a ha
  have hq := Classical.epsilon_spec (p := fun q : ℕ × PS m CC => q.2 ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ q.1 = ik q.2)
    ⟨(B, g), hg, e⟩
  unfold holomorphicComponentPart
  generalize (Classical.epsilon fun q : ℕ × PS m CC => q.2 ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ q.1 = ik q.2) = q at hq ⊢
  have h1 := cmp_X hR q.1 (component_spec hR hS hg)
  rw [X_pow_mul_eq_of_two_representations e hq.2] at h1
  have h2 := components_unique_on_piFinset hR hS h1 (cmp_X hR B (component_spec hR hS hq.1)) a ha
  rw [← divSPowPart_add_X_pow_mul q.1 B, ← h2, add_comm, divSPowPart_add_X_pow_mul]
theorem holomorphicPart_ik_eq_component (hR : Rg β r) (hS : Sys β r Ξ) {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) :
    ∀ a ∈ Fintype.piFinset Ξ, holomorphicComponentPart β r Ξ (ik g) a = seriesComponents β r Ξ g a := fun a ha => by
  rw [holomorphicComponentPart_eq_divSPowPart hR hS (B := 0) hg (by simp) a ha, divSPowPart_zero_left]
theorem H_Le (hR : Rg β r) (hS : Sys β r Ξ) {x : LeafSeriesFractionField m CC} {K : ℝ} (hK : 0 ≤ K) (hx : NLe β r x K) :
    ∀ a ∈ Fintype.piFinset Ξ, HasGaussNormLe r (holomorphicComponentPart β r Ξ x a) K := fun a ha => by
  obtain ⟨B, g, e, hg⟩ := hx
  rw [holomorphicComponentPart_eq_divSPowPart hR hS ⟨_, hg⟩ e a ha]
  exact D_Le (additiveBoundedGenericRadii_forall_pos hR) B (component_le_of_HLe hR hS (mul_nonneg hK (pow_nonneg (additiveBoundedGenericRadii_forall_nonneg hR 0) B)) hg a ha)
theorem X_zero_pow_mul_mem_holomorphic (hR : Rg β r) (k : ℕ) {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) : X 0 ^ k * g ∈ HolomorphicFunctions β r :=
  hg.elim fun _ hK => ⟨_, HLe_X_pow_mul (additiveBoundedGenericRadii_forall_nonneg hR) 0 k hK⟩
theorem sub_mem_holomorphic (hR : Rg β r) {f g : PS m CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) : f - g ∈ HolomorphicFunctions β r :=
  hf.elim fun _ hK => hg.elim fun _ hL => ⟨_, HLe_sub (additiveBoundedGenericRadii_forall_nonneg hR) hK hL⟩
theorem exists_common_s_pow_denominator (hR : Rg β r) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) : ∃ (B : ℕ) (f g : PS m CC),
    f ∈ HolomorphicFunctions β r ∧ g ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ B = ik f ∧ y * sK m CC ^ B = ik g := by
  obtain ⟨_, B, f, e, hf⟩ := hx
  obtain ⟨_, B', g, e', hg⟩ := hy
  exact ⟨B + B', _, _, X_zero_pow_mul_mem_holomorphic hR B' ⟨_, hf⟩, X_zero_pow_mul_mem_holomorphic hR B ⟨_, hg⟩, by rw [ik_X_zero_pow_mul, ← e]; ring,
    by rw [ik_X_zero_pow_mul, ← e']; ring⟩
theorem holomorphicComponentPart_sub (hR : Rg β r) (hS : Sys β r Ξ) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) :
    ∀ a ∈ Fintype.piFinset Ξ, holomorphicComponentPart β r Ξ (x - y) a = holomorphicComponentPart β r Ξ x a - holomorphicComponentPart β r Ξ y a := fun a ha => by
  obtain ⟨B, f, g, hf, hg, e, e'⟩ := exists_common_s_pow_denominator hR hx hy
  rw [holomorphicComponentPart_eq_divSPowPart hR hS hf e a ha, holomorphicComponentPart_eq_divSPowPart hR hS hg e' a ha,
    holomorphicComponentPart_eq_divSPowPart hR hS (B := B) (sub_mem_holomorphic hR hf hg) (by rw [sub_mul, e, e', map_sub]) a ha,
    component_eq_of_decomposition hR hS (isComponents_sub (component_spec hR hS hf) (component_spec hR hS hg)) a ha, divSPowPart_sub]
theorem divSPowPart_holomorphicComponentPart_s_pow_mul (hR : Rg β r) (hS : Sys β r Ξ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (k : ℕ) :
    ∀ a ∈ Fintype.piFinset Ξ, divSPowPart k (holomorphicComponentPart β r Ξ (sK m CC ^ (k : ℤ) * x) a) = holomorphicComponentPart β r Ξ x a := fun a ha => by
  obtain ⟨_, B, f, e, hf⟩ := hx
  rw [holomorphicComponentPart_eq_divSPowPart hR hS ⟨_, hf⟩ e a ha, holomorphicComponentPart_eq_divSPowPart hR hS (B := B) (X_zero_pow_mul_mem_holomorphic hR k ⟨_, hf⟩)
    (by rw [ik_X_zero_pow_mul, ← e, zpow_natCast, mul_assoc]) a ha,
    component_eq_of_decomposition hR hS (cmp_X hR k (component_spec hR hS ⟨_, hf⟩)) a ha, ← divSPowPart_add_X_pow_mul B k (seriesComponents β r Ξ f a)]
  ext I; simp only [D_coeff, Finsupp.single_add, add_assoc]
theorem NLe_zpow (hR : Rg β r) (c : ℤ) {x : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe β r x K) :
    NLe β r (sK m CC ^ c * x) (r 0 ^ c * K) := by
  obtain ⟨B, g, e, hg⟩ := hx
  have h0 := (additiveBoundedGenericRadii_forall_pos hR 0).ne'
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · refine ⟨B, X 0 ^ n * g, by rw [ik_X_zero_pow_mul, ← e, zpow_natCast, mul_assoc], ?_⟩
    rw [zpow_natCast, mul_assoc]; exact HLe_X_pow_mul (additiveBoundedGenericRadii_forall_nonneg hR) 0 n hg
  · refine ⟨B + n, g, by rw [← e, zpow_neg, zpow_natCast]; field_simp; ring, ?_⟩
    convert hg using 1
    rw [zpow_neg, zpow_natCast]; field_simp; ring

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
