import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements
import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.OpenDualCone

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.HullLocallyFinite
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma hull_le (a : E) (μ : ℝ) {F : Set E} (hF : ∀ v ∈ F, inner ℝ a v ≤ μ) {p : E}
    (hp : p ∈ convexHull ℝ F) : inner ℝ a p ≤ μ := by
  have hc : Convex ℝ {v : E | inner ℝ a v ≤ μ} :=
    convex_halfSpace_le (f := fun v => inner ℝ a v)
      ⟨fun x y => inner_add_right a x y, fun c x => by simp [real_inner_smul_right]⟩ μ
  exact convexHull_min hF hc hp

lemma hull_ge (a : E) (μ : ℝ) {F : Set E} (hF : ∀ v ∈ F, μ ≤ inner ℝ a v) {p : E}
    (hp : p ∈ convexHull ℝ F) : μ ≤ inner ℝ a p := by
  have hc : Convex ℝ {v : E | μ ≤ inner ℝ a v} :=
    convex_halfSpace_ge (f := fun v => inner ℝ a v)
      ⟨fun x y => inner_add_right a x y, fun c x => by simp [real_inner_smul_right]⟩ μ
  exact convexHull_min hF hc hp

lemma cell_vec {Ω S : Set E} (hSΩ : S ⊆ Ω) (h0 : (0 : E) ∉ Ω) {F : Finset E}
    (hF : F ∈ argminCells Ω S) : (↑F : Set E) ⊆ S ∧ ∃ a : E, ‖a‖ = 1 ∧ a ∈ openDualCone Ω ∧
      ∀ s ∈ F, ∀ u ∈ S, inner ℝ a s ≤ inner ℝ a u := by
  obtain ⟨hne, ℓ, hℓ, hFe⟩ := hF
  have hsub : (↑F : Set E) ⊆ S := by
    intro s hs; rw [hFe] at hs; exact hs.1
  refine ⟨hsub, ?_⟩
  set ξ := (InnerProductSpace.toDual ℝ E).symm ℓ with hξdef
  have hin : ∀ v, inner ℝ ξ v = ℓ v := fun v => InnerProductSpace.toDual_symm_apply
  obtain ⟨s0, hs0⟩ := hne
  have hs0S : s0 ∈ S := hsub hs0
  have hs0ne : s0 ≠ 0 := fun h => h0 (h ▸ hSΩ hs0S)
  have hpos0 : 0 < ℓ s0 := hℓ s0 (subset_closure (hSΩ hs0S)) hs0ne
  have hξ : ξ ≠ 0 := by
    intro h; rw [← hin, h, inner_zero_left] at hpos0; exact lt_irrefl _ hpos0
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have ha : ∀ v, inner ℝ (‖ξ‖⁻¹ • ξ) v = ‖ξ‖⁻¹ * ℓ v := by
    intro v; rw [real_inner_smul_left, hin]
  refine ⟨‖ξ‖⁻¹ • ξ, norm_smul_inv_norm hξ, ?_, ?_⟩
  · intro v hv hv0; rw [ha]; exact mul_pos (inv_pos.mpr hn) (hℓ v hv hv0)
  · intro s hs u hu
    have hs' : s ∈ ({s | s ∈ S ∧ ∀ t ∈ S, ℓ s ≤ ℓ t} : Set E) := by rw [← hFe]; exact hs
    rw [ha, ha]; exact mul_le_mul_of_nonneg_left (hs'.2 u hu) (inv_pos.mpr hn).le

lemma lower {Ω S U : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hUb : ∀ y ∈ U, ∀ ξ ∈ closure (openDualCone Ω), δ * ‖ξ‖ ≤ inner ℝ ξ y) {ξ₀ x : E} {m₀ : ℝ}
    (hm₀ : 0 < m₀) (hmin : ∀ u ∈ S, m₀ ≤ inner ℝ ξ₀ u) {F : Finset E} (hFS : (↑F : Set E) ⊆ S)
    {t : ℝ} (ht : 0 < t) {z : E} (hz : z ∈ t • convexHull ℝ (↑F : Set E))
    (hzU : z ∈ U ∩ Metric.ball x 1) {a : E} (ha1 : ‖a‖ = 1) (hao : a ∈ openDualCone Ω)
    (hamin : ∀ s ∈ F, ∀ u ∈ S, inner ℝ a s ≤ inner ℝ a u) {s : E} (hs : s ∈ F) :
    δ * m₀ ≤ inner ℝ a s * (‖ξ₀‖ * (‖x‖ + 1)) := by
  obtain ⟨p, hp, rfl⟩ := Set.mem_smul_set.mp hz
  have h1 : inner ℝ a p ≤ inner ℝ a s :=
    hull_le a _ (fun w hw => hamin w (Finset.mem_coe.mp hw) s (hFS (Finset.mem_coe.mpr hs))) hp
  have h2 : m₀ ≤ inner ℝ ξ₀ p := hull_ge ξ₀ m₀ (fun w hw => hmin w (hFS hw)) hp
  have h3 : δ ≤ inner ℝ a (t • p) := by
    have := hUb _ hzU.1 a (subset_closure hao); rwa [ha1, mul_one] at this
  rw [real_inner_smul_right] at h3
  have h4 : inner ℝ ξ₀ (t • p) ≤ ‖ξ₀‖ * (‖x‖ + 1) := by
    calc inner ℝ ξ₀ (t • p) ≤ ‖ξ₀‖ * ‖t • p‖ := real_inner_le_norm _ _
    _ ≤ ‖ξ₀‖ * (‖x‖ + 1) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hb := hzU.2
        rw [Metric.mem_ball, dist_eq_norm] at hb
        linarith [norm_sub_norm_le (t • p) x]
  rw [real_inner_smul_right] at h4
  set μ := inner ℝ a s
  set q := inner ℝ a p
  set r := inner ℝ ξ₀ p
  have e2 : t * q ≤ t * μ := mul_le_mul_of_nonneg_left h1 ht.le
  have hμ : 0 < μ := by
    by_contra hc
    have hc' : μ ≤ 0 := not_lt.mp hc
    nlinarith [mul_le_mul_of_nonneg_left hc' ht.le]
  calc δ * m₀ ≤ t * q * m₀ := mul_le_mul_of_nonneg_right h3 hm₀.le
    _ ≤ t * μ * m₀ := mul_le_mul_of_nonneg_right e2 hm₀.le
    _ ≤ t * μ * r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = μ * (t * r) := by ring
    _ ≤ μ * (‖ξ₀‖ * (‖x‖ + 1)) := mul_le_mul_of_nonneg_left h4 hμ.le

end ArtinGaloisProofs.HullLocallyFinite
