import Mathlib
set_option autoImplicit false
open Complex Filter Topology Metric
noncomputable section
namespace ArtinGaloisProofs.a4e

def GramEntryBoundStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (h : ℂ → ℂ) (a B x δ : ℝ), Differentiable ℂ h →
    (∀ z : ℂ, 0 < z.re → h z ≠ 0) → 0 < a →
    (∀ z ∈ Metric.closedBall (a : ℂ) (4 * a), ‖h z‖ ≤ Real.exp B * ‖h a‖) →
    0 < x → x ≤ a → 0 < δ → δ ≤ 1 / 2 →
    ∃ ρs : Multiset ℂ, (∀ ρ ∈ ρs, ‖ρ‖ ≤ δ * x) ∧
      (∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.closedBall 0 (δ * x)) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) (δ * x), g z ≠ 0 ∧ h z = (ρs.map fun ρ => z - ρ).prod * g z) ∧
      -(x * (logDeriv h x).re) ≤ -((ρs.card : ℝ) * (1 - δ) / (1 + δ) ^ 2) + C * x * B / a

theorem zero_mem {h g : ℂ → ℂ} {ρs : Multiset ℂ} {r : ℝ}
    (hfac : ∀ z ∈ closedBall (0 : ℂ) r, g z ≠ 0 ∧ h z = (ρs.map fun ρ => z - ρ).prod * g z)
    {ρ₀ : ℂ} (hz : ρ₀ ∈ closedBall (0 : ℂ) r) (h0 : h ρ₀ = 0) : ρ₀ ∈ ρs := by
  obtain ⟨hg, he⟩ := hfac ρ₀ hz
  rw [he] at h0
  have hp : (ρs.map fun ρ => ρ₀ - ρ).prod = 0 := (mul_eq_zero.1 h0).resolve_right hg
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hp
  obtain ⟨ρ, hρ, he'⟩ := hp
  rwa [sub_eq_zero.1 he'] 

theorem two_le_card {ρs : Multiset ℂ} {ρ₁ ρ₂ : ℂ} (h₁ : ρ₁ ∈ ρs) (h₂ : ρ₂ ∈ ρs) (hne : ρ₁ ≠ ρ₂) :
    2 ≤ ρs.card := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h₁
  have : ρ₂ ∈ t := by
    rcases Multiset.mem_cons.1 h₂ with h | h
    · exact absurd h.symm hne
    · exact h
  rw [Multiset.card_cons]
  have := Multiset.card_pos_iff_exists_mem.2 ⟨ρ₂, this⟩
  omega

theorem diff_prod (s : Multiset ℂ) : Differentiable ℂ (fun z : ℂ => (s.map fun ρ => z - ρ).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_id.sub_const a).mul ih

theorem prod_ne_zero {s : Multiset ℂ} {z : ℂ} (hz : z ∉ s) : (s.map fun ρ => z - ρ).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨ρ, hρ, he⟩
  rw [sub_eq_zero.1 he] at hz
  exact hz hρ

theorem deriv_ne_zero {h g : ℂ → ℂ} {ρs : Multiset ℂ} {r : ℝ} (hga : AnalyticOnNhd ℂ g (closedBall 0 r))
    (hfac : ∀ z ∈ closedBall (0 : ℂ) r, g z ≠ 0 ∧ h z = (ρs.map fun ρ => z - ρ).prod * g z)
    {ρ₀ : ℂ} (hz : ρ₀ ∈ ball (0 : ℂ) r) (hmem : ρ₀ ∈ ρs) (hc : ρs.count ρ₀ ≤ 1) : deriv h ρ₀ ≠ 0 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
  have hnt : ρ₀ ∉ t := by
    intro ht
    have : 1 ≤ t.count ρ₀ := Multiset.one_le_count_iff_mem.2 ht
    rw [Multiset.count_cons_self] at hc
    omega
  have hzc : ρ₀ ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
  have hev : h =ᶠ[𝓝 ρ₀] fun z => (z - ρ₀) * ((t.map fun ρ => z - ρ).prod * g z) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with z hz'
    rw [(hfac z (ball_subset_closedBall hz')).2, Multiset.map_cons, Multiset.prod_cons, mul_assoc]
  rw [hev.deriv_eq]
  have hK : DifferentiableAt ℂ (fun z => (t.map fun ρ => z - ρ).prod * g z) ρ₀ :=
    (diff_prod t ρ₀).mul (hga ρ₀ hzc).differentiableAt
  have hd := ((hasDerivAt_id ρ₀).sub_const ρ₀).mul hK.hasDerivAt
  show deriv ((fun x => id x - ρ₀) * fun z => (t.map fun ρ => z - ρ).prod * g z) ρ₀ ≠ 0
  rw [hd.deriv]
  simp only [id, sub_self, zero_mul, add_zero, one_mul]
  exact mul_ne_zero (prod_ne_zero hnt) (hfac ρ₀ hzc).1
end ArtinGaloisProofs.a4e
