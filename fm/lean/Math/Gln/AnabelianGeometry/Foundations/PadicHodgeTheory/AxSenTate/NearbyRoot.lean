import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem pow_card_le_norm_prod_sub₃ {l : ℕ} [Fact l.Prime] (x : ℂ_[l]) (c : ℝ) (hc : 0 ≤ c) (s : Multiset ℂ_[l])
    (hs : ∀ a ∈ s, c ≤ ‖x - a‖) : c ^ Multiset.card s ≤ ‖(s.map fun a => x - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hs a (Multiset.mem_cons_self a t)) (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      (by positivity) (norm_nonneg _)

theorem exists_root_norm_sub_le {l : ℕ} [Fact l.Prime] (g : ℂ_[l][X]) (m : ℕ) (hm : 0 < m) (hdeg : g.natDegree = m)
    (x : ℂ_[l]) (Δ B : ℝ) (hB : 0 ≤ B) (hg : ‖g.eval x‖ ≤ Δ ^ m) (hΔB : Δ ^ m ≤ ‖g.leadingCoeff‖ * B ^ m) :
    ∃ y ∈ g.roots, ‖x - y‖ ≤ B := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hdeg; omega
  have hspl := IsAlgClosed.splits g
  have hcard : Multiset.card g.roots = m := by
    rw [← hdeg]; exact IsAlgClosed.card_roots_eq_natDegree
  have hne : g.roots ≠ 0 := by intro h; rw [h] at hcard; simp at hcard; omega
  obtain ⟨y0, hy0, hmin⟩ := Multiset.exists_min_image (fun y => ‖x - y‖) hne
  refine ⟨y0, hy0, ?_⟩
  have hev : g.eval x = g.leadingCoeff * (g.roots.map fun a => x - a).prod := hspl.eval_eq_prod_roots x
  have hlc : 0 < ‖g.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hg0)
  have hprod : ‖x - y0‖ ^ m ≤ ‖(g.roots.map fun a => x - a).prod‖ := by
    rw [← hcard]; exact pow_card_le_norm_prod_sub₃ x _ (norm_nonneg _) _ hmin
  have h2 : ‖g.leadingCoeff‖ * ‖x - y0‖ ^ m ≤ ‖g.leadingCoeff‖ * B ^ m := by
    calc ‖g.leadingCoeff‖ * ‖x - y0‖ ^ m ≤ ‖g.leadingCoeff‖ * ‖(g.roots.map fun a => x - a).prod‖ :=
          mul_le_mul_of_nonneg_left hprod hlc.le
      _ = ‖g.eval x‖ := by rw [hev, norm_mul]
      _ ≤ _ := hg.trans hΔB
  have h3 := le_of_mul_le_mul_left h2 hlc
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB hm.ne').mp h3

end PadicSections.G.SectionDatumSenTheory
