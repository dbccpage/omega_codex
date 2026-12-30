import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.Statements

open scoped commutatorElement

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

private lemma nilpotentNoncentralAbelianNormal_comm_aux {G : Type} [Group G] (S : Set G)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, a * b = b * a := by
  have h1 : ∀ a ∈ Subgroup.closure S, ∀ s ∈ S, a * s = s * a := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact fun s hs => hS x hx s hs
    | one => intro s _; simp
    | mul x y _ _ ihx ihy =>
      intro s hs
      rw [mul_assoc, ihy s hs, ← mul_assoc, ihx s hs, mul_assoc]
    | inv x _ ihx =>
      intro s hs
      have := ihx s hs
      calc x⁻¹ * s = x⁻¹ * (s * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * s) * x⁻¹ := by rw [this]
        _ = s * x⁻¹ := by group
  intro a ha b hb
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact h1 a ha x hx
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [← mul_assoc, ihx, mul_assoc, ihy, mul_assoc]
  | inv x _ ihx =>
    calc a * x⁻¹ = x⁻¹ * (x * a) * x⁻¹ := by group
      _ = x⁻¹ * (a * x) * x⁻¹ := by rw [ihx]
      _ = x⁻¹ * a := by group

private lemma nilpotentNoncentralAbelianNormal_le_center {G : Type} [Group G]
    (h2 : Subgroup.upperCentralSeries G 2 ≤ Subgroup.upperCentralSeries G 1) :
    ∀ n, Subgroup.upperCentralSeries G n ≤ Subgroup.upperCentralSeries G 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    apply h2
    rw [Subgroup.mem_upperCentralSeries_succ_iff] at hx ⊢
    exact fun y => ih (hx y)

theorem nilpotentNoncentralAbelianNormal_holds : NilpotentNoncentralAbelianNormal := by
  intro G _ _ hnil hab
  classical
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent G
  have hz : ¬ Subgroup.upperCentralSeries G 2 ≤ Subgroup.upperCentralSeries G 1 := by
    intro h2
    apply hab
    intro g h
    have hg : g ∈ Subgroup.upperCentralSeries G 1 := nilpotentNoncentralAbelianNormal_le_center h2 n (hn ▸ Subgroup.mem_top g)
    rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff] at hg
    exact (hg h).symm
  obtain ⟨x, hx2, hx1⟩ := Set.not_subset.1 hz
  have hxc : x ∉ Subgroup.center G := by rwa [← Subgroup.upperCentralSeries_one]
  have hcom : ∀ y : G, ⁅x, y⁆ ∈ Subgroup.center G := by
    rw [← Subgroup.upperCentralSeries_one]
    exact Subgroup.mem_upperCentralSeries_succ_iff.1 hx2
  let S : Set G := insert x (Subgroup.center G : Set G)
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    intro a ha b hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · rfl
      · exact (Subgroup.mem_center_iff.1 hb a)
    · exact (Subgroup.mem_center_iff.1 ha b).symm
  refine ⟨Subgroup.closure S, ⟨?_⟩, nilpotentNoncentralAbelianNormal_comm_aux S hS, x, Subgroup.subset_closure (Set.mem_insert _ _), ?_⟩
  · intro a ha g
    induction ha using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · have e : g * y * g⁻¹ = ⁅y, g⁆⁻¹ * y := by
          simp [commutatorElement_def, mul_assoc]
        rw [e]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ (hcom g))))
          (Subgroup.subset_closure (Set.mem_insert _ _))
      · have e : g * y * g⁻¹ = y := by
          rw [(Subgroup.mem_center_iff.1 hy g), mul_assoc, mul_inv_cancel, mul_one]
        rw [e]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hy)
    | one => simp
    | mul a b _ _ iha ihb =>
      have e : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [e]
      exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha =>
      have e : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [e]
      exact Subgroup.inv_mem _ iha
  · by_contra hc
    push Not at hc
    apply hxc
    rw [Subgroup.mem_center_iff]
    intro g
    exact (hc g).symm
end GreenBrauerCharacters
end G
end PadicSections
