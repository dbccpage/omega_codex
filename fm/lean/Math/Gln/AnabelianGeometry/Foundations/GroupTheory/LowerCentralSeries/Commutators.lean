import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.GradedPieces

open scoped commutatorElement

namespace PadicSections
namespace G

theorem three_subgroup_lemma_mod_normal {G : Type} [Group G] (A B C N : Subgroup G) [N.Normal]
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ N) (h2 : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  have key : ∀ X Y Z : Subgroup G, ⁅⁅X, Y⁆, Z⁆ ≤ N ↔
      ⁅⁅X.map (QuotientGroup.mk' N), Y.map (QuotientGroup.mk' N)⁆,
        Z.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    intro X Y Z
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

theorem commutator_lowerCentralSeries_le {G : Type} [Group G] (j i : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ _ j, Subgroup.commutator_comm]
    apply three_subgroup_lemma_mod_normal
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G), ← Subgroup.lowerCentralSeries_succ]
      have e : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
      rw [← e]
      exact ih (i + 1)
    · have e : i + (j + 1) + 1 = i + j + 1 + 1 := by omega
      rw [e, Subgroup.lowerCentralSeries_succ _ (i + j + 1)]
      exact Subgroup.commutator_mono (ih i) le_rfl

theorem lowerCentralSeries_le_comap {H G : Type} [Group H] [Group G] (f : H →* G) (k : ℕ) :
    (⊤ : Subgroup H).lowerCentralSeries k ≤
      ((⊤ : Subgroup G).lowerCentralSeries k).comap f := by
  induction k with
  | zero => intro a _; exact Subgroup.mem_top _
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro a ha b _
    show f ⁅a, b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1)
    rw [map_commutatorElement, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator (ih ha) (Subgroup.mem_top _)

def relativeCentralizer {G : Type} [Group G] (A M : Subgroup G) [A.Normal] [M.Normal] :
    Subgroup G where
  carrier := {x | ∀ a ∈ A, ⁅x, a⁆ ∈ M}
  one_mem' := by intro a _; simp [commutatorElement_one_left]
  mul_mem' := by
    intro x y hx hy a ha
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact M.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (hy a ha) x) (hx a ha)
  inv_mem' := by
    intro x hx a ha
    rw [commutatorElement_inv_left]
    have h : ⁅a, x⁆ ∈ M := by rw [← commutatorElement_inv]; exact M.inv_mem (hx a ha)
    simpa using Subgroup.Normal.conj_mem inferInstance _ h x⁻¹

theorem mem_relativeCentralizer_iff {G : Type} [Group G] (A M : Subgroup G) [A.Normal] [M.Normal]
    (x : G) : x ∈ relativeCentralizer A M ↔ ∀ a ∈ A, ⁅x, a⁆ ∈ M := Iff.rfl

instance relativeCentralizer_normal {G : Type} [Group G] (A M : Subgroup G) [A.Normal]
    [M.Normal] : (relativeCentralizer A M).Normal where
  conj_mem := by
    intro x hx t a ha
    have ha' : t⁻¹ * a * t ∈ A := by
      simpa using Subgroup.Normal.conj_mem inferInstance a ha t⁻¹
    have h := Subgroup.Normal.conj_mem inferInstance _ (hx _ ha') t
    rw [conjugate_commutatorElement] at h
    have e : t * (t⁻¹ * a * t) * t⁻¹ = a := by group
    rwa [e] at h

end G
end PadicSections
