import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.Commutators

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

section
variable (E : Type) [Group E]

abbrev lcsTerm (k : ℕ) : Subgroup E := (⊤ : Subgroup E).lowerCentralSeries k

abbrev lcsQuotient (k : ℕ) : Type :=
  ↥(lcsTerm E k) ⧸ (lcsTerm E (k + 1)).subgroupOf (lcsTerm E k)

theorem lcsTerm_succ_le (k : ℕ) : lcsTerm E (k + 1) ≤ lcsTerm E k :=
  Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k)

theorem lcsTerm_antitone {m n : ℕ} (h : m ≤ n) : lcsTerm E n ≤ lcsTerm E m :=
  Subgroup.lowerCentralSeries_antitone _ h

theorem commutator_mem_lcsTerm_add_succ {p q : ℕ} {g h : E} (hg : g ∈ lcsTerm E p) (hh : h ∈ lcsTerm E q) :
    ⁅g, h⁆ ∈ lcsTerm E (p + q + 1) :=
  commutator_lowerCentralSeries_le q p (Subgroup.commutator_mem_commutator hg hh)

theorem lcsQuotient_comm (k : ℕ) (a b : lcsQuotient E k) : a * b = b * a := by
  induction a using QuotientGroup.induction_on with
  | H x =>
  induction b using QuotientGroup.induction_on with
  | H y =>
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have h : (((x * y)⁻¹ * (y * x) : ↥(lcsTerm E k)) : E) = ⁅(y : E)⁻¹, (x : E)⁻¹⁆ := by
    simp [commutatorElement_def, mul_assoc]
  rw [h]
  exact lcsTerm_antitone E (by omega) (commutator_mem_lcsTerm_add_succ E (inv_mem y.2) (inv_mem x.2))

instance lcsQuotient_cg (k : ℕ) : CommGroup (lcsQuotient E k) :=
  { (inferInstance : Group (lcsQuotient E k)) with mul_comm := lcsQuotient_comm E k }

abbrev lcsQuotientAdd (k : ℕ) : Type := Additive (lcsQuotient E k)

def lcsClass (k : ℕ) (g : E) : lcsQuotientAdd E k :=
  if h : g ∈ lcsTerm E k then Additive.ofMul (QuotientGroup.mk ⟨g, h⟩ : lcsQuotient E k) else 0

theorem lcsClass_pos (k : ℕ) (g : E) (h : g ∈ lcsTerm E k) :
    lcsClass E k g = Additive.ofMul (QuotientGroup.mk ⟨g, h⟩ : lcsQuotient E k) := dif_pos h

theorem lcsClass_one (k : ℕ) : lcsClass E k 1 = 0 := by
  rw [lcsClass_pos E k 1 (one_mem _)]; rfl

theorem lcsClass_mul (k : ℕ) {g h : E} (hg : g ∈ lcsTerm E k) (hh : h ∈ lcsTerm E k) :
    lcsClass E k (g * h) = lcsClass E k g + lcsClass E k h := by
  rw [lcsClass_pos E k _ (mul_mem hg hh), lcsClass_pos E k _ hg, lcsClass_pos E k _ hh]; rfl

theorem lcsClass_inv (k : ℕ) {g : E} (hg : g ∈ lcsTerm E k) :
    lcsClass E k g⁻¹ = - lcsClass E k g := by
  rw [lcsClass_pos E k _ (inv_mem hg), lcsClass_pos E k _ hg]; rfl

theorem lcsClass_zpow (k : ℕ) {g : E} (hg : g ∈ lcsTerm E k) (n : ℤ) :
    lcsClass E k (g ^ n) = n • lcsClass E k g := by
  rw [lcsClass_pos E k _ (zpow_mem hg n), lcsClass_pos E k _ hg]; rfl

theorem lcsClass_surj (k : ℕ) (m : lcsQuotientAdd E k) :
    ∃ g ∈ lcsTerm E k, lcsClass E k g = m := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
  refine ⟨x.1, x.2, ?_⟩
  rw [lcsClass_pos E k _ x.2]
  show Additive.ofMul (QuotientGroup.mk x : lcsQuotient E k) = m
  rw [hx]; rfl

theorem lcsClass_eq_zero_of_mem_succ (k : ℕ) {w : E} (hw : w ∈ lcsTerm E (k + 1)) : lcsClass E k w = 0 := by
  rw [lcsClass_pos E k w (lcsTerm_succ_le E k hw)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact hw

theorem inv_mul_mem_lcsTerm_succ_of_lcsClass_eq (k : ℕ) {g g' : E} (hg : g ∈ lcsTerm E k) (hg' : g' ∈ lcsTerm E k)
    (h : lcsClass E k g = lcsClass E k g') : g⁻¹ * g' ∈ lcsTerm E (k + 1) := by
  rw [lcsClass_pos E k g hg, lcsClass_pos E k g' hg'] at h
  have h2 := Additive.ofMul.injective h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h2
  exact h2

theorem lcsTerm_normal (k : ℕ) : (lcsTerm E k).Normal := inferInstance

theorem lcsClass_conj (k m : ℕ) {a c : E} (ha : a ∈ lcsTerm E m) (hc : c ∈ lcsTerm E k) :
    lcsClass E k (a * c * a⁻¹) = lcsClass E k c := by
  have e : a * c * a⁻¹ = ⁅a, c⁆ * c := by simp [commutatorElement_def, mul_assoc]
  have h1 : ⁅a, c⁆ ∈ lcsTerm E (k + 1) := lcsTerm_antitone E (by omega) (commutator_mem_lcsTerm_add_succ E ha hc)
  rw [e, lcsClass_mul E k (lcsTerm_succ_le E k h1) hc, lcsClass_eq_zero_of_mem_succ E k h1, zero_add]

end

end G
end PadicSections
