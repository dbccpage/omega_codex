import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.GenerationStatement

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def HasConstantLevel (p : ℕ) (L : Subfield (Cl K)) (T : Set L) (x : L) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ g g' : L ≃+* L,
    (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g z = z) →
    (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g' z = z) →
    (∀ y : L, y ^ (p ^ m) = y → g y = g' y) → (∀ t ∈ T, g t = g' t) → g x = g' x

theorem monoid_pow_pow_mul_eq_self {M : Type} [Monoid M] {p : ℕ} {y : M} {m : ℕ} (h : y ^ (p ^ m) = y) :
    ∀ j : ℕ, y ^ (p ^ (m * j)) = y := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem exists_common_constantLevel {p : ℕ} {L : Subfield (Cl K)} {T : Set L} {a b : L}
    (ha : HasConstantLevel p L T a) (hb : HasConstantLevel p L T b) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g g' : L ≃+* L,
    (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g z = z) →
    (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g' z = z) →
    (∀ y : L, y ^ (p ^ m) = y → g y = g' y) → (∀ t ∈ T, g t = g' t) →
      g a = g' a ∧ g b = g' b := by
  obtain ⟨m1, h1, f1⟩ := ha
  obtain ⟨m2, h2, f2⟩ := hb
  refine ⟨m1 * m2, Nat.one_le_iff_ne_zero.mpr (by positivity), fun g g' hg hg' hy hT => ⟨?_, ?_⟩⟩
  · exact f1 g g' hg hg' (fun y hy1 => hy y (monoid_pow_pow_mul_eq_self hy1 m2)) hT
  · exact f2 g g' hg hg' (fun y hy1 => hy y (by rw [mul_comm]; exact monoid_pow_pow_mul_eq_self hy1 m1)) hT

def ConstantLevelSubfield (p : ℕ) (L : Subfield (Cl K)) (T : Set L) : Subfield (Cl K) where
  carrier := {y | ∃ h : y ∈ L, HasConstantLevel p L T ⟨y, h⟩}
  mul_mem' := by
    rintro a b ⟨ha, pa⟩ ⟨hb, pb⟩
    obtain ⟨m, hm, f⟩ := exists_common_constantLevel pa pb
    refine ⟨L.mul_mem ha hb, m, hm, fun g g' hg hg' hy hT => ?_⟩
    obtain ⟨e1, e2⟩ := f g g' hg hg' hy hT
    have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul, map_mul, e1, e2]
  one_mem' := ⟨L.one_mem, 1, le_rfl, fun g g' _ _ _ _ => by
    have : (⟨1, L.one_mem⟩ : L) = 1 := rfl
    rw [this, map_one, map_one]⟩
  add_mem' := by
    rintro a b ⟨ha, pa⟩ ⟨hb, pb⟩
    obtain ⟨m, hm, f⟩ := exists_common_constantLevel pa pb
    refine ⟨L.add_mem ha hb, m, hm, fun g g' hg hg' hy hT => ?_⟩
    obtain ⟨e1, e2⟩ := f g g' hg hg' hy hT
    have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, map_add, e1, e2]
  zero_mem' := ⟨L.zero_mem, 1, le_rfl, fun g g' _ _ _ _ => by
    have : (⟨0, L.zero_mem⟩ : L) = 0 := rfl
    rw [this, map_zero, map_zero]⟩
  neg_mem' := by
    rintro a ⟨ha, m, hm, f⟩
    refine ⟨L.neg_mem ha, m, hm, fun g g' hg hg' hy hT => ?_⟩
    have : (⟨-a, L.neg_mem ha⟩ : L) = -⟨a, ha⟩ := rfl
    rw [this, map_neg, map_neg, f g g' hg hg' hy hT]
  inv_mem' := by
    rintro a ⟨ha, m, hm, f⟩
    refine ⟨L.inv_mem ha, m, hm, fun g g' hg hg' hy hT => ?_⟩
    have : (⟨a⁻¹, L.inv_mem ha⟩ : L) = (⟨a, ha⟩ : L)⁻¹ := rfl
    rw [this, map_inv₀, map_inv₀, f g g' hg hg' hy hT]


theorem autDeterminedByConstantLevel_holds : AutDeterminedByConstantLevel := by
  intro p hp ka K _ _ _ _ _ hKf L hL hK hTT
  obtain ⟨T0, hT0f, hLeq⟩ := hTT
  refine ⟨Subtype.val ⁻¹' T0, hT0f.preimage Subtype.val_injective.injOn, fun x => ?_⟩
  have hkb : ClosureConstantField (K := K) p ≤ ConstantLevelSubfield p L (Subtype.val ⁻¹' T0) := by
    rw [ClosureConstantField, Subfield.closure_le]
    intro y hy
    obtain ⟨n, hn, hyn⟩ := hy
    have hyL : y ∈ L := hL (Subfield.subset_closure ⟨n, hn, hyn⟩)
    exact ⟨hyL, n, hn, fun g g' _ _ hy' _ =>
      hy' _ (Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hyn))⟩
  have hle : L ≤ ConstantLevelSubfield p L (Subtype.val ⁻¹' T0) := by
    conv_lhs => rw [hLeq]
    rw [Subfield.closure_le]
    rintro y ((⟨a, rfl⟩ | hy) | hy)
    · exact ⟨hK a, 1, le_rfl, fun g g' hg hg' _ _ => by rw [hg _ ⟨a, rfl⟩, hg' _ ⟨a, rfl⟩]⟩
    · exact hkb hy
    · have hyL : y ∈ L := by rw [hLeq]; exact Subfield.subset_closure (Or.inr hy)
      exact ⟨hyL, 1, le_rfl, fun g g' _ _ _ hT => hT _ hy⟩
  obtain ⟨h, m, hm, f⟩ := hle x.2
  exact ⟨m, hm, f⟩

end G
end PadicSections

end
