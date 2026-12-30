import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.ConstantsStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.ConstantRoots

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

theorem mem_kSet_of_pow_prime_pow_eq_one₃ (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) {x : HE.Cl K} (j : ℕ)
    (hx : x ^ (l ^ j) = 1) : x ∈ HE.kSet (K := K) p :=
  exists_pow_pow_eq_self_of_pow_eq_one p (l ^ j) (Nat.one_le_pow _ _ hl.pos)
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)) x hx

theorem primePowerRoots_aux (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (D : HE.Datum K) {M : ℕ}
    (b : ℕ) {g : HE.GK K} (hg : g ∈ (D.Km M).fixingSubgroup) (hgb : g ∈ HE.barPart (K := K) p ⊤) :
    g ∈ HE.GLa l D M b := by
  rw [HE.GLa, IntermediateField.fixingSubgroup_sup]
  refine ⟨hg, ?_⟩
  have hle : HE.adjRoots (K := K) l b ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [HE.adjRoots, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hs : Subgroup.zpowers g ≤ MulAction.stabilizer (HE.GK K) x :=
      Subgroup.zpowers_le.2 (by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact hgb.2 x (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl b hx))
    have := hs hf
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact this
  exact Subgroup.zpowers_le.1 ((IntermediateField.le_iff_le _ _).1 hle)

theorem guard_val (l : ℕ) {v : HE.Cl K} (hv0 : v ≠ 0) (j : ℕ) (hv : v ^ (l ^ j) = 1) :
    ((KummerCharacterFamilies.guard l v : (HE.Cl K)ˣ) : HE.Cl K) = v := by
  rw [KummerCharacterFamilies.guard, dif_pos ⟨hv0, j, hv⟩]
  rfl

theorem guard_eq (l : ℕ) {v : HE.Cl K} (hv0 : v ≠ 0) (j : ℕ) (hv : v ^ (l ^ j) = 1) (w : LR K l)
    (hw : ((w : (HE.Cl K)ˣ) : HE.Cl K) = v) : KummerCharacterFamilies.guard l v = w := by
  apply Subtype.ext; apply Units.ext; rw [guard_val l hv0 j hv, hw]

theorem guard_mul (l : ℕ) {a c : HE.Cl K} (ha0 : a ≠ 0) (i : ℕ) (ha : a ^ (l ^ i) = 1)
    (hc0 : c ≠ 0) (j : ℕ) (hc : c ^ (l ^ j) = 1) : KummerCharacterFamilies.guard l (a * c) = KummerCharacterFamilies.guard l a * KummerCharacterFamilies.guard l c := by
  have hac : (a * c) ^ (l ^ (i + j)) = 1 := by
    rw [mul_pow, pow_add, pow_mul, ha, one_pow, mul_comm (l ^ i), pow_mul, hc, one_pow, one_mul]
  refine guard_eq l (mul_ne_zero ha0 hc0) (i + j) hac _ ?_
  simp [guard_val l ha0 i ha, guard_val l hc0 j hc]

theorem guard_one (l : ℕ) : KummerCharacterFamilies.guard (K := K) l 1 = 1 :=
  guard_eq l one_ne_zero 0 (by simp) 1 (by simp)

theorem lr_ne (l : ℕ) (w : LR K l) : ((w : (HE.Cl K)ˣ) : HE.Cl K) ≠ 0 := (w : (HE.Cl K)ˣ).ne_zero

theorem lr_pow (l : ℕ) (w : LR K l) : ∃ j : ℕ, ((w : (HE.Cl K)ˣ) : HE.Cl K) ^ (l ^ j) = 1 := by
  obtain ⟨j, hj⟩ := w.2
  exact ⟨j, by rw [← Units.val_pow_eq_pow_val, hj, Units.val_one]⟩

end KummerTwistRatio
end G
end PadicSections
