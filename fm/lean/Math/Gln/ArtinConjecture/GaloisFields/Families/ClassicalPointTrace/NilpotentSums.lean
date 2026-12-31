import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.MiddleDegreeHomotopy
import Mathlib.Data.Nat.Choose.Sum
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.FiniteLevelHomotopy

variable {L : Type} [Field L] {n0 n1 n2 k τ : Type} [Fintype n0] [Fintype n1] [Fintype n2] [Fintype k]
  [DecidableEq n1] [DecidableEq k]

lemma nil_sum {M : Type} [AddCommGroup M] [Module L M] (N : τ → Module.End L M) (hc : ∀ s t, Commute (N s) (N t))
    (x : M) (hx : ∀ t, ∃ j, (N t ^ j) x = 0) (l : List (τ × L)) :
    ∃ K, ((l.map fun p => p.2 • N p.1).sum ^ K) x = 0 := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons p l ih =>
    obtain ⟨K2, hK2⟩ := ih
    obtain ⟨K1, hK1⟩ := hx p.1
    set S := (l.map fun p => p.2 • N p.1).sum with hS
    have hcomm : Commute (p.2 • N p.1) S := by
      rw [hS]; apply Commute.list_sum_right; intro b hb
      simp only [List.mem_map] at hb; obtain ⟨q, -, rfl⟩ := hb
      exact ((hc p.1 q.1).smul_left p.2).smul_right q.2
    refine ⟨K1 + K2, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [Commute.add_pow hcomm, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have hc' : Commute ((p.2 • N p.1) ^ i) (S ^ (K1 + K2 - i)) := hcomm.pow_pow _ _
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, map_nsmul]
    by_cases h1 : K1 ≤ i
    · have e1 : ((p.2 • N p.1) ^ i) ((S ^ (K1 + K2 - i)) x) = (S ^ (K1 + K2 - i)) (((p.2 • N p.1) ^ i) x) := by
        rw [← Module.End.mul_apply, hc'.eq, Module.End.mul_apply]
      have e2 : ((p.2 • N p.1) ^ i) x = 0 := by
        rw [show i = (i - K1) + K1 by omega, pow_add, Module.End.mul_apply, smul_pow p.2 (N p.1) K1, LinearMap.smul_apply, hK1,
          smul_zero, map_zero]
      rw [e1, e2, map_zero, smul_zero]
    · have e2 : (S ^ (K1 + K2 - i)) x = 0 := by
        rw [show K1 + K2 - i = (K1 + K2 - i - K2) + K2 by omega, pow_add, Module.End.mul_apply, hK2, map_zero]
      rw [e2, map_zero, smul_zero]

lemma unip {M : Type} [AddCommGroup M] [Module L M] (N : τ → Module.End L M) (hc : ∀ s t, Commute (N s) (N t))
    (l : List (τ × L)) (P : Module.End L M) (hP : P = 1 + (l.map fun p => p.2 • N p.1).sum) (hPP : P * P = P)
    (x : M) (hx : ∀ t, ∃ j, (N t ^ j) x = 0) : P x = x := by
  obtain ⟨K, hK⟩ := nil_sum N hc x hx l
  set S := (l.map fun p => p.2 • N p.1).sum with hS
  have h2 : S * S = -S := by
    have h := hPP
    rw [hP] at h
    have e : (1 + S) * (1 + S) = 1 + S + (S + S * S) := by simp only [add_mul, mul_add, one_mul, mul_one]; try abel
    rw [e] at h
    have : S + S * S = 0 := by simpa using h
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact this)
  have key : ∀ j : ℕ, S ^ (j + 1 + 1) = -(S ^ (j + 1)) := by
    intro j; rw [pow_succ S (j + 1), pow_succ S j, mul_assoc, h2, mul_neg]
  have hSx : ∀ j : ℕ, S x = (-1 : L) ^ j • (S ^ (j + 1)) x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [ih, key j, LinearMap.neg_apply, smul_neg, pow_succ (-1 : L) j, mul_neg_one, neg_smul, neg_neg]
  have : S x = 0 := by rw [hSx K, pow_succ', Module.End.mul_apply, hK, map_zero, smul_zero]
  rw [hP, LinearMap.add_apply, this, add_zero, Module.End.one_apply]

variable {d0 : Matrix n1 n0 L} {d1 : Matrix n2 n1 L}

lemma homologyEnd_zero (h : Gd d0 d1 (0 : Matrix n1 n1 L)) : pe 0 h = 0 := by
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, homologyEnd_mk, LinearMap.zero_apply]
  rw [mk_eq_zero]; exact ⟨0, by simp [coe_rz_eq_mulVec]⟩

lemma Gd.lsum (T : τ → Matrix n1 n1 L) (hT : ∀ t, Gd d0 d1 (T t)) (l : List (τ × L)) :
    Gd d0 d1 ((l.map fun p => p.2 • T p.1).sum) := by
  induction l with
  | nil => exact ⟨fun x _ => by simp, fun y => ⟨0, by simp⟩⟩
  | cons p l ih => simp only [List.map_cons, List.sum_cons]; exact ((hT p.1).smul p.2).add ih

lemma pe_map_list_sum_smul (T : τ → Matrix n1 n1 L) (hT : ∀ t, Gd d0 d1 (T t)) (l : List (τ × L))
    (h : Gd d0 d1 ((l.map fun p => p.2 • T p.1).sum)) :
    pe _ h = (l.map fun p => p.2 • pe (T p.1) (hT p.1)).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact homologyEnd_zero _
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [homologyEnd_add ((hT p.1).smul p.2) (Gd.lsum T hT l), homologyEnd_smul p.2 (hT p.1), ih]

lemma Gd.good_mul_of_differential_mul_eq_zero {F : Matrix n1 k L} {G : Matrix k n1 L} (hF : d1 * F = 0) (hG : G * d0 = 0) : Gd d0 d1 (F * G) := by
  refine ⟨fun x _ => ?_, fun y => ⟨0, ?_⟩⟩
  · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hF, Matrix.zero_mul, Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hG, Matrix.mul_zero, Matrix.zero_mulVec, Matrix.mulVec_zero]

lemma lsum_sub {M : Type} [AddCommGroup M] [Module L M] (pT : τ → Module.End L M) (lam : τ → L)
    (l : List (τ × L)) :
    (l.map fun p => p.2 • (pT p.1 - lam p.1 • (1 : Module.End L M))).sum =
      (l.map fun p => p.2 • pT p.1).sum - (l.map fun p => p.2 * lam p.1).sum • (1 : Module.End L M) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    simp only [smul_sub, add_smul, mul_smul]; abel

end ArtinGaloisProofs.FiniteLevelHomotopy
