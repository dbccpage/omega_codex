import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.FixedVector
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.Density
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {k : Type} [Field k] (e : ℕ)

abbrev OffBlockIndexPair (n e : ℕ) : Type := {r : Fin (n + 1) × Fin (n + 1) // r.1.1 ≤ e ∧ e < r.2.1}

def upperOffBlockVec (Y : Mat n k) : OffBlockIndexPair n e → k := fun r => Y r.1.1 r.1.2
def lowerOffBlockVec (Y : Mat n k) : OffBlockIndexPair n e → k := fun r => Y r.1.2 r.1.1
def upperOffBlockMat (v : OffBlockIndexPair n e → k) : Mat n k := of fun i l => if h : i.1 ≤ e ∧ e < l.1 then v ⟨(i, l), h⟩ else 0
def matM (v : OffBlockIndexPair n e → k) : Mat n k := of fun i l => if h : l.1 ≤ e ∧ e < i.1 then v ⟨(l, i), h⟩ else 0

variable {e}
theorem isUpperOffBlock_upperOffBlockMat (v : OffBlockIndexPair n e → k) : IsUpperOffBlock e (upperOffBlockMat e v) := fun i l h => by simp [upperOffBlockMat, h]
theorem isLowerOffBlock_lowerOffBlockMat (v : OffBlockIndexPair n e → k) : IsLowerOffBlock e (matM e v) := fun i l h => by
  simp only [matM, of_apply]; rw [dif_neg (by omega)]
theorem upperOffBlockVec_upperOffBlockMat (v : OffBlockIndexPair n e → k) : upperOffBlockVec e (upperOffBlockMat e v) = v := funext fun r => by simp [upperOffBlockVec, upperOffBlockMat, r.2]
theorem lowerOffBlockVec_lowerOffBlockMat (v : OffBlockIndexPair n e → k) : lowerOffBlockVec e (matM e v) = v := funext fun r => by simp [lowerOffBlockVec, matM, r.2]
theorem upperOffBlockMat_upperOffBlockVec {Y : Mat n k} (hY : IsUpperOffBlock e Y) : upperOffBlockMat e (upperOffBlockVec e Y) = Y := by
  ext i l; simp only [upperOffBlockMat, upperOffBlockVec, of_apply]; split_ifs with h
  · rfl
  · exact (hY i l h).symm
theorem lowerOffBlockMat_lowerOffBlockVec {Y : Mat n k} (hY : IsLowerOffBlock e Y) : matM e (lowerOffBlockVec e Y) = Y := by
  ext i l; simp only [matM, lowerOffBlockVec, of_apply]; split_ifs with h
  · rfl
  · exact (hY i l (by omega)).symm
theorem upperOffBlockVec_add (A B : Mat n k) : upperOffBlockVec e (A + B) = upperOffBlockVec e A + upperOffBlockVec e B := rfl
theorem upperOffBlockVec_sub (A B : Mat n k) : upperOffBlockVec e (A - B) = upperOffBlockVec e A - upperOffBlockVec e B := rfl
theorem upperOffBlockVec_smul (c : k) (A : Mat n k) : upperOffBlockVec e (c • A) = c • upperOffBlockVec e A := rfl
theorem lowerOffBlockVec_add (A B : Mat n k) : lowerOffBlockVec e (A + B) = lowerOffBlockVec e A + lowerOffBlockVec e B := rfl
theorem lowerOffBlockVec_sub (A B : Mat n k) : lowerOffBlockVec e (A - B) = lowerOffBlockVec e A - lowerOffBlockVec e B := rfl
theorem lowerOffBlockVec_smul (c : k) (A : Mat n k) : lowerOffBlockVec e (c • A) = c • lowerOffBlockVec e A := rfl
theorem eq_of_upperOffBlockVec_eq {A B : Mat n k} (hA : IsUpperOffBlock e A) (hB : IsUpperOffBlock e B) (h : upperOffBlockVec e A = upperOffBlockVec e B) : A = B := by
  rw [← upperOffBlockMat_upperOffBlockVec hA, ← upperOffBlockMat_upperOffBlockVec hB, h]
theorem eq_of_lowerOffBlockVec_eq {A B : Mat n k} (hA : IsLowerOffBlock e A) (hB : IsLowerOffBlock e B) (h : lowerOffBlockVec e A = lowerOffBlockVec e B) : A = B := by
  rw [← lowerOffBlockMat_lowerOffBlockVec hA, ← lowerOffBlockMat_lowerOffBlockVec hB, h]

theorem eq_sum_single_P {Y : Mat n k} (hY : IsUpperOffBlock e Y) :
    Y = ∑ r : OffBlockIndexPair n e, upperOffBlockVec e Y r • Matrix.single r.1.1 r.1.2 (1 : k) := by
  ext i l
  rw [Matrix.sum_apply]
  by_cases h : i.1 ≤ e ∧ e < l.1
  · rw [Finset.sum_eq_single ⟨(i, l), h⟩ (fun r _ hr => ?_) (by simp)]
    · simp [upperOffBlockVec]
    · simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [if_neg (fun h' => hr (Subtype.ext (Prod.ext h'.1 h'.2)))]; ring
  · rw [hY i l h]; symm
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [if_neg (fun h' => h (by rw [← h'.1, ← h'.2]; exact r.2))]; ring
theorem eq_sum_single_M {Y : Mat n k} (hY : IsLowerOffBlock e Y) :
    Y = ∑ r : OffBlockIndexPair n e, lowerOffBlockVec e Y r • Matrix.single r.1.2 r.1.1 (1 : k) := by
  ext i l
  rw [Matrix.sum_apply]
  by_cases h : l.1 ≤ e ∧ e < i.1
  · rw [Finset.sum_eq_single ⟨(l, i), h⟩ (fun r _ hr => ?_) (by simp)]
    · simp [lowerOffBlockVec]
    · simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [if_neg (fun h' => hr (Subtype.ext (Prod.ext h'.2 h'.1)))]; ring
  · rw [hY i l (by omega)]; symm
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [if_neg (fun h' => h (by rw [← h'.1, ← h'.2]; exact r.2))]; ring

theorem no_relation (d : Fin (n + 1) → k) (hd0 : ∀ i, d i ≠ 0)
    (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, d i ^ a i ≠ ∏ i, d i ^ b i)
    (α : OffBlockIndexPair n e →₀ ℕ) (h : ∏ r : OffBlockIndexPair n e, (d r.1.1 / d r.1.2) ^ α r = 1) : α = 0 := by
  classical
  let a : Fin (n + 1) → ℕ := fun i => ∑ r : OffBlockIndexPair n e with r.1.1 = i, α r
  let b : Fin (n + 1) → ℕ := fun l => ∑ r : OffBlockIndexPair n e with r.1.2 = l, α r
  have ha : ∏ r : OffBlockIndexPair n e, d r.1.1 ^ α r = ∏ i, d i ^ a i := by
    rw [← Finset.prod_fiberwise Finset.univ (fun r : OffBlockIndexPair n e => r.1.1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    calc _ = ∏ r : OffBlockIndexPair n e with r.1.1 = i, d i ^ α r :=
          Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]
      _ = d i ^ a i := Finset.prod_pow_eq_pow_sum _ _ _
  have hb : ∏ r : OffBlockIndexPair n e, d r.1.2 ^ α r = ∏ l, d l ^ b l := by
    rw [← Finset.prod_fiberwise Finset.univ (fun r : OffBlockIndexPair n e => r.1.2)]
    refine Finset.prod_congr rfl fun i _ => ?_
    calc _ = ∏ r : OffBlockIndexPair n e with r.1.2 = i, d i ^ α r :=
          Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]
      _ = d i ^ b i := Finset.prod_pow_eq_pow_sum _ _ _
  have hab : a = b := by
    by_contra hne
    apply hind a b hne
    rw [← ha, ← hb]
    have hden : ∏ r : OffBlockIndexPair n e, d r.1.2 ^ α r ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hd0 _)
    simp only [div_pow, Finset.prod_div_distrib] at h
    exact (div_eq_one_iff_eq hden).1 h
  ext r
  have h1 : a r.1.1 = b r.1.1 := congrFun hab _
  have hb0 : b r.1.1 = 0 := Finset.sum_eq_zero fun s hs => by
    have := (Finset.mem_filter.1 hs).2; have := s.2; have := r.2; omega
  have hle : α r ≤ a r.1.1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
