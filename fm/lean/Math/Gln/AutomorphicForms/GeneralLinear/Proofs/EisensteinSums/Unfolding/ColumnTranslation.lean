import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.Unfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.IntegrationOrder

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellUnfolding₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_uni uni_val uni_add blk_add cm col_val)
open GeneralLinearForms.Proofs₂.UnfoldingIntegrationOrder (cornerBlockEmbed_mul cornerBlockEmbed_one)

section
variable {R : Type} [CommRing R] {i l : ℕ}

def shE {J : Type} (B : J → Prop) (E : (J → R) → J → R) (h0 : ∀ X q, B q → E X q = 0) (h1 : ∀ X X', (∀ q, B q → X q = X' q) → E X = E X') : (J → R) ≃ (J → R) where
  toFun X := E X + X
  invFun Y := Y - E Y
  left_inv X := by
    have : E (E X + X) = E X := h1 _ _ fun q hq => by simp [h0 X q hq]
    simp only [this]; abel
  right_inv Y := by
    have : E (Y - E Y) = E Y := h1 _ _ fun q hq => by simp [h0 Y q hq]
    simp only [this]; abel

theorem eU0 {p : ℕ} (hp : p ≤ i + l) (x : Fin p → R) (X : Blk (i + l) l → R) (q : Blk (i + l) l) (hq : q.1.2.val ≠ p) : (eU p (sh hp X x) : Blk (i + l) l → R) q = 0 := by
  simp [eU, hq]
theorem eU1 {p : ℕ} (hp : p ≤ i + l) (x : Fin p → R) (X X' : Blk (i + l) l → R) (hX : ∀ q : Blk (i + l) l, q.1.2.val ≠ p → X q = X' q) :
    (eU p (sh hp X x) : Blk (i + l) l → R) = eU p (sh hp X' x) := by
  funext q
  unfold eU
  split_ifs with hq
  · unfold sh
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [blk, of_apply]
    split_ifs with h2
    · exact hX _ (by have := s.2; simp; omega)
    · rfl
  · rfl

def BlockRowShift (j : ℕ) (hj : j < i + l) (y : Fin j → R) (X : Blk (i + l) l → R) : Blk (i + l) l → R :=
  fun q => if h : q.1.1.val < j then - (y ⟨q.1.1.val, h⟩ * blk X ⟨j, hj⟩ q.1.2) else 0
theorem blockRowShift_eq_zero {j : ℕ} (hj : j < i + l) (y : Fin j → R) (X : Blk (i + l) l → R) (q : Blk (i + l) l) (hq : ¬ q.1.1.val < j) : BlockRowShift j hj y X q = 0 := by simp [BlockRowShift, hq]
theorem blockRowShift_congr {j : ℕ} (hj : j < i + l) (y : Fin j → R) (X X' : Blk (i + l) l → R) (hX : ∀ q : Blk (i + l) l, ¬ q.1.1.val < j → X q = X' q) : BlockRowShift j hj y X = BlockRowShift j hj y X' := by
  funext q
  unfold BlockRowShift
  split_ifs with hq
  · congr 2
    simp only [blk, of_apply]
    split_ifs with h2
    · exact hX _ (by simp)
    · rfl
  · rfl
theorem row_id {j : ℕ} (hjl : j < l) (hj : j < i + l) (y : Fin j → R) (X : Blk (i + l) l → R) :
    (uni X * RankinSelbergDefinitions.col j y : GL (Fin (i + l)) R) = RankinSelbergDefinitions.col j y * uni (BlockRowShift j hj y X + X) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, uni_val, uni_val, col_val, blk_add]
  have e1 : blk X * cm (i + l) j y = 0 := by
    ext r s
    rw [mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [cm, blk, of_apply]
    by_cases h1 : t.val < j ∧ s.val = j
    · have : ¬ (r.val < l ∧ l ≤ t.val) := fun e => by omega
      simp [this]
    · simp [h1]
  have e2 : cm (i + l) j y * blk X = - blk (BlockRowShift j hj y X) := by
    ext r s
    rw [mul_apply, Matrix.neg_apply, Finset.sum_eq_single (⟨j, hj⟩ : Fin (i + l))]
    · simp only [cm, blk, of_apply, BlockRowShift]
      by_cases h1 : r.val < j
      · by_cases h2 : l ≤ s.val
        · have h3 : r.val < l ∧ l ≤ s.val := ⟨by omega, h2⟩
          simp [h1, h2, h3, hjl]
        · have h3 : ¬ (r.val < l ∧ l ≤ s.val) := fun e => h2 e.2
          have h4 : ¬ (j < l ∧ l ≤ s.val) := fun e => h2 e.2
          simp [h3, h4]
      · by_cases h3 : r.val < l ∧ l ≤ s.val
        · simp [h1, h3]
        · simp [h1, h3]
    · intro t _ ht
      have : ¬ (r.val < j ∧ t.val = j) := fun e => ht (Fin.ext e.2)
      simp [cm, this]
    · simp
  have e3 : cm (i + l) j y * blk (BlockRowShift j hj y X) = 0 := by
    ext r s
    rw [mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [cm, blk, of_apply, BlockRowShift]
    by_cases h1 : r.val < j ∧ t.val = j
    · have : ¬ t.val < j := by omega
      by_cases h3 : t.val < l ∧ l ≤ s.val <;> simp [this, h3]
    · simp [h1]
  simp only [add_mul, mul_add, one_mul, mul_one, e1, e2, e3, add_zero]; abel
theorem uni_zero {n j : ℕ} : (uni (0 : Blk n j → R) : GL (Fin n) R) = 1 := by
  apply Units.ext; rw [uni_val]; ext a b; simp [blk]
theorem lower_eq_embed_natAdd {j : ℕ} (x : Fin (l + j) → R) : lo l x = eL l fun t => x (Fin.natAdd l t) := by
  funext r
  unfold lo eL
  split_ifs with h1
  · congr 1; apply Fin.ext; simp; omega
  · rfl
theorem blockWeyl_unipotent_mul_col_of_le (hw : WeylConjugateBlockSwap) (hu : UnipotentColumnIdentities) {j : ℕ} (hj : j < i) (x : Fin (l + j) → R) : ∃ (a : GL (Fin i) R) (ξ₂ : Blk (i + l) l → R), ∀ ξ : Blk (i + l) l → R,
    (wb i l * uni ξ * RankinSelbergDefinitions.col (l + j) x : GL (Fin (i + l)) R) = bl a 1 * (wb i l * uni (ξ₂ + (eU (l + j) (sh (by omega) ξ x) + ξ))) := by
  have hp : l + j ≤ i + l := by omega
  refine ⟨RankinSelbergDefinitions.col j fun t => x (Fin.natAdd l t), eU (l + j) x + eU (l + j) (sh hp (eU (l + j) x) (lo l x)), fun ξ => ?_⟩
  have U1 := hu R i l (l + j) hp ξ x (Nat.le_add_right l j)
  have U2 := hu R i l (l + j) hp (eU (l + j) x) (lo l x) (Nat.le_add_right l j)
  have e : (bl (RankinSelbergDefinitions.col j fun t => x (Fin.natAdd l t)) 1 * wb i l : GL (Fin (i + l)) R) = wb i l * RankinSelbergDefinitions.col (l + j) (lo l x) := by
    rw [lower_eq_embed_natAdd, ← (hw R i l).2 j _ hj]; unfold nuA; group
  rw [mul_assoc, U1.1, U1.2.1, U2.1, ← mul_assoc (bl _ _), e, uni_add _ (_ + ξ), add_comm _ ξ]
  simp only [mul_assoc]
theorem blockWeyl_unipotent_mul_col_of_lt (hm : St_mat) (hw : WeylConjugateBlockSwap) {j : ℕ} (hj : j < l) (x : Fin j → R) : ∃ d : GL (Fin l) R, ∀ ξ : Blk (i + l) l → R,
    (wb i l * uni ξ * RankinSelbergDefinitions.col j x : GL (Fin (i + l)) R) = bl 1 d * (wb i l * uni (BlockRowShift j (by omega) x ξ + ξ)) := by
  refine ⟨RankinSelbergDefinitions.col j x, fun ξ => ?_⟩
  have e : (bl 1 (RankinSelbergDefinitions.col j x) * wb i l : GL (Fin (i + l)) R) = wb i l * RankinSelbergDefinitions.col j x := by
    have h1 := (hw R i l).1 1 (RankinSelbergDefinitions.col j x)
    rw [cornerBlockEmbed_one, one_mul, ((hm R (i + l)).reductionTheoryField1.2 j l hj.le (Nat.le_add_left l i)).2 hj x] at h1
    rw [← h1]; group
  rw [mul_assoc, row_id hj (by omega), ← mul_assoc (bl _ _), e]
  simp only [mul_assoc]
end

end GeneralLinearForms.Proofs₂.BigCellUnfolding₂
