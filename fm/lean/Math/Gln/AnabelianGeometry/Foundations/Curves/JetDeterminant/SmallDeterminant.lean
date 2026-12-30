import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DeterminantValuation
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem valuation_algebraMap_const_le_one₂ (P : HPlace k K₁) (b : k) : P.1.valuation (algebraMap k K₁ b) ≤ 1 :=
  (P.1.valuation_le_one_iff _).2 (P.2.1 b)

theorem valuation_algebraMap_const_le_one_base (w : HPlace k F) (b : k) : w.1.valuation (algebraMap k F b) ≤ 1 :=
  (w.1.valuation_le_one_iff _).2 (w.2.1 b)

theorem prod_zpow_eq_zpow_sum₈ {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (ha : a ≠ 0)
    (s : Finset ι) (f : ι → ℤ) : ∏ c ∈ s, a ^ (f c) = a ^ (∑ c ∈ s, f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

theorem exists_ne_zero_comb_of_valuation_det_lt [IsAlgClosed k] (hRes : ResidueMatrixKernelVector) (hK : IsFunField k K₁) {N q : ℕ}
    (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁) (ws : Fin N → HPlace k F)
    (hw : ∀ j, VBelow (z j) P (ws j)) (πs : Fin N → F) (hπ : ∀ j, IsUnif (ws j) (πs j))
    (T : K₁) (hT : IsUnif P T) (e : Fin N → ℤ)
    (he : ∀ j, P.1.valuation (z j (πs j)) = P.1.valuation T ^ (e j)) (m : Fin N → ℤ)
    (x : Fin N × Fin q → Fin N × Fin q → F)
    (hx : ∀ i (c : Fin N × Fin q), (ws c.1).1.valuation (x i c) ≤ (ws c.1).1.valuation (πs c.1) ^ (-(m c.1)))
    (hdet : P.1.valuation (Matrix.det (fun i (c : Fin N × Fin q) => z c.1 (x i c))) <
      P.1.valuation T ^ (∑ j, (q : ℤ) * (e j * (-(m j))))) :
    ∃ b : Fin N × Fin q → k, b ≠ 0 ∧ ∀ c : Fin N × Fin q,
      (ws c.1).1.valuation (∑ i, algebraMap k F (b i) * x i c) ≤
        (ws c.1).1.valuation (πs c.1) ^ (-(m c.1) + 1) := by
  set M : Matrix (Fin N × Fin q) (Fin N × Fin q) K₁ := fun i c => z c.1 (x i c)
  set d : Fin N × Fin q → K₁ := fun c => z c.1 (πs c.1 ^ (m c.1))
  set M' := M * Matrix.diagonal d
  have hvT : P.1.valuation T ≠ 0 := Voc_unif_ne_zero P hT
  have hM' : ∀ i c, M' i c = z c.1 (x i c * πs c.1 ^ (m c.1)) := by
    intro i c
    simp only [M']
    rw [Matrix.mul_diagonal]
    simp only [M, d, map_mul]
  have hy1 : ∀ i (c : Fin N × Fin q), (ws c.1).1.valuation (x i c * πs c.1 ^ (m c.1)) ≤ 1 := by
    intro i c
    have hv : (ws c.1).1.valuation (πs c.1) ≠ 0 := Voc_unif_ne_zero _ (hπ c.1)
    rw [map_mul, map_zpow₀]
    calc _ ≤ (ws c.1).1.valuation (πs c.1) ^ (-(m c.1)) * (ws c.1).1.valuation (πs c.1) ^ (m c.1) := by
          gcongr
          exact hx i c
      _ = 1 := by rw [← zpow_add₀ hv, neg_add_cancel, zpow_zero]
  have hle : ∀ i c, P.1.valuation (M' i c) ≤ 1 := by
    intro i c
    rw [hM']
    have := VDetMat_pull_le (z c.1) (hw c.1) (hπ c.1) (e c.1) (he c.1) _ 0 (by rw [zpow_zero]; exact hy1 i c)
    simpa using this
  have hdd : P.1.valuation (∏ c, d c) = P.1.valuation T ^ (∑ j, (q : ℤ) * (e j * m j)) := by
    rw [map_prod]
    have : ∀ c : Fin N × Fin q, P.1.valuation (d c) = P.1.valuation T ^ (e c.1 * m c.1) := by
      intro c
      simp only [d]
      rw [map_zpow₀, map_zpow₀, he c.1, ← zpow_mul]
    rw [Finset.prod_congr rfl (fun c _ => this c), prod_zpow_eq_zpow_sum₈ hvT]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Finset.sum_const, Finset.card_univ]
  have hdet' : P.1.valuation M'.det < 1 := by
    simp only [M']
    rw [Matrix.det_mul, Matrix.det_diagonal, map_mul, hdd]
    have hpos : (0 : _) < P.1.valuation T ^ (∑ j, (q : ℤ) * (e j * m j)) := zpow_pos (zero_lt_iff.2 hvT) _
    calc _ < P.1.valuation T ^ (∑ j, (q : ℤ) * (e j * (-(m j)))) * P.1.valuation T ^ (∑ j, (q : ℤ) * (e j * m j)) :=
          mul_lt_mul_of_pos_right hdet hpos
      _ = 1 := by
          rw [← zpow_add₀ hvT, ← Finset.sum_add_distrib]
          simp
  obtain ⟨b, hb0, hb⟩ := hRes k K₁ hK P _ M' hle hdet'
  refine ⟨b, hb0, fun c => ?_⟩
  have hc := hb c
  have hsum : ∑ i, algebraMap k K₁ (b i) * M' i c =
      z c.1 ((∑ i, algebraMap k F (b i) * x i c) * πs c.1 ^ (m c.1)) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hM', map_mul, AlgHom.commutes, mul_assoc]
  rw [hsum] at hc
  have hyle : (ws c.1).1.valuation ((∑ i, algebraMap k F (b i) * x i c) * πs c.1 ^ (m c.1)) ≤ 1 := by
    rw [Finset.sum_mul]
    refine Valuation.map_sum_le _ (fun i _ => ?_)
    rw [mul_assoc, map_mul]
    exact mul_le_one' (valuation_algebraMap_const_le_one_base _ _) (hy1 i c)
  have hlt := VDetMat_pull_lt (z c.1) (hw c.1) _ hyle hc
  have h2 := (hπ c.1).2 _ hlt
  have hv : (ws c.1).1.valuation (πs c.1) ≠ 0 := Voc_unif_ne_zero _ (hπ c.1)
  rw [map_mul, map_zpow₀] at h2
  calc _ = (ws c.1).1.valuation (∑ i, algebraMap k F (b i) * x i c) *
        (ws c.1).1.valuation (πs c.1) ^ (m c.1) * (ws c.1).1.valuation (πs c.1) ^ (-(m c.1)) := by
        rw [mul_assoc, ← zpow_add₀ hv, add_neg_cancel, zpow_zero, mul_one]
    _ ≤ (ws c.1).1.valuation (πs c.1) * (ws c.1).1.valuation (πs c.1) ^ (-(m c.1)) := by gcongr
    _ = _ := by rw [← zpow_one_add₀ hv]; ring_nf

end G
end PadicSections
