import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionChange.SectionEntries
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

def singleRowMatrix₂ {K : Type} [Field K] (n ℓ : ℕ) (v : ℕ → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i c => if (i : ℕ) = ℓ then v c else 0

theorem one_add_singleRowMatrix_mul_apply {K : Type} [Field K] (n ℓ : ℕ) (v : ℕ → K) (A : Matrix (Fin n) (Fin n) K) (i c : Fin n) :
    ((1 + singleRowMatrix₂ n ℓ v) * A) i c = A i c + if (i : ℕ) = ℓ then ∑ b : Fin n, v b * A b c else 0 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  simp only [singleRowMatrix₂, Matrix.of_apply]
  split_ifs <;> simp

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)
variable (q : W6 Q.x.K n r j) (ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K)) (x : PP r Q.x.K)

include hr hj in
theorem F2 : Q.factoredUnipotentSection n r (j - 1) (Tm Q hr hj (x, (q, ζ))).2.1 (Tm Q hr hj (x, (q, ζ))).2.2.1
      (Tm Q hr hj (x, (q, ζ))).2.2.2.1.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.1.2 * lowerUnipotentRow n r j x.1 =
    (1 + singleRowMatrix₂ n (j - 1) (mt1 (2 * Q.dv) x (a0 Q (q, ζ)))) * (Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 * upperUnipotentColumn n r j ζ.1) := by
  ext i c
  rw [one_add_singleRowMatrix_mul_apply, h1_apply Q hr hj q ζ x, core1 hr hj _ _ _ i c c.isLt, g1_apply Q hr q ζ]
  simp only [g1_apply Q hr q ζ]

include hr hj in
theorem F1 : Q.factoredUnipotentSection n r (j - 1) 0 0 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.2 * lowerUnipotentRow n r j x.2 =
    (1 + singleRowMatrix₂ n (j - 1) (mt2 (2 * Q.dv) x (a0 Q (q, ζ)))) * (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 * upperUnipotentColumn n r j ζ.2) := by
  ext i c
  rw [one_add_singleRowMatrix_mul_apply, h2_apply Q hr hj q ζ x, core2 hr hj _ _ _ i c c.isLt, g2_apply Q hr q ζ]
  simp only [g2_apply Q hr q ζ]

include hr hj in
theorem secondRowCoefficient_eq_first_add (hn : 2 * r < n) (tw : Q.x.K) (htw : tw ≠ 0) (a : FlatSectionIndex n r j → Q.x.K) (c : ℕ) :
    mt2 tw x a c = mt1 tw x a c + (if c < r then tw * mt1 tw x a (n - r + c) else 0) := by
  unfold mt1 mt2
  by_cases hc : c < r
  · rw [if_pos hc, if_pos hc, if_pos hc, if_neg (by omega), if_pos (by omega)]
    unfold mm
    rw [if_neg (by omega), show n - r + c - (n - r) = c by omega]
    field_simp
    ring
  · rw [if_neg hc, if_neg hc, if_neg hc, add_zero]

theorem mul_one_add_singleRowMatrix_apply₂ (A : Matrix (Fin n) (Fin n) Q.x.K) (ℓ : ℕ) (hℓ : ℓ < n) (v : ℕ → Q.x.K) (i c : Fin n) :
    (A * (1 + singleRowMatrix₂ n ℓ v)) i c = A i c + A i ⟨ℓ, hℓ⟩ * v c := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  simp only [singleRowMatrix₂, Matrix.of_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨ℓ, hℓ⟩ (fun b _ hb => if_neg fun h => hb (Fin.ext h)) (by simp)]
  simp

include hr hj in
theorem sum_mul_orbitPoint_eq (hn : 2 * r < n) (v : ℕ → Q.x.K) (c : Fin n) :
    ∑ b : Fin n, v b * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) b c = v c + (if (c : ℕ) < r then 2 * Q.dv * v (n - r + c) else 0) := by
  simp only [sX_eJS_apply Q n r (j - 1) (by omega) hn, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n - r + c, by omega⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.2)) (by simp)]
    simp [h]
    ring
  · exact Finset.sum_eq_zero fun b _ => if_neg fun h' => h h'.1

include hr hj in
theorem F3 (hn : 2 * r < n) (a : FlatSectionIndex n r j → Q.x.K) :
    Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) * (1 + singleRowMatrix₂ n (j - 1) (mt2 (2 * Q.dv) x a)) =
      (1 + singleRowMatrix₂ n (j - 1) (mt1 (2 * Q.dv) x a)) * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) := by
  ext i c
  have hsj : Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) i ⟨j - 1, by omega⟩ = if (i : ℕ) = j - 1 then 1 else 0 := by
    rw [sX_eJS_apply Q n r (j - 1) (by omega) hn]
    simp only [Fin.ext_iff]
    rw [if_neg (show ¬ (j - 1 < r ∧ (i : ℕ) = n - r + (j - 1)) by omega), add_zero]
  rw [mul_one_add_singleRowMatrix_apply₂ Q _ (j - 1) (by omega), one_add_singleRowMatrix_mul_apply, hsj, sum_mul_orbitPoint_eq Q hr hj hn,
    secondRowCoefficient_eq_first_add Q hr hj x hn _ (ArtinGaloisProofs.a5x_xs2.tw_ne Q)]
  split_ifs <;> ring

theorem singleRowMatrix_mul_self (ℓ : ℕ) (v : ℕ → Q.x.K) (hv : v ℓ = 0) :
    (singleRowMatrix₂ n ℓ v * singleRowMatrix₂ n ℓ v : Matrix (Fin n) (Fin n) Q.x.K) = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro e _
  simp only [singleRowMatrix₂, Matrix.of_apply]
  split_ifs with h1 h2 <;> simp_all

theorem F4 (ℓ : ℕ) (v : ℕ → Q.x.K) (hv : v ℓ = 0) :
    ((1 - singleRowMatrix₂ n ℓ v) * (1 + singleRowMatrix₂ n ℓ v) : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, singleRowMatrix_mul_self Q ℓ v hv]
  abel

end ArtinGaloisProofs.TriangularShearMeasure
