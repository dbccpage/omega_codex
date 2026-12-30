import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.GeometryOfNumbers.SmallKernel
import Gln.ForMathlib.LinearAlgebra.PositiveForm.IntegralVectors
import Gln.ForMathlib.LinearAlgebra.SmallEntries.Product

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Q Q' : Matrix ι ι ℝ} {C C' : ℝ} {σ : GrowthScale}
    {s : ℕ}
  {R : Matrix κ κ ℝ}

theorem PosSemidef.dotProduct_mulVec_sum_smul_le (hQ : Q.PosSemidef) {m : ℕ} {v : Fin m → ι → ℝ}
    {t : Fin m → ℝ} {b T : ℝ} (short : ∀ k, v k ⬝ᵥ Q *ᵥ v k ≤ b) (ht : ∀ k, |t k| ≤ T) :
    (∑ k, t k • v k) ⬝ᵥ Q *ᵥ ∑ k, t k • v k ≤ (m * T) ^ 2 * b := by
  let G := (of v)ᵀᵀ * Q * (of v)ᵀ
  have gram : G.PosSemidef := hQ.conjTranspose_mul_mul_same _
  have entry_le : ∀ k l, |G k l| ≤ b :=
    gram.abs_apply_le fun k => (dotProduct_mulVec ..).ge.trans (short k)
  calc _ = t ⬝ᵥ G *ᵥ t := by
        simp only [G, dotProduct_transpose_mul_mul_mulVec, mulVec_transpose, vecMul_eq_sum]
        rfl
    _ ≤ (m * T) ^ 2 * b := by simpa using dotProduct_mulVec_self_le entry_le ht

def cell (Q : Matrix ι ι ℝ) (c : ℝ) : Set (ι → ℝ) :=
  {v | ∀ m : ι → ℤ, v ⬝ᵥ Q *ᵥ (↑) ∘ m ≤ c * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)}

theorem mulVec_mem_cell {A : Matrix ι κ ℝ} {B : Matrix κ ι ℤ}
    (adjoint : Aᵀ * Q = R * B.map ((↑) : ℤ → ℝ)) {T : ℝ}
    (bounded : ∀ v, B.map (↑) *ᵥ v ⬝ᵥ R *ᵥ B.map (↑) *ᵥ v ≤ T * (v ⬝ᵥ Q *ᵥ v)) {w}
    (hw : w ∈ R.cell C) (hC : 0 ≤ C) : A *ᵥ w ∈ Q.cell (C * T) := fun m => calc
  _ = w ⬝ᵥ R *ᵥ (↑) ∘ (B *ᵥ m) := by
    rw [intCast_comp_mulVec, mulVec_mulVec, ← adjoint, ← mulVec_mulVec, dotProduct_mulVec w,
      vecMul_transpose]
  _ ≤ _ := by grw [hw _, intCast_comp_mulVec, bounded, mul_assoc]

theorem PosSemidef.dotProduct_mulVec_le_mul_self (hQ : Q.PosSemidef) {r : ℝ} {p v}
    (long : 1 ≤ r * (p ⬝ᵥ Q *ᵥ p)) (hv : r * (v ⬝ᵥ Q *ᵥ v) ≤ C ^ 2) (hC : 0 ≤ C) :
    v ⬝ᵥ Q *ᵥ p ≤ C * (p ⬝ᵥ Q *ᵥ p) := by
  have nonneg (v) : 0 ≤ v ⬝ᵥ Q *ᵥ v := hQ.dotProduct_mulVec_nonneg v
  set M := p ⬝ᵥ Q *ᵥ p
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (nonneg _))
  calc _ ≤ v ⬝ᵥ Q *ᵥ v * M := hQ.dotProduct_mulVec_sq_le ..
    _ ≤ v ⬝ᵥ Q *ᵥ v * M * (r * M) := le_mul_of_one_le_right (mul_nonneg (nonneg _) (nonneg _)) long
    _ ≤ (C * M) ^ 2 := by linear_combination M ^ 2 * hv

theorem PosSemidef.mem_cell (hQ : Q.PosSemidef) {r : ℝ}
    (long : ∀ m : ι → ℤ, m ≠ 0 → 1 ≤ r * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)) {v}
    (hv : r * (v ⬝ᵥ Q *ᵥ v) ≤ C ^ 2) (hC : 0 ≤ C) : v ∈ Q.cell C := fun m => by
  obtain rfl | ne := eq_or_ne m 0
  · simp
  · exact hQ.dotProduct_mulVec_le_mul_self (long m ne) hv hC

theorem mem_cell_gramCols [DecidableEq ι] {P : GL ι ℤ} {v} :
    v ∈ (Q.gramCols P.1).cell C ↔ P.1.map (↑) *ᵥ v ∈ Q.cell C := by
  refine Iff.trans ?_ (mulVec_surjective_iff_isUnit.2 P.isUnit).forall.symm
  simp only [cell, gramCols, dotProduct_transpose_mul_mul_mulVec, intCast_comp_mulVec]
  rfl

structure IsWeaklyReduced (C : ℝ) (Q : Matrix ι ι ℝ) : Prop where
  posSemidef : Q.PosSemidef
  abs_le : ∀ (m : ι → ℤ) i, |(Q *ᵥ (↑) ∘ m) i| ≤ C * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)

theorem PosSemidef.isWeaklyReduced [DecidableEq ι] (hQ : Q.PosSemidef)
    (mem : ∀ i, Pi.single i 1 ∈ Q.cell C) : Q.IsWeaklyReduced C :=
  ⟨hQ, fun m i => abs_le'.2 ⟨by simpa using mem i m, by
    simpa [show (↑) ∘ (-m) = -((↑) ∘ m : ι → ℝ) by simp [funext_iff], mulVec_neg] using mem i (-m)⟩⟩

namespace IsWeaklyReduced

theorem mono (hQ : Q.IsWeaklyReduced C) (le : C ≤ C') : Q.IsWeaklyReduced C' where
  posSemidef := hQ.posSemidef
  abs_le m i := (hQ.abs_le m i).trans
    (mul_le_mul_of_nonneg_right le (hQ.posSemidef.dotProduct_mulVec_nonneg _))

theorem add (hQ : Q.IsWeaklyReduced C) (hQ' : Q'.IsWeaklyReduced C) :
    (Q + Q').IsWeaklyReduced C where
  posSemidef := hQ.posSemidef.add hQ'.posSemidef
  abs_le m i := by
    grw [add_mulVec, Pi.add_apply, abs_add_le, hQ.abs_le, hQ'.abs_le, dotProduct_add, mul_add]

theorem smul (hQ : Q.IsWeaklyReduced C) {c : ℝ} (hc : 0 ≤ c) : (c • Q).IsWeaklyReduced C where
  posSemidef := hQ.posSemidef.smul hc
  abs_le m i := by
    grw [smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, hQ.abs_le,
      dotProduct_smul, smul_eq_mul, mul_left_comm]

theorem abs_dotProduct_le (hQ : Q.IsWeaklyReduced C) {v : ι → ℝ} {a : ℝ} (hv : ∑ i, |v i| ≤ a)
    (m : ι → ℤ) : |v ⬝ᵥ Q *ᵥ (↑) ∘ m| ≤ a * C * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m) := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · simp
  have nonneg := (abs_nonneg _).trans (hQ.abs_le m i)
  grw [mul_assoc, ← hv, dotProduct, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  gcongr with i
  grw [abs_mul, hQ.abs_le]

theorem gramCols (hQ : Q.IsWeaklyReduced C) {A : Matrix ι κ ℤ} {a : ℝ}
    (col_le : ∀ j, ∑ i, |(A i j : ℝ)| ≤ a) : (Q.gramCols A).IsWeaklyReduced (a * C) where
  posSemidef := hQ.posSemidef.conjTranspose_mul_mul_same _
  abs_le m j := by
    rw [Matrix.gramCols, dotProduct_transpose_mul_mul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      ← intCast_comp_mulVec]
    exact hQ.abs_dotProduct_le (col_le j) _

theorem submatrix (hQ : Q.IsWeaklyReduced C) (e : κ → ι) : (Q.submatrix e e).IsWeaklyReduced C := by
  classical
  have eq : Q.gramCols ((1 : Matrix ι ι ℤ).submatrix id e) = Q.submatrix e e :=
    Matrix.ext (by simp [Matrix.gramCols, Matrix.mul_apply, Matrix.one_apply])
  rw [← eq, ← one_mul C]
  exact hQ.gramCols (by simp [Matrix.one_apply, apply_ite abs])

theorem fromBlocks_zero (hQ : Q.IsWeaklyReduced C) (hR : R.IsWeaklyReduced C) :
    (fromBlocks Q 0 0 R).IsWeaklyReduced C := by
  classical
  have eq : Q.gramCols (fromCols 1 0) + R.gramCols (fromCols 0 1) = fromBlocks Q 0 0 R := by
    ext (i | i) (j | j) <;> simp [Matrix.gramCols, Matrix.mul_apply, Matrix.one_apply]
  rw [← eq, ← one_mul C]
  refine (hQ.gramCols ?_).add (hR.gramCols ?_) <;> simp [Matrix.one_apply, apply_ite abs]

theorem diagonal [DecidableEq ι] {d : ι → ℝ} (nonneg : ∀ i, 0 ≤ d i) :
    (diagonal d).IsWeaklyReduced 1 := by
  refine ⟨.diagonal nonneg, fun m i => ?_⟩
  simp only [dotProduct, mulVec_diagonal, mul_left_comm _ (d _), ← sq, one_mul, abs_mul]
  grw [← Finset.single_le_sum (fun j _ => by positivity [nonneg j]) (Finset.mem_univ i),
    abs_of_nonneg (nonneg i), Function.comp_apply, Int.abs_cast_le_sq]
  exact nonneg i

variable [DecidableEq ι] {P : GL ι ℤ}

theorem transpose_mul_mul (hQ : Q.IsWeaklyReduced C) (posDef : Q.PosDef) (one_le : 1 ≤ C)
    {r : ι → ℕ} (block : ∀ i j, r i ≠ r j → Q i j = 0)
    (gap : ∀ i j, r j < r i → Q i i * Q⁻¹ j j ≤ 1) {g : Matrix ι ι ℝ}
    (unipotent : ∀ i j, r i ≤ r j → g i j = (1 : Matrix ι ι ℝ) i j) {a : ℝ}
    (entry_le : ∀ i j, |g i j| ≤ a) : (gᵀ * Q * g).IsWeaklyReduced (Fintype.card ι * a * C) := by
  refine ⟨hQ.posSemidef.conjTranspose_mul_mul_same g, fun m j => ?_⟩
  obtain rfl | nonzero := eq_or_ne m 0
  · simp
  rw [dotProduct_transpose_mul_mul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  set v := g *ᵥ (↑) ∘ m
  set N := v ⬝ᵥ Q *ᵥ v
  have nonneg : 0 ≤ N := hQ.posSemidef.dotProduct_mulVec_nonneg v
  suffices entry : ∀ i, |(Q *ᵥ v) i| ≤ C * N from
    (abs_dotProduct_le_card_mul (entry_le · j) entry).trans_eq (by ring)
  obtain ⟨k, least : MinimalFor (m · ≠ 0) r k⟩ :=
    exists_minimalFor_of_wellFoundedLT _ r (Function.ne_iff.1 nonzero)
  have same {i} (le : r i ≤ r k) : v i = m i := calc
    ∑ l, g i l * m l = ∑ l, (1 : Matrix ι ι ℝ) i l * m l :=
      Finset.sum_congr rfl fun l _ => by
        by_cases zero : m l = 0
        · simp [zero]
        · rw [unipotent i l (le.trans (least.le zero))]
    _ = m i := by simp [Matrix.one_apply]
  intro i
  obtain le | lt := le_or_gt (r i) (r k)
  ·
    let u (l) := if r l ≤ r k then m l else 0
    set M := (↑) ∘ u ⬝ᵥ Q *ᵥ (↑) ∘ u
    have agree {i} (le : r i ≤ r k) : (Q *ᵥ v) i = (Q *ᵥ (↑) ∘ u) i := by
      refine Finset.sum_congr rfl fun l _ => show Q i l * v l = Q i l * u l from ?_
      by_cases inside : r l ≤ r k
      · simp [u, inside, same inside]
      · simp [block i l (by omega)]
    have pairing : (↑) ∘ u ⬝ᵥ Q *ᵥ v = M :=
      Finset.sum_congr rfl fun l _ => by by_cases inside : r l ≤ r k <;> simp [u, agree, inside]
    have schwarz : M ^ 2 ≤ M * N := by
      simpa only [pairing] using hQ.posSemidef.dotProduct_mulVec_sq_le ((↑) ∘ u) v
    have shorter : M ≤ N := by nlinarith
    grw [agree le, hQ.abs_le u i, ← shorter]
  ·
    have long : 1 ≤ Q⁻¹ k k * N := by
      grw [← posDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec, same le_rfl,
        one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs least.prop
    have diag_le : Q i i ≤ N := calc
      _ ≤ Q i i * (Q⁻¹ k k * N) := le_mul_of_one_le_right posDef.diag_pos.le long
      _ ≤ N := by grw [← mul_assoc, gap i k lt, one_mul]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (Q *ᵥ v) i ^ 2 ≤ Q i i * N := by
          simpa using hQ.posSemidef.dotProduct_mulVec_sq_le (Pi.single i 1) v
      _ ≤ (C * N) ^ 2 := by grw [diag_le, ← one_le, one_mul, sq]

theorem eventually (hQ : Q.IsWeaklyReduced C) (posDef : Q.PosDef) (nonneg : 0 ≤ C) :
    ∀ᶠ Q' in nhds Q, Q'.PosSemidef → Q'.IsWeaklyReduced (4 * C) := by
  have := posDef.isUnit.invertible
  have rows : ∀ᶠ Q' in nhds Q, ∀ i, ∑ j, |(Q' * Q⁻¹) i j| ≤ 2 := Filter.eventually_all.2 fun i =>
    (Continuous.tendsto (by fun_prop) Q).eventually_le_const
      (by simp [Matrix.one_apply, apply_ite abs])
  filter_upwards [rows, posDef.eventually_le_two_mul] with Q' rows le posSemidef
  refine ⟨posSemidef, fun m i => ?_⟩
  set v : ι → ℝ := (↑) ∘ m
  calc |(Q' *ᵥ v) i| = |((Q' * Q⁻¹) *ᵥ Q *ᵥ v) i| := by simp
    _ ≤ 2 * C * (v ⬝ᵥ Q *ᵥ v) := hQ.abs_dotProduct_le (rows i) m
    _ ≤ 4 * C * (v ⬝ᵥ Q' *ᵥ v) := by linear_combination 2 * C * le v

section Cell

variable (hQ : Q.IsWeaklyReduced C) (posDef : Q.PosDef) {N : ℕ} (pos : 0 < N)
  (large : 2 * (Fintype.card ι * C) ≤ N)
include hQ posDef pos large
omit [DecidableEq ι]

theorem norm_le_of_mem_cell {v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ Q.cell c) : ‖v‖ ≤ 2 * N ^ Fintype.card ι * c := by
  by_contra! long
  have v_pos : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) long
  let u := ‖v‖⁻¹ • v
  obtain ⟨q, ⟨q_pos, q_le⟩, close⟩ := Real.exists_forall_abs_mul_sub_round_le u pos
  let m (i) := round (q * u i)
  let w : ι → ℝ := (q : ℝ) • u - (↑) ∘ m
  have w_lt : ‖w‖ < 1 :=
    (pi_norm_lt_iff one_pos).2 fun i => (abs_sub_round _).trans_lt one_half_lt_one
  have m_ne : ((↑) ∘ m : ι → ℝ) ≠ 0 := fun zero => by
    simp [w, u, zero, norm_smul, v_pos.ne', Nat.ne_of_gt q_pos] at w_lt
  set M := (↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m
  have M_pos : 0 < M := posDef.dotProduct_mulVec_pos m_ne
  have error_le : |w ⬝ᵥ Q *ᵥ (↑) ∘ m| ≤ M / 2 :=
    calc _ ≤ Fintype.card ι * (1 / N * (C * M)) := abs_dotProduct_le_card_mul close (hQ.abs_le m)
      _ = 2 * (Fintype.card ι * C) / N * (M / 2) := by ring
      _ ≤ M / 2 := by grw [large, div_self (by positivity), one_mul]
  have main_lt : q * (‖v‖⁻¹ * (v ⬝ᵥ Q *ᵥ (↑) ∘ m)) < M / 2 :=
    calc _ ≤ N ^ Fintype.card ι * (‖v‖⁻¹ * (c * M)) := by
          grw [hv m, q_le, Nat.cast_pow]
      _ = 2 * N ^ Fintype.card ι * c / ‖v‖ * (M / 2) := by ring
      _ < M / 2 := mul_lt_of_lt_one_left (half_pos M_pos) ((div_lt_one v_pos).2 long)
  have split : M = q * (‖v‖⁻¹ * (v ⬝ᵥ Q *ᵥ (↑) ∘ m)) - w ⬝ᵥ Q *ᵥ (↑) ∘ m := by simp [w, u, M]
  linarith [neg_le_of_abs_le error_le]

theorem norm_sq_le_of_no_short_int_vector {r : ℝ} (hr : 0 ≤ r)
    (long : ∀ m : ι → ℤ, m ≠ 0 → 1 ≤ r * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m))
    (v : ι → ℝ) : ‖v‖ ^ 2 ≤ (2 * N ^ Fintype.card ι) ^ 2 * (r * (v ⬝ᵥ Q *ᵥ v)) := by
  obtain ⟨c, hc, c_sq⟩ : ∃ c ≥ 0, c ^ 2 = r * (v ⬝ᵥ Q *ᵥ v) := ⟨_, Real.sqrt_nonneg _,
    Real.sq_sqrt (mul_nonneg hr (hQ.posSemidef.dotProduct_mulVec_nonneg v))⟩
  grw [← c_sq, ← mul_pow,
    hQ.norm_le_of_mem_cell posDef pos large hc (hQ.posSemidef.mem_cell long c_sq.ge hc)]

end Cell

omit [DecidableEq ι]

theorem norm_le_mul (hQ : Q.IsWeaklyReduced (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (posDef : Q.PosDef) {v} (hv : v ∈ Q.cell C) (hC : 0 ≤ C) : ‖v‖ ≤ σ (s + 4) * C :=
  (hQ.norm_le_of_mem_cell posDef (σ.one_le (s + 2)) (by small) hC hv).trans
    (mul_le_mul_of_nonneg_right (by small) hC)

theorem abs_le_of_adjoint (hQ : Q.IsWeaklyReduced (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (posDef : Q.PosDef) (hR : R.IsWeaklyReduced (σ s)) {A : Matrix ι κ ℝ} {B : Matrix κ ι ℤ}
    (adjoint : Aᵀ * Q = R * B.map ((↑) : ℤ → ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (bounded : ∀ v, B.map (↑) *ᵥ v ⬝ᵥ R *ᵥ B.map (↑) *ᵥ v ≤ T * (v ⬝ᵥ Q *ᵥ v)) (i : ι) (j : κ) :
    |A i j| ≤ σ (s + 5) * T := by
  classical
  have cell : A *ᵥ Pi.single j 1 ∈ Q.cell (σ s * T) :=
    mulVec_mem_cell adjoint bounded (fun m => by simpa using le_of_abs_le (hR.abs_le m j)) (by simp)
  calc |A i j| ≤ σ (s + 4) * (σ s * T) := by
        simpa using (norm_le_pi_norm _ i).trans (hQ.norm_le_mul card posDef cell (by positivity))
    _ ≤ σ (s + 5) * T := by grw [← mul_assoc, show (σ (s + 4) * σ s : ℝ) ≤ σ (s + 5) by small]

end IsWeaklyReduced

end Matrix
