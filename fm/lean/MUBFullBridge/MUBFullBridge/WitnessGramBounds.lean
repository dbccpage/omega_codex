import MUBFullBridge.WitnessMatrixBounds
import Mathlib.Analysis.Matrix.Spectrum

namespace MUBFullBridge.WitnessMatrixBounds

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Matrix

/-- The least integer upper bound for the modulus of a Gaussian integer. -/
def modulusCeiling (z : Entry) : Nat :=
  let q := z.1.natAbs^2 + z.2.natAbs^2
  let k := q.sqrt
  if k^2 = q then k else k+1

/-- A weighted row-sum test on all entries of the exact Gram matrix.
The weights may come from the Rust power iteration or any positive proposal. -/
def weightedGramCheck {m n : Nat} (p : Grid m n) (cap : Nat) (weights : Fin n → Nat) : Bool :=
  let G := product (adj p) p
  decide (∀ i, 0 < weights i ∧
    ∑ j, modulusCeiling (G i j) * weights j ≤ cap^2 * weights i)

/-- A separate test for the nearly scaled isometry `P_A`, around `I/6`. -/
def centeredGramCheck {m n : Nat} (s cap : Nat) (p : Grid m n) : Bool :=
  let gram := product (adj p) p
  let d : Grid n n := fun i j => (6*(gram i j).1,6*(gram i j).2)
  let gap := 6*(cap:Int)^2 - (s:Int)^2
  decide (0 ≤ gap ∧ energy (d-diag n ((s:Int)^2)) ≤ gap^2)

noncomputable section

private theorem point_le_modulusCeiling (z : Entry) : ‖point z‖ ≤ modulusCeiling z := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (z.1 : ℝ)*(z.1 : ℝ) + (z.2 : ℝ)*(z.2 : ℝ) ≤ _
  let q := z.1.natAbs^2 + z.2.natAbs^2
  have hq : q ≤ (modulusCeiling z)^2 := by
    change q ≤ (if q.sqrt^2=q then q.sqrt else q.sqrt+1)^2
    split_ifs with h
    · exact h.ge
    · exact le_of_lt (Nat.lt_succ_sqrt' q)
  have ha (t : Int) : (t : ℝ)^2 = (t.natAbs : ℝ)^2 := by
    cases t with
    | ofNat n => simp
    | negSucc n => simp; ring
  rw [← sq, ← sq, ha z.1, ha z.2]
  exact_mod_cast hq

private theorem weighted_eigenvalue {n : Nat} [NeZero n]
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (b : ℝ)
    (rows : ∀ i, ∑ j, ‖G i j‖ * w j ≤ b * w i) (k : Fin n) :
    ‖(hG.eigenvalues k : ℂ)‖ ≤ b := by
  let v : Fin n → ℂ := ⇑(hG.eigenvectorBasis k)
  have hv : ∃ j, v j ≠ 0 := by
    by_contra! hz
    have zero : hG.eigenvectorBasis k = 0 := by ext i; exact hz i
    exact hG.eigenvectorBasis.orthonormal.ne_zero k zero
  let ratio (i : Fin n) := ‖v i‖ / w i
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  have hbound (j : Fin n) : ‖v j‖ ≤ ratio i * w j :=
    (div_le_iff₀ (hw j)).mp (hmax j (Finset.mem_univ j))
  have hvi : 0 < ‖v i‖ := by
    obtain ⟨j,hj⟩ := hv
    have hr : 0 < ratio i := (div_pos (norm_pos_iff.mpr hj) (hw j)).trans_le (hmax j (Finset.mem_univ j))
    exact (div_pos_iff_of_pos_right (hw i)).mp hr
  have heig : ∑ j, G i j * v j = (hG.eigenvalues k : ℂ) * v i := by
    have eq := congrFun (hG.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct, v, Pi.smul_apply, Algebra.smul_def] using eq
  have hn : ‖(hG.eigenvalues k : ℂ)‖ * ‖v i‖ ≤ b * ‖v i‖ := calc
    _ = ‖∑ j, G i j * v j‖ := by rw [heig, norm_mul]
    _ ≤ ∑ j, ‖G i j‖ * ‖v j‖ := by simpa [norm_mul] using norm_sum_le Finset.univ (fun j => G i j * v j)
    _ ≤ ∑ j, ‖G i j‖ * (ratio i * w j) := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hbound j) (norm_nonneg _)
    _ = ratio i * ∑ j, ‖G i j‖ * w j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ ratio i * (b * w i) := mul_le_mul_of_nonneg_left (rows i) (div_nonneg (norm_nonneg _) (hw i).le)
    _ = b * ‖v i‖ := by dsimp [ratio]; field_simp [(hw i).ne']
  exact (le_of_mul_le_mul_right hn hvi)

private theorem op_le_weighted {n : Nat} [NeZero n] (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) {b : ℝ} (hb : 0 ≤ b) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (rows : ∀ i, ∑ j, ‖G i j‖ * w j ≤ b*w i) : ‖G‖ ≤ b := by
  calc
    ‖G‖ = ‖fun i => (hG.eigenvalues i : ℂ)‖ := by
      conv_lhs => rw [hG.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
      rfl
    _ ≤ b := (pi_norm_le_iff_of_nonneg hb).mpr (weighted_eigenvalue G hG w hw b rows)

theorem weightedGramCheck_sound {m n : Nat} [NeZero n] {s cap : Nat} (hs : 0 < s)
    {p : Grid m n} {w : Fin n → Nat} (h : weightedGramCheck p cap w = true) :
    ‖eval s p‖ ≤ (cap : ℝ) / s := by
  let g := product (adj p) p
  obtain hcheck : ∀ i, 0 < w i ∧ ∑ j, modulusCeiling (g i j) * w j ≤ cap^2*w i := of_decide_eq_true h
  have gram : eval (s*s) g = (eval s p)ᴴ * eval s p := by simp only [g, eval_product, eval_adj]
  have herm : (eval (s*s) g).IsHermitian := gram ▸ isHermitian_conjTranspose_mul_self _
  have hrows (i : Fin n) :
      ∑ j, ‖eval (s*s) g i j‖ * (w j : ℝ) ≤ ((cap:ℝ)/s)^2 * w i := by
    have hs2 : 0 < (s:ℝ)*(s:ℝ) := mul_pos (by exact_mod_cast hs) (by exact_mod_cast hs)
    calc
      _ ≤ ∑ j, (modulusCeiling (g i j) * (w j : ℝ))/((s:ℝ)*s) := by
        apply Finset.sum_le_sum; intro j _
        rw [eval, norm_div]
        simp only [Nat.cast_mul, norm_mul, Complex.norm_natCast]
        rw [div_mul_eq_mul_div]
        gcongr
        exact point_le_modulusCeiling _
      _ ≤ (↑(cap^2 * w i) : ℝ)/((s:ℝ)*s) := by
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ hs2.le
        exact_mod_cast (hcheck i).2
      _ = _ := by push_cast; ring
  have hn := op_le_weighted _ herm (sq_nonneg _) (fun i => ↑(w i))
    (fun i => by exact_mod_cast (hcheck i).1) hrows
  rw [gram, Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [sq] using hn

theorem centeredGramCheck_sound {m n : Nat} [NeZero n] {s cap : Nat}
    (hs : 0 < s) {p : Grid m n} (h : centeredGramCheck s cap p = true) :
    ‖eval s p‖ ≤ (cap : ℝ)/s := by
  let g := product (adj p) p
  let d : Grid n n := fun i j => (6*(g i j).1,6*(g i j).2)
  let gap := 6*(cap:Int)^2-(s:Int)^2
  obtain ⟨hgap,hen⟩ : 0 ≤ gap ∧ energy (d-diag n ((s:Int)^2)) ≤ gap^2 := of_decide_eq_true h
  have hnum : (gap.toNat:Int) = gap := Int.toNat_of_nonneg hgap
  have hden : 0 < s*s := mul_pos hs hs
  have hr := grid_op_le (d-diag n ((s:Int)^2)) (num := gap.toNat) hden (by rwa [hnum])
  have hpro : eval (s*s) d = (6:ℂ) • ((eval s p)ᴴ*(eval s p)) := by
    rw [← eval_adj, ← eval_product]
    ext i j
    change point (6*(g i j).1,6*(g i j).2) / _ = (6:ℂ) * (point (g i j) / _)
    have eq : point (6*(g i j).1,6*(g i j).2) = (6:ℂ) * point (g i j) := by
      apply Complex.ext <;> simp [point, Complex.mul_re, Complex.mul_im]
    rw [eq, mul_div_assoc]
  rw [eval_sub, hpro, eval_diag _ _ hs] at hr
  have hh := norm_add_le ((6:ℂ) • ((eval s p)ᴴ*(eval s p)) - (1:Matrix (Fin n) (Fin n) ℂ)) 1
  rw [sub_add_cancel, norm_smul, Matrix.l2_opNorm_conjTranspose_mul_self, norm_one] at hh
  have h6 : ‖(6:ℂ)‖ = 6 := by norm_num
  rw [h6] at hh
  have hgap' : (gap.toNat:ℝ) = 6*(cap:ℝ)^2-(s:ℝ)^2 := calc
    _ = ((gap.toNat:Int):ℝ) := (Int.cast_natCast _).symm
    _ = (gap:ℝ) := congrArg (fun z:Int => (z:ℝ)) hnum
    _ = _ := by simp [gap]
  rw [hgap', Nat.cast_mul] at hr
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs')]
  have := (le_div_iff₀ (mul_pos hs' hs')).mp hr
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (s:ℝ)), this]

end
end MUBFullBridge.WitnessMatrixBounds
