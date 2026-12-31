import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.RationalHighestWeightModel
set_option autoImplicit false
open scoped Matrix
open WeilDeligneTheory (Mat)
open UnitaryBaseChange.UClH UnitaryTraceComparison.Wt
noncomputable section
namespace ArtinGaloisProofs.B3weyl
variable {n d : ℕ}

theorem zpow_sum' {ι : Type} (z : ℂ) (hz : z ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, z ^ f i = z ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hz]

theorem blockTriangular_diagonal_units (s : Fin n → ℂˣ) : (dg s).val.BlockTriangular id := by
  intro i j hij
  rw [diagonalGL_val₃]; exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

theorem ex_cov {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    ∃ w : Fin d → ℂ, w ≠ 0 ∧ (∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) →
      w ᵥ* ξ L = w) ∧ ∀ s, w ᵥ* ξ (dg s) = ch a s • w := by
  obtain ⟨c, -, -, -, w, hw0, hw⟩ := Alg.hw (transposeRep_algebraic h.1) (transposeRep_irreducible h.2.1)
  have hL : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) → w ᵥ* ξ L = w :=
    fun L h1 h2 => by
      have := hw (gT L) (fun i j hij => h1 _ _ hij)
      rw [transposeRep_apply, glTranspose_glTranspose₂, Matrix.mulVec_transpose] at this
      simpa [h2] using this
  have hs : ∀ s, w ᵥ* ξ (dg s) = ch c s • w := fun s => by
    have := hw (dg s) (blockTriangular_diagonal_units s)
    have e : gT (dg s) = dg s := by ext1; simp [diagonalGL_val₃]
    rw [transposeRep_apply, e, Matrix.mulVec_transpose] at this
    rw [this, torusCharacter_apply]; simp [diagonalGL_val₃]
  obtain ⟨hA, hi, v, hv0, hv⟩ := h
  have c0 := w_v hA hi hv0 hw0 hv hL
  refine ⟨w, hw0, hL, fun s => ?_⟩
  have hvs : ξ (dg s) *ᵥ v = ch a s • v := by
    rw [hv (dg s) (blockTriangular_diagonal_units s), torusCharacter_apply]; simp [diagonalGL_val₃]
  have e1 : w ⬝ᵥ (ξ (dg s) *ᵥ v) = (w ᵥ* ξ (dg s)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
  rw [hvs, hs, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at e1
  have : ch a s = ch c s := mul_right_cancel₀ c0 e1
  rw [hs, this]

def lk (k : ℕ) (z : ℂˣ) : Fin n → ℂˣ := fun i => if (i : ℕ) < k then z else 1

theorem ch_lk_eq_zpow_sum (ν : Fin n → ℤ) (k : ℕ) (z : ℂˣ) :
    ch ν (lk k z) = (z : ℂ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), ν i) := by
  rw [torusCharacter_apply, ← zpow_sum' _ z.ne_zero, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [lk]
  split_ifs <;> simp

theorem torusElement_inv (k : ℕ) (z : ℂˣ) : (lk k z : Fin n → ℂˣ)⁻¹ = lk k z⁻¹ := by
  ext1 i; simp only [lk, Pi.inv_apply]; split_ifs <;> simp

def bkM (k : ℕ) (b : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => b i j * (if (i : ℕ) < k ∧ k ≤ (j : ℕ) then z else 1)

theorem det_bkM_of_blockTriangular {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (k : ℕ) (z : ℂ) :
    (bkM k b.val z).det = b.val.det := by
  rw [Matrix.det_of_isUpperTriangular hb, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [bkM, Matrix.of_apply]
    rw [if_neg (by omega), mul_one]
  · intro i j hij
    simp [bkM, hb hij]

def bk {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (k : ℕ) (z : ℂ) : GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ (det_bkM_of_blockTriangular hb k z ▸ DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne b)

theorem bk_val_apply {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (k : ℕ) (z : ℂ) (i j : Fin n) :
    (bk hb k z).val i j = b.val i j * (if (i : ℕ) < k ∧ k ≤ (j : ℕ) then z else 1) := rfl

theorem bk_mul_dg_lk {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (k : ℕ) (z : ℂˣ) :
    bk hb k z * dg (lk k z) = dg (lk k z) * b := by
  ext i j
  rw [Units.val_mul, Units.val_mul, diagonalGL_val₃, Matrix.mul_diagonal, Matrix.diagonal_mul, bk_val_apply]
  by_cases h : j < i
  · simp [hb h]
  · have hij : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_not_lt fun h' => h (Fin.lt_def.2 h')
    simp only [lk]
    split_ifs <;> (try simp only [Units.val_one, mul_one, one_mul]) <;> first | (exfalso; omega) | ring

theorem bk_dim_eq_self {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (z : ℂ) : bk hb n z = b := by
  ext i j
  rw [bk_val_apply, if_neg (fun h => absurd h.2 (not_le.2 j.isLt)), mul_one]

theorem highestWeightCoeff_formula {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} {w y : Fin d → ℂ} {μ : Fin n → ℤ}
    (hw : ∀ s, w ᵥ* ξ (dg s) = ch a s • w) (hy : IsWeightVector ξ μ y) {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id)
    (k : ℕ) (z : ℂˣ) :
    w ⬝ᵥ (ξ (bk hb k z) *ᵥ y) = (z : ℂ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), a i) *
      (z : ℂ) ^ (-∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), μ i) * (w ⬝ᵥ (ξ b *ᵥ y)) := by
  have e : bk hb k z = dg (lk k z) * b * dg (lk k z⁻¹) := by
    rw [← torusElement_inv, map_inv, ← bk_mul_dg_lk hb k z, mul_inv_cancel_right]
  rw [e, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.dotProduct_mulVec, hw,
    ch_lk_eq_zpow_sum, ch_lk_eq_zpow_sum, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Units.val_inv_eq_inv_val, inv_zpow']
  ring

theorem dom {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) {μ : Fin n → ℤ} {y : Fin d → ℂ}
    (hy0 : y ≠ 0) (hy : IsWeightVector ξ μ y) :
    (∀ k : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), μ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), a i) ∧ ∑ i, μ i = ∑ i, a i := by
  obtain ⟨w, hw0, hL, hw⟩ := ex_cov h
  have hA : Alg ξ := h.1
  have hi : WeilDeligneTheory.Irred ξ := h.2.1
  have h1 : ∃ g, cf ξ w y g ≠ 0 := by
    by_contra hne
    push_neg at hne
    apply hy0
    have hsp := orb_span (transposeRep_irreducible hi) hw0
    have key : ∀ x ∈ Submodule.span ℂ (Set.range fun g => trR ξ g *ᵥ w), x ⬝ᵥ y = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        show (trR ξ g *ᵥ w) ⬝ᵥ y = 0
        rw [transposeRep_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        exact hne (gT g)
      | zero => simp
      | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
      | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
    rw [hsp] at key
    ext i
    have := key (Pi.single i 1) Submodule.mem_top
    simpa [single_dotProduct] using this
  obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ hA w y
  obtain ⟨g, hGd, hg⟩ : ∃ g : GL (Fin n) ℂ, Gd g.val ∧ cf ξ w y g ≠ 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨g, hg⟩ := h1
    exact hg (dens hP hne g)
  obtain ⟨L, l1, l2, l3⟩ := ex_L g hGd
  have hb : (L * g).val.BlockTriangular id := l3
  have h0 : w ⬝ᵥ (ξ (L * g) *ᵥ y) ≠ 0 := by
    rw [map_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hL L l1 l2]
    exact hg
  have hcont : ∀ k, Continuous fun z : ℂ => w ⬝ᵥ (ξ (bk hb k z) *ᵥ y) := fun k => by
    have hd := hA.diff (bk hb k) (L * g).val.det (fun i j => by
      by_cases hc : ((i : ℕ) < k ∧ k ≤ (j : ℕ))
      · simp only [bk_val_apply, hc, and_self, if_true]; fun_prop
      · simp only [bk_val_apply, hc, if_false, mul_one]; fun_prop) (det_bkM_of_blockTriangular hb k) y
    exact Continuous.dotProduct continuous_const hd.continuous
  have le : ∀ k : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), μ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), a i := fun k => by
    set A := ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), a i
    set M := ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), μ i
    by_contra hlt
    push_neg at hlt
    set j := (M - A).toNat with hj
    have hj' : (j : ℤ) = M - A := Int.toNat_of_nonneg (by omega)
    have hj1 : j ≠ 0 := by omega
    have hq : (fun z : ℂ => z ^ j * (w ⬝ᵥ (ξ (bk hb k z) *ᵥ y))) = fun _ => w ⬝ᵥ (ξ (L * g) *ᵥ y) := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ((continuous_pow j).mul (hcont k))
        continuous_const fun z hz => ?_
      have hz0 : z ≠ 0 := hz
      have := highestWeightCoeff_formula hw hy hb k (Units.mk0 z hz0)
      simp only [Units.val_mk0] at this
      show z ^ j * (w ⬝ᵥ (ξ (bk hb k z) *ᵥ y)) = _
      rw [this, ← zpow_natCast, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hz0, ← zpow_add₀ hz0, hj']
      rw [show M - A + A + -M = 0 by ring, zpow_zero, one_mul]
    have := congrFun hq 0
    simp only [zero_pow hj1, zero_mul] at this
    exact h0 this.symm
  refine ⟨le, ?_⟩
  have := highestWeightCoeff_formula hw hy hb n (Units.mk0 2 two_ne_zero)
  simp only [Units.val_mk0, bk_dim_eq_self] at this
  have hf : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rw [hf] at this
  have h2 : (2 : ℂ) ^ (∑ i, a i + -∑ i, μ i) = 1 := by
    rw [zpow_add₀ two_ne_zero]
    exact (mul_eq_right₀ h0).1 this.symm
  have h3 : (2 : ℝ) ^ (∑ i, a i + -∑ i, μ i) = 2 ^ (0 : ℤ) := by simpa using congrArg norm h2
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h3
  omega

theorem abel (n : ℕ) (ℓ e : ℕ → ℝ) (hℓ : ∀ i j, i ≤ j → j < n → ℓ j ≤ ℓ i)
    (hS : ∀ k ≤ n, ∑ i ∈ Finset.range k, e i ≤ 0) (hT : ∑ i ∈ Finset.range n, e i = 0) :
    ∑ i ∈ Finset.range n, ℓ i * e i ≤ 0 := by
  have := Finset.sum_range_by_parts ℓ e n
  simp only [smul_eq_mul] at this
  rw [this, hT, mul_zero, zero_sub, neg_nonpos]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h1 : ℓ (i + 1) - ℓ i ≤ 0 := by linarith [hℓ i (i + 1) (by omega) (by omega)]
  have h2 := hS (i + 1) (by omega)
  nlinarith

theorem sum_conv (n : ℕ) (F : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, (if h : i < n then F ⟨i, h⟩ else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), F r := by
  rw [Finset.sum_filter]
  have e1 : ∀ r : Fin n, (if (r : ℕ) < k then F r else 0) =
      (fun i : ℕ => if i < k then (if h : i < n then F ⟨i, h⟩ else 0) else 0) r := fun r => by
    simp [r.isLt]
  rw [Finset.sum_congr rfl fun r _ => e1 r,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then (if h : i < n then F ⟨i, h⟩ else 0) else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i; simp; omega

theorem norm_dom {K : Type} [NormedField K] {a μ : Fin n → ℤ}
    (hle : ∀ k : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), μ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), a i) (heq : ∑ i, μ i = ∑ i, a i)
    (t : Fin n → K) (ht : ∀ r, t r ≠ 0) (hanti : Antitone fun r => ‖t r‖) :
    ∏ r, ‖t r‖ ^ μ r ≤ ∏ r, ‖t r‖ ^ a r := by
  have hx : ∀ r, 0 < ‖t r‖ := fun r => norm_pos_iff.2 (ht r)
  have ex : ∀ (c : Fin n → ℤ), ∏ r, ‖t r‖ ^ c r = Real.exp (∑ r, Real.log ‖t r‖ * (c r : ℝ)) := fun c => by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (hx r)]
  rw [ex, ex, Real.exp_le_exp, ← sub_nonpos, ← Finset.sum_sub_distrib]
  let ℓ : ℕ → ℝ := fun i => if h : i < n then Real.log ‖t ⟨i, h⟩‖ else 0
  let E : Fin n → ℝ := fun r => ((μ r : ℝ) - (a r : ℝ))
  let e : ℕ → ℝ := fun i => if h : i < n then E ⟨i, h⟩ else 0
  have hconv : ∑ r, (Real.log ‖t r‖ * (μ r : ℝ) - Real.log ‖t r‖ * (a r : ℝ)) = ∑ i ∈ Finset.range n, ℓ i * e i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ℓ i * e i) n]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ℓ, e, E, dif_pos r.isLt, Fin.eta]
    ring
  rw [hconv]
  refine abel n ℓ e (fun i j hij hj => ?_) (fun k hk => ?_) ?_
  · simp only [ℓ, dif_pos hj, dif_pos (lt_of_le_of_lt hij hj)]
    exact Real.log_le_log (hx _) (hanti (Fin.mk_le_mk.2 hij))
  · rw [sum_conv n E k hk]
    have := hle k
    simp only [E, Finset.sum_sub_distrib]
    have h3 : ((∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), μ i : ℤ) : ℝ) ≤
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), a i : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h3
    linarith
  · have := sum_conv n E n le_rfl
    rw [this, Finset.filter_true_of_mem fun i _ => i.isLt]
    simp only [E, Finset.sum_sub_distrib]
    have h3 : ((∑ i, μ i : ℤ) : ℝ) = ((∑ i, a i : ℤ) : ℝ) := by rw [heq]
    push_cast at h3
    linarith

end ArtinGaloisProofs.B3weyl
