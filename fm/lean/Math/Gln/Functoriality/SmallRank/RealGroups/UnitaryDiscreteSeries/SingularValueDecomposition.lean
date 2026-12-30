import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.OneVariableEstimates
section
open Matrix Module
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
open LocalHarmonicAnalysis.Hs AutomorphicComparison
variable {N r : ℕ}
def wl (H : Fin r → ℝ) (a : Fin N) : ℝ := ex H a.rev - ex H a
def sw (r : ℕ) (a : Fin N) : Fin N := if (a : ℕ) < r ∨ (a.rev : ℕ) < r then a.rev else a
theorem ex_ge (H : Fin r → ℝ) {m : ℕ} (h : r ≤ m) : ex H m = 0 := dif_neg (by omega)
theorem wl_swap_eq_neg₂ (H : Fin r → ℝ) (a : Fin N) : wl H (sw r a) = -wl H a := by
  unfold sw; split_ifs with h
  · simp [wl]
  · rw [wl, ex_ge H (m := a) (by omega), ex_ge H (by omega)]; simp
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem exists_singular_value_decomposition {T Y : E →ₗ[ℂ] E} (hY : Y.IsSymmetric) (ac : ∀ x, T (Y x) = -Y (T x)) {p : ℕ} (hp : r ≤ p)
    (h1 : finrank ℂ (End.eigenspace T (-1)) = r) (h2 : finrank ℂ (End.eigenspace T 1) = p) :
    ∃ (β : Fin r → ℝ) (w u : ℕ → E), InPositiveChamber β ∧ (∀ i, T (w i) = -w i) ∧ (∀ i, T (u i) = u i) ∧
      (∀ i j, ⟪w i, w j⟫_ℂ = if i = j ∧ i < r then 1 else 0) ∧ (∀ i j, ⟪u i, u j⟫_ℂ = if i = j ∧ i < p then 1 else 0) ∧
      (∀ i, Y (w i) = (ex β i : ℂ) • u i) ∧ ∀ i, Y (u i) = (ex β i : ℂ) • w i := by
  have mm : ∀ x, x ∈ End.eigenspace T (-1) ↔ T x = -x := fun x => by simp [End.mem_eigenspace_iff]
  have mp : ∀ x, x ∈ End.eigenspace T 1 ↔ T x = x := fun x => by simp [End.mem_eigenspace_iff]
  generalize End.eigenspace T (-1) = Vm, End.eigenspace T 1 = Vp at mm mp h1 h2
  have inv : ∀ x ∈ Vm, (Y ∘ₗ Y) x ∈ Vm := fun x hx => (mm _).2 (by simp [ac, (mm x).1 hx])
  have sy : ((Y ∘ₗ Y).restrict inv).IsSymmetric :=
    LinearMap.IsSymmetric.restrict_invariant (fun x y => by simp [hY _ _]) inv
  let b := sy.eigenvectorBasis h1
  let μ := sy.eigenvalues h1
  have eb : ∀ i, Y (Y (b i)) = (μ i : ℂ) • (b i : E) := fun i => congrArg Subtype.val (sy.apply_eigenvectorBasis h1 i)
  have ob : ∀ i j, ⟪(b i : E), b j⟫_ℂ = if i = j then 1 else 0 := fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  have μ0 : ∀ i, 0 ≤ μ i := fun i => by
    have := hY (b i) (Y (b i))
    rw [eb, inner_smul_right, ob, if_pos rfl, mul_one, inner_self_eq_norm_sq_to_K] at this
    have e : μ i = ‖Y (b i)‖ ^ 2 := by apply Complex.ofReal_injective; rw [← this]; simp
    rw [e]; positivity
  let β : Fin r → ℝ := fun i => √(μ i)
  let w : ℕ → E := fun i => if h : i < r then b ⟨i, h⟩ else 0
  have Tw : ∀ i, T (w i) = -w i := fun i => by
    simp only [w]; split_ifs
    · exact (mm _).1 (b _).2
    · simp
  have ow : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j ∧ i < r then 1 else 0 := fun i j => by
    simp only [w]; by_cases p : i < r <;> by_cases q : j < r <;> simp [p, q, ob]; omega
  have YY : ∀ i, Y (Y (w i)) = ((ex β i : ℂ) * ex β i) • w i := fun i => by
    simp only [w, ex, β]; split_ifs
    · rw [eb, ← Complex.ofReal_mul, Real.mul_self_sqrt (μ0 _)]
    · simp
  have oY : ∀ i j, ⟪Y (w i), Y (w j)⟫_ℂ = (ex β j : ℂ) * ex β j * if i = j ∧ i < r then 1 else 0 := fun i j => by
    rw [hY, YY, inner_smul_right, ow]
  have lt : ∀ i, ex β i ≠ 0 → i < r := fun i h => by_contra fun q => h (ex_ge _ (by omega))
  obtain ⟨c, hc⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (E := Vp) (ι := Fin p)
    (by simp [h2]) (v := fun i => ⟨(ex β i : ℂ)⁻¹ • Y (w i), (mp _).2 (by simp [ac, Tw])⟩) (s := {i | ex β i ≠ 0})
    (orthonormal_iff_ite.2 fun ⟨i, hi⟩ ⟨j, hj⟩ => by
      show ⟪(ex β i : ℂ)⁻¹ • Y (w i), (ex β j : ℂ)⁻¹ • Y (w j)⟫_ℂ = _
      have := lt i hi
      have hi : (ex β i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hi
      rw [inner_smul_left, inner_smul_right, oY]
      by_cases e : i = j
      · subst e; simp [this]; field_simp
      · simp [e, Fin.ext_iff.not.1 e])
  let u : ℕ → E := fun i => if h : i < p then c ⟨i, h⟩ else 0
  have oc : ∀ i j, ⟪(c i : E), c j⟫_ℂ = if i = j then 1 else 0 := fun i j => orthonormal_iff_ite.1 c.orthonormal i j
  have ou : ∀ i j, ⟪u i, u j⟫_ℂ = if i = j ∧ i < p then 1 else 0 := fun i j => by
    simp only [u]; by_cases s : i < p <;> by_cases q : j < p <;> simp [s, q, oc]; omega
  have Tu : ∀ i, T (u i) = u i := fun i => by
    simp only [u]; split_ifs
    · exact (mp _).1 (c _).2
    · simp
  have Yw : ∀ i, Y (w i) = (ex β i : ℂ) • u i := fun i => by
    by_cases z : ex β i = 0
    · have := oY i i
      rw [z] at this ⊢; simpa using this
    · have h : i < p := by have := lt i z; omega
      simp only [u, h, dif_pos, hc ⟨i, h⟩ z, smul_smul]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 z), one_smul]
  refine ⟨β, w, u, ⟨fun i j l => Real.sqrt_le_sqrt (sy.eigenvalues_antitone h1 l), fun _ => Real.sqrt_nonneg _⟩,
    Tw, Tu, ow, ou, Yw, fun i => ?_⟩
  rw [← sub_eq_zero]
  have := b.sum_repr' ⟨Y (u i) - (ex β i : ℂ) • w i, (mm _).2 (by simp [ac, Tu, Tw]; abel)⟩
  rw [Finset.sum_eq_zero fun j _ => ?_] at this
  · exact (congrArg Subtype.val this).symm
  have e : (b j : E) = w j := by simp [w]
  have : ⟪w j, Y (u i) - (ex β i : ℂ) • w i⟫_ℂ = 0 := by
    rw [inner_sub_right, ← hY, Yw, inner_smul_left, inner_smul_right, ou, ow]
    have := j.2
    by_cases q : (j : ℕ) = i
    · subst q; simp [show (j : ℕ) < p by omega]
    · simp [q]
  rw [Submodule.coe_inner, e, this, zero_smul]
theorem frame0 {T Y : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hY : Y.IsSymmetric) (ac : ∀ x, T (Y x) = -Y (T x))
    (hN : 2 * r ≤ N) (h1 : finrank ℂ (End.eigenspace T (-1)) = r) (h2 : finrank ℂ (End.eigenspace T 1) = N - r) :
    ∃ (β : Fin r → ℝ) (v : Fin N → E), InPositiveChamber β ∧ (∀ a b, ⟪v a, v b⟫_ℂ = if a = b then 1 else 0) ∧
      (∀ a, T (v a) = v (sw r a)) ∧ ∀ a, Y (v a) = (wl β a : ℂ) • v a := by
  obtain ⟨β, w, u, hβ, Tw, Tu, ow, ou, Yw, Yu⟩ := exists_singular_value_decomposition hY ac (by omega) h1 h2
  have uw : ∀ i j, ⟪u i, w j⟫_ℂ = 0 := fun i j => by
    have := hT (u i) (w j)
    rw [Tu, Tw, inner_neg_right] at this; linear_combination this / 2
  have wu : ∀ i j, ⟪w i, u j⟫_ℂ = 0 := fun i j => by rw [← inner_conj_symm, uw, map_zero]
  let c : ℂ := ((√2)⁻¹ : ℝ)
  have cc : c * c = 2⁻¹ := by
    simp only [c]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; simp
  have cs : starRingEnd ℂ c = c := Complex.conj_ofReal _
  clear_value c
  refine ⟨β, fun a => if (a : ℕ) < r then c • (u a - w a) else if (a.rev : ℕ) < r then c • (u a.rev + w a.rev) else u a,
    hβ, fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · have := a.2; have := b.2
    simp only [Fin.ext_iff, Fin.val_rev]
    split_ifs <;> simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, uw, wu, ou, ow, cs] <;> split_ifs <;>
      first | omega | (ring_nf; done) | linear_combination 2 * cc
  · have := a.2
    simp only [sw]
    split_ifs <;> simp only [Fin.val_rev, Fin.rev_rev] at * <;> first | omega | (simp [Tu, Tw, sub_eq_add_neg]; done)
  · have := a.2
    simp only [wl]
    split_ifs with p q
    · rw [ex_ge β (m := a.rev) (by rw [Fin.val_rev]; omega)]; simp [Yu, Yw]; module
    · rw [ex_ge β (m := a) (by omega)]; simp [Yu, Yw, -Fin.val_rev]; module
    · rw [Yu, ex_ge β (m := a) (by omega), ex_ge β (by omega)]; simp
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def S0 (N r : ℕ) (η : ℂ) : Matrix (Fin N) (Fin N) ℂ := of fun a b => if a = sw r b then η else 0
structure Fr (S : Matrix ι ι ℂ) (r : ℕ) (η : ℂ) (U : Matrix ι (Fin N) ℂ) : Prop where
  l : Uᴴ * U = 1
  r' : U * Uᴴ = 1
  s : S * U = U * S0 N r η
theorem frame1 {S : Matrix ι ι ℂ} (hS : IsHermitianInvolution S) (η : ℂ) (hη : η * η = 1) (hη' : star η = η)
    (le : finrank ℂ (End.eigenspace (toEuclideanLin (η • S)) (-1)) ≤ finrank ℂ (End.eigenspace (toEuclideanLin (η • S)) 1)) :
    ∃ r, 2 * r ≤ Fintype.card ι ∧ ∀ Y : Matrix ι ι ℂ, Y.IsHermitian → S * Y = -(Y * S) →
      ∃ (U : Matrix ι (Fin (Fintype.card ι)) ℂ) (β : Fin r → ℝ), InPositiveChamber β ∧ Fr S r η U ∧
        Y * U = U * diagonal fun a : Fin (Fintype.card ι) => (wl β a : ℂ) := by
  set T := toEuclideanLin (η • S) with hT
  have ap : ∀ (A : Matrix ι ι ℂ) x, (toEuclideanLin A x).ofLp = A *ᵥ x.ofLp := fun _ _ => rfl
  have TT : ∀ x, T (T x) = x := fun x => by
    ext1 i; simp [hT, ap, hS.2, smul_mulVec, mulVec_smul, ← mul_assoc, hη]
  have cp : IsCompl (End.eigenspace T (-1)) (End.eigenspace T 1) := by
    refine ⟨Submodule.disjoint_def.2 fun x a b => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ =>
      Submodule.mem_sup.2 ⟨(2⁻¹ : ℂ) • (x - T x), ?_, (2⁻¹ : ℂ) • (x + T x), ?_, by module⟩)⟩
    · rw [End.mem_eigenspace_iff] at a b
      have : (2 : ℂ) • x = 0 := by linear_combination (norm := module) a - b
      simpa using this
    · rw [End.mem_eigenspace_iff]; simp [TT]; module
    · rw [End.mem_eigenspace_iff]; simp [TT]; module
  have fr := Submodule.finrank_add_eq_of_isCompl cp
  rw [finrank_euclideanSpace] at fr
  refine ⟨finrank ℂ (End.eigenspace T (-1)), by omega, fun Y hY ac => ?_⟩
  obtain ⟨β, v, hβ, o, Tv, Yv⟩ := frame0 (N := Fintype.card ι) (T := T) (Y := toEuclideanLin Y)
    (isSymmetric_toEuclideanLin_iff.2 (by rw [IsHermitian, conjTranspose_smul, hη', hS.1.eq]))
    (isSymmetric_toEuclideanLin_iff.2 hY) (fun x => by
      ext1 i; simp [hT, ap, ac, smul_mulVec, mulVec_smul, neg_mulVec]) (by omega) rfl (by omega)
  have l : (of fun i a => v a i)ᴴ * (of fun i a => v a i) = 1 := by
    ext a b; rw [one_apply, ← o]; simp [mul_apply, PiLp.inner_apply, mul_comm]
  refine ⟨of fun i a => v a i, β, hβ, ⟨l, (mul_eq_one_comm_of_equiv (Fintype.equivFin ι).symm).1 l, ?_⟩, ?_⟩
  · ext i a
    have := congrArg (fun x => η * x.ofLp i) (Tv a)
    simp only [hT, ap, smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hη, one_mul] at this
    simpa [mul_apply, S0, mulVec, dotProduct, mul_comm] using this
  · ext i a
    have := congrArg (fun x => x.ofLp i) (Yv a)
    simp only [ap] at this
    refine Eq.trans ?_ (mul_diagonal _ _ _ _).symm
    simpa [mul_apply, mulVec, dotProduct, mul_comm] using this
theorem frame {S : Matrix ι ι ℂ} (hS : IsHermitianInvolution S) : ∃ (η : ℂ) (r : ℕ), 2 * r ≤ Fintype.card ι ∧
    ∀ Y : Matrix ι ι ℂ, Y.IsHermitian → S * Y = -(Y * S) →
      ∃ (U : Matrix ι (Fin (Fintype.card ι)) ℂ) (β : Fin r → ℝ), InPositiveChamber β ∧ Fr S r η U ∧
        Y * U = U * diagonal fun a : Fin (Fintype.card ι) => (wl β a : ℂ) := by
  rcases le_total (finrank ℂ (End.eigenspace (toEuclideanLin S) (-1))) (finrank ℂ (End.eigenspace (toEuclideanLin S) 1))
    with h | h
  · exact ⟨1, frame1 hS 1 (by simp) (by simp) (by rwa [one_smul])⟩
  · refine ⟨-1, frame1 hS (-1) (by simp) (by simp) ?_⟩
    have : ∀ c : ℂ, End.eigenspace (toEuclideanLin ((-1 : ℂ) • S)) c = End.eigenspace (toEuclideanLin S) (-c) := fun c => by
      ext x; simp [End.mem_eigenspace_iff, neg_eq_iff_eq_neg]
    rwa [this, this, neg_neg]
end UnitaryWhittaker.Hs
end
end
section
open Matrix Finset
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
open LocalHarmonicAnalysis.Hs AutomorphicComparison
variable {N r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {η : ℂ} {U U' : Matrix ι (Fin N) ℂ}
def mkU (hS : IsHermitianInvolution S) (g : Matrix ι ι ℂ) (h : g * S * gᴴ = S) : UC S :=
  have e : g * (S * gᴴ * S) = 1 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS.2]
  ⟨⟨g, S * gᴴ * S, e, mul_eq_one_comm.1 e⟩, h⟩
theorem mat_mul (a b : UC S) : mat (a * b) = mat a * mat b := rfl
theorem mat_ext {a b : UC S} (h : mat a = mat b) : a = b := Subtype.ext (Units.ext h)
theorem mat_inv (a : UC S) : mat a * mat a⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
theorem mat_S (hS : IsHermitianInvolution S) (g : UC S) : (S * (mat g)ᴴ * S) * mat g = 1 :=
  (mkU hS (mat g) g.2).1.inv_val
theorem ex_add (H H' : Fin r → ℝ) (t : ℝ) (m) : ex (H + t • H') m = ex H m + t * ex H' m := by
  unfold ex; split_ifs <;> simp
theorem wl_add_smul (H H' : Fin r → ℝ) (t : ℝ) (a : Fin N) : wl (H + t • H') a = wl H a + t * wl H' a := by
  simp only [wl, ex_add]; ring
def dg (N : ℕ) (H : Fin r → ℝ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => (Real.exp (wl H a) : ℂ)
theorem dg_conjTranspose (H : Fin r → ℝ) : (dg N H)ᴴ = dg N H := by
  rw [dg, diagonal_conjTranspose]; congr 1; funext a; exact Complex.conj_ofReal _
theorem Fr.eq (f : Fr S r η U) : S = U * S0 N r η * Uᴴ := by rw [← f.s, Matrix.mul_assoc, f.r', Matrix.mul_one]
theorem Fr.can (f : Fr S r η U) {κ : Type} (X : Matrix (Fin N) κ ℂ) : Uᴴ * (U * X) = X := by
  rw [← Matrix.mul_assoc, f.l, Matrix.one_mul]
theorem dg_mul_S0_mul_dg (H : Fin r → ℝ) : dg N H * (S0 N r η * dg N H) = S0 N r η := by
  ext a b
  simp only [dg, diagonal_mul, mul_diagonal, S0, of_apply]
  split_ifs with h
  · rw [h, wl_swap_eq_neg₂, mul_left_comm, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  · simp
theorem Fr.mem (f : Fr S r η U) (f' : Fr S r η U') (H : Fin r → ℝ) :
    (U * dg N H * U'ᴴ) * S * (U * dg N H * U'ᴴ)ᴴ = S := by
  conv_lhs => rw [f'.eq]
  conv_rhs => rw [f.eq, ← dg_mul_S0_mul_dg H]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, dg_conjTranspose, Matrix.mul_assoc, f'.can]
def aH (hS : IsHermitianInvolution S) (f : Fr S r η U) (H : Fin r → ℝ) : UC S := mkU hS _ (f.mem f H)
theorem mat_aH_eq_conj_dg (hS : IsHermitianInvolution S) (f : Fr S r η U) (H) : mat (aH hS f H) = U * dg N H * Uᴴ := rfl
theorem dg_zero_eq_one : dg N (0 : Fin r → ℝ) = 1 := by
  have : ∀ m, ex (0 : Fin r → ℝ) m = 0 := fun m => by unfold ex; split_ifs <;> rfl
  simp [dg, wl, this]
theorem sum_ex (h : r ≤ N) (H : Fin r → ℝ) (f : ℕ → ℝ) : ∑ a : Fin N, f a * ex H a = ∑ i : Fin r, f i * H i := by
  rw [Fin.sum_univ_eq_sum_range fun a => f a * ex H a, ← sum_subset (range_subset_range.2 h) fun a _ q => by
    rw [ex_ge H (by simpa using q), mul_zero], ← Fin.sum_univ_eq_sum_range fun a => f a * ex H a]
  simp [ex_val]
theorem ex_nonneg {H : Fin r → ℝ} (h : InPositiveChamber H) (m) : 0 ≤ ex H m := by
  unfold ex; split_ifs; exacts [h.2 _, le_rfl]
theorem exp_two_mul_sum_le_hgt_aH (hS : IsHermitianInvolution S) (f : Fr S r η U) (hr : 2 * r ≤ N) (H) : Real.exp (2 * ∑ i, H i) ≤ hgt (aH hS f H) := by
  have : 1 + mat (aH hS f H) * (mat (aH hS f H))ᴴ = 1 + U * (dg N H * dg N H * Uᴴ) := by
    simp only [mat_aH_eq_conj_dg, conjTranspose_mul, conjTranspose_conjTranspose, dg_conjTranspose, Matrix.mul_assoc, f.can]
  rw [hgt, this, det_one_add_mul_comm, Matrix.mul_assoc, f.l, Matrix.mul_one, dg, diagonal_mul_diagonal,
    ← diagonal_one, diagonal_add, det_diagonal]
  norm_cast
  have e := sum_ex (N := N) (by omega) H fun _ => 1
  simp only [one_mul] at e
  rw [← e, ← Equiv.sum_comp Fin.revPerm, mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun a _ => ?_
  rw [← Real.exp_add, wl, Fin.revPerm_apply]
  by_cases q : (a : ℕ) < r
  · rw [ex_ge H (by rw [Fin.val_rev]; omega)]; simp [(Real.exp_pos _).le]
  · rw [ex_ge H (m := a) (by omega), two_mul]; simp
def sz (H : Fin r → ℝ) : ℝ := ∑ i, al i H
theorem sz_nonneg {H : Fin r → ℝ} (h : InPositiveChamber H) : 0 ≤ sz H := sum_nonneg fun i _ => cham_iff_al_nonneg.1 h i
theorem le_sz {H : Fin r → ℝ} (h : InPositiveChamber H) (i) : H i ≤ sz H := by
  conv_lhs => rw [← sum_simpleRoot_smul_coweight H]
  rw [Finset.sum_apply]
  refine sum_le_sum fun j _ => ?_
  have := cham_iff_al_nonneg.1 h j
  simp only [om, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [this]
theorem norm_le_sz {H : Fin r → ℝ} (h : InPositiveChamber H) : ‖H‖ ≤ sz H :=
  (pi_norm_le_iff_of_nonneg (sz_nonneg h)).2 fun i => by rw [Real.norm_of_nonneg (h.2 i)]; exact le_sz h i
theorem nrm_le (f : Fr S r η U) {g : UC S} {H : Fin r → ℝ} (h : InPositiveChamber H)
    (e : (mat g)ᴴ * mat g = U * (dg N H * dg N H) * Uᴴ) :
    nrm g ≤ (1 + Fintype.card ι * (Fintype.card ι * (N + 1))) * Real.exp (sz H) := by
  have t := congrArg trace e
  rw [trace_mul_comm (U * _), f.can, dg, diagonal_mul_diagonal, trace_diagonal] at t
  simp only [trace, Matrix.diag, mul_apply, conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at t
  norm_cast at t
  have o : 1 ≤ Real.exp (sz H) := Real.one_le_exp (sz_nonneg h)
  have b : ∀ i j, ‖mat g i j‖ ≤ (N + 1) * Real.exp (sz H) := fun i j => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine ((single_le_sum (f := fun i => ‖mat g i j‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)).trans
      (single_le_sum (f := fun j => ∑ i, ‖mat g i j‖ ^ 2) (fun _ _ => by positivity) (mem_univ j))).trans ?_
    rw [t]
    refine (sum_le_card_nsmul _ _ (Real.exp (sz H) ^ 2) fun a _ => ?_).trans ?_
    · have : wl H a ≤ sz H := by
        have := ex_nonneg h a
        have : ex H a.rev ≤ sz H := by unfold ex; split_ifs; exacts [le_sz h _, sz_nonneg h]
        rw [wl]; linarith
      rw [sq]; gcongr
    · simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; gcongr; nlinarith [N.cast_nonneg (α := ℝ)]
  rw [nrm, add_mul, one_mul]
  refine add_le_add o ((sum_le_card_nsmul _ _ _ fun i _ => sum_le_card_nsmul _ _ _ fun j _ => b i j).trans ?_)
  simp [mul_assoc]
theorem exists_cartan_decomposition_norm_le (hS : IsHermitianInvolution S) (hr : 2 * r ≤ N) (f : Fr S r η U) (fr : ∀ Y : Matrix ι ι ℂ, Y.IsHermitian → S * Y = -(Y * S) →
      ∃ (U : Matrix ι (Fin N) ℂ) (β : Fin r → ℝ), InPositiveChamber β ∧ Fr S r η U ∧ Y * U = U * diagonal fun a : Fin N => (wl β a : ℂ))
    (g : UC S) : ∃ k ∈ RealUnitaryMaximalCompact S, ∃ k' ∈ RealUnitaryMaximalCompact S, ∃ H, InPositiveChamber H ∧ g = k * aH hS f H * k' ∧
      nrm g ≤ (1 + Fintype.card ι * (Fintype.card ι * (N + 1))) * Real.exp (sz H) := by
  have SS : ∀ X : Matrix ι ι ℂ, S * (S * X) = X := fun X => by rw [← Matrix.mul_assoc, hS.2, Matrix.one_mul]
  set P := (mat g)ᴴ * mat g with hP
  have PH : Pᴴ = P := by simp [hP]
  have PP : P * (S * P * S) = 1 := by
    have a : mat g * S * (mat g)ᴴ = S := g.2
    have b := mat_S hS g
    calc _ = S * (S * (mat g)ᴴ * (mat g * S * (mat g)ᴴ) * mat g) * S := by simp only [hP, Matrix.mul_assoc, SS]
      _ = 1 := by rw [a, b, Matrix.mul_one, hS.2]
  obtain ⟨V, β, hβ, f', e⟩ := fr (P - S * P * S) (by simp [IsHermitian, PH, hS.1.eq, Matrix.mul_assoc])
    (by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, SS, hS.2])
  let H : Fin r → ℝ := fun i => Real.arsinh (β i / 2) / 2
  have hH : InPositiveChamber H := ⟨fun i j l => by
      have := hβ.1 l
      exact div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.2 (by linarith)) (by norm_num),
    fun i => div_nonneg (Real.arsinh_nonneg_iff.2 (by linarith [hβ.2 i])) (by norm_num)⟩
  have eH : ∀ m, Real.sinh (ex H m + ex H m) = ex β m / 2 := fun m => by
    unfold ex; split_ifs <;> simp [H]
  have eD : ∀ a : Fin N, Real.exp (wl H a) * Real.exp (wl H a) * (Real.exp (wl H a) * Real.exp (wl H a) - wl β a) = 1 :=
    fun a => by
    have : Real.sinh (wl H a + wl H a) = wl β a / 2 := by
      unfold wl
      by_cases q : (a : ℕ) < r
      · rw [ex_ge H (by rw [Fin.val_rev]; omega), ex_ge β (by rw [Fin.val_rev]; omega), zero_sub, ← neg_add,
          Real.sinh_neg, eH]; ring
      · rw [ex_ge H (m := a) (by omega), ex_ge β (m := a) (by omega), sub_zero, eH, sub_zero]
    rw [Real.sinh_eq, Real.exp_neg] at this
    rw [← Real.exp_add]
    have p := Real.exp_pos (wl H a + wl H a)
    generalize Real.exp (wl H a + wl H a) = x at this p
    field_simp at this; linarith
  set D := dg N H * dg N H with hD
  have DD : (D - diagonal fun a => (wl β a : ℂ)) * D = 1 := by
    rw [hD, dg, diagonal_mul_diagonal, diagonal_sub, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a; rw [mul_comm]; exact_mod_cast eD a
  have z : P * (P * V - V * D) * D + (P * V - V * D) = 0 := by
    generalize (diagonal fun a : Fin N => (wl β a : ℂ)) = B at e DD
    have e1 := congrArg (fun X : Matrix ι (Fin N) ℂ => P * X) e
    simp only [Matrix.sub_mul, Matrix.mul_sub] at e1
    rw [← Matrix.mul_assoc P (S * P * S), PP, Matrix.one_mul, sub_eq_iff_eq_add] at e1
    have e2 : P * (V * ((D - B) * D)) = P * V := by rw [DD, Matrix.mul_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.add_mul, Matrix.mul_assoc] at e2 ⊢
    rw [← e2]; abel
  have e3 : P * V - V * D = 0 := by
    generalize P * V - V * D = Δ at z
    have t := congrArg (fun X => trace (Δᴴ * X)) z
    have t1 : trace (Δᴴ * (P * Δ * D)) = trace ((mat g * Δ * dg N H)ᴴ * (mat g * Δ * dg N H)) := by
      simp only [hP, hD, conjTranspose_mul, dg_conjTranspose, Matrix.mul_assoc]
      rw [trace_mul_comm (dg N H)]; simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_add, trace_add, t1, Matrix.mul_zero, trace_zero] at t
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 ((add_eq_zero_iff_of_nonneg
      (posSemidef_conjTranspose_mul_self _).trace_nonneg (posSemidef_conjTranspose_mul_self _).trace_nonneg).1 t).2
  have e4 : P = V * D * Vᴴ := by rw [← sub_eq_zero.1 e3, Matrix.mul_assoc, f'.r', Matrix.mul_one]
  let k' := mkU hS _ (f.mem f' 0)
  have mk : mat k' = U * Vᴴ := by show U * dg N 0 * Vᴴ = _; rw [dg_zero_eq_one, Matrix.mul_one]
  have mm : (mat (aH hS f H * k'))ᴴ * mat (aH hS f H * k') = P := by
    simp only [e4, hD, mat_mul, mat_aH_eq_conj_dg, mk, conjTranspose_mul, conjTranspose_conjTranspose, dg_conjTranspose, Matrix.mul_assoc, f.can]
  refine ⟨g * (aH hS f H * k')⁻¹, Subgroup.subset_closure (mul_eq_one_comm.1 ?_), k', Subgroup.subset_closure ?_, H, hH,
    by group, nrm_le f' hH e4⟩
  · generalize aH hS f H * k' = m at mm
    calc _ = (mat m⁻¹)ᴴ * P * mat m⁻¹ := by simp only [hP, mat_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = (mat m * mat m⁻¹)ᴴ * (mat m * mat m⁻¹) := by simp only [← mm, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [mat_inv]
  · show mat k' * (mat k')ᴴ = 1
    simp only [mk, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, f'.can, f.r']
end UnitaryWhittaker.Hs
end
end
