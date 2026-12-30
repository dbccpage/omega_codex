import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSectionProperties
import Gln.AbelianVarieties.MumfordTate.ThetaModels.AbelianVarieties.SiegelSet.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g : ℕ}

open Abc.ThetaFunction Bridge Abc.ThetaBound

theorem projectiveImmersionSiegel_holds (g : ℕ) : ProjectiveImmersionSiegel g := fun U W c hU h0 hW h k =>
  deriv_eq_zero_of_deriv_realTheta hU hW h h0 (c := c) fun a ⟨N, l, N0, e⟩ => by
    obtain ⟨l, rfl⟩ := splitVector_surjective l
    have n : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N0
    obtain rfl : a = sp (rr N l) := by
      rw [← inv_smul_smul₀ n a, e]
      ext i <;> simp [sp, rr, latticeVector, div_eq_inv_mul]
    rw [← theta_eq_realTheta_split (h 0 h0), ← k N l N0]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.mem_of_superset (hU.mem_nhds h0) fun t ht => (theta_eq_realTheta_split (h t ht) _).symm)

variable {Ω u v A B : Mat ℂ g} {β γ : Mat ℤ (g + g)}

theorem isSymplectic_block {P Q R S : Mat ℤ g} (h₁ : Pᵀ * R = Rᵀ * P) (h₂ : Qᵀ * S = Sᵀ * Q)
    (h₃ : Pᵀ * S = 1 + Rᵀ * Q) : IsSymplecticMatrix (blk P Q R S) := by
  have h₄ := congrArg transpose h₃
  simp only [transpose_mul, transpose_add, transpose_one, transpose_transpose] at h₄
  unfold IsSymplecticMatrix blk StandardAlternatingMatrix₂
  simp only [reindex_apply, transpose_submatrix, submatrix_mul_equiv]
  congr 1
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [h₁, h₂, h₃, h₄]

theorem Act.far_eq (h : Act β Ω u A) : NormalizedPeriodMatrix Ω * β.map (Int.castRingHom ℂ) = A * NormalizedPeriodMatrix u := h.2.2.2

theorem Act.far_blocks {P Q R S : Mat ℤ g} (h : Act (blk P Q R S) Ω u A) :
    Ω * P.map (↑) + R.map (↑) = A * u ∧ Ω * Q.map (↑) + S.map (↑) = A := by
  have e := h.far_eq
  constructor
  · rw [← submatrix_mul_periodMatrix_castAdd A, ← e]
    ext i j
    change _ = ∑ k, NormalizedPeriodMatrix Ω i k * ((blk P Q R S k _ : ℤ) : ℂ)
    simp [mul_apply, Fin.sum_univ_add, blk, one_apply, -Fin.natAdd_eq_addNat]
  · rw [← submatrix_mul_periodMatrix_natAdd A u, ← e]
    ext i j
    change _ = ∑ k, NormalizedPeriodMatrix Ω i k * ((blk P Q R S k _ : ℤ) : ℂ)
    simp [mul_apply, Fin.sum_univ_add, blk, one_apply, -Fin.natAdd_eq_addNat]

theorem far_act (h : Sieg Ω) (hβ : IsSymplecticMatrix β) : ∃ u A, Act β Ω u A := by
  obtain ⟨k, hk, rfl⟩ := h.exists_frame
  have u : InU (cx k) := ⟨k, hk, Sim.refl _⟩
  have u' := u.mul (hβ.map (Int.castRingHom ℝ))
  obtain ⟨A, hA, e⟩ := u.factor
  obtain ⟨A', hA', e'⟩ := u'.factor
  refine ⟨_, A⁻¹ * A', h, u'.sieg, (isUnit_nonsing_inv_iff.2 hA).mul hA', ?_⟩
  rw [Matrix.mul_assoc, ← e', ← Matrix.mul_assoc _ (cx k), e, Matrix.mul_assoc A,
    ← Matrix.mul_assoc A⁻¹, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA), Matrix.one_mul]
  congr 1

theorem Act.far_trans (h : Act β Ω u A) (k : Act γ u v B) : Act (β * γ) Ω v (A * B) := by
  refine ⟨h.1, k.2.1, h.2.2.1.mul k.2.2.1, ?_⟩
  rw [Matrix.mul_assoc, ← k.far_eq, ← Matrix.mul_assoc, ← h.far_eq, Matrix.mul_assoc]
  rw [← Matrix.map_mul]
  rfl

theorem far_herm (h : Sieg Ω) : NormalizedPeriodMatrix Ω * StandardAlternatingMatrix₂ ℂ g * (NormalizedPeriodMatrix Ω)ᴴ = (2 * I) • cx (Ω.map im) := by
  rw [mul_symplecticMatrix_mul_conjTranspose, ← Matrix.one_mul (NormalizedPeriodMatrix Ω), submatrix_mul_periodMatrix_castAdd,
    submatrix_mul_periodMatrix_natAdd]
  ext i j
  apply Complex.ext <;> simp [cx, h.1.apply i j, ← two_mul]

theorem Act.far_im (h : Act β Ω u A) (hβ : IsSymplecticMatrix β) : cx (Ω.map im) = A * cx (u.map im) * Aᴴ := by
  have s : β.map (Int.castRingHom ℂ) * StandardAlternatingMatrix₂ ℂ g * (β.map (Int.castRingHom ℂ))ᴴ = StandardAlternatingMatrix₂ ℂ g := by
    refine Eq.trans ?_ (hβ.map (Int.castRingHom ℂ)).transpose
    congr 1
    ext
    simp
  apply smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
  simp only
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← far_herm h.1, ← far_herm h.2.1]
  conv_lhs => rw [← s]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ _ (NormalizedPeriodMatrix Ω)ᴴ, ← conjTranspose_mul, h.far_eq, conjTranspose_mul]
  simp only [← Matrix.mul_assoc]

theorem Act.far_det (h : Act β Ω u A) (hβ : IsSymplecticMatrix β) :
    (Ω.map im).det = normSq A.det * (u.map im).det := by
  have e := congrArg det (h.far_im hβ)
  have c : ∀ Y : Mat ℝ g, (cx Y).det = Y.det := fun Y => (ofRealHom.map_det Y).symm
  rw [det_mul, det_mul, det_conjTranspose, c, c] at e
  apply ofReal_injective
  rw [e, ofReal_mul, ← mul_conj, mul_right_comm]
  rfl

theorem far_bound (h : Sieg Ω) : ∃ T : ℝ, ∀ β u A, Act β Ω u A → IsSymplecticMatrix β →
    HermiteReduced (u.map im) → (u.map im).det ≤ T := by
  let L : (Fin (g + g) → ℝ) →ₗ[ℝ] Fin g → ℂ :=
    { toFun := fun x => NormalizedPeriodMatrix Ω *ᵥ rc x
      map_add' := fun x y => by rw [← mulVec_add]; congr 1; ext; simp [rc]
      map_smul' := fun c x => by rw [← mulVec_smul]; congr 1; ext; simp [rc] }
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 h.mulVec_bijective.1)
  set T : ℝ := (g + 1).factorial * ∑ j, (Ω j j).im
  refine ⟨_, fun β u A a hβ r => (le_abs_self _).trans (Matrix.det_le (abv := AbsoluteValue.abs)
    (x := g * (K ^ 2 * T)) fun l i => (r.size l i).trans ?_)⟩
  have y0 : ∀ i, 0 < u.map im i i := fun i => a.2.1.2.diag_pos
  gcongr
  have c : L (zr fun s => β s (Fin.natAdd g i)) = fun j => A j i := by
    funext j
    rw [← mul_periodMatrix_natAdd A u, ← a.far_eq]
    rfl
  have n : ‖fun j => A j i‖ ≤ √(T / u.map im i i) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le ?_
    have q : ∀ x : Fin g → ℝ, u.map im i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ u.map im *ᵥ x) :=
      fun x => (Finset.single_le_sum (f := fun i => u.map im i i * x i ^ 2)
        (fun i _ => mul_nonneg (y0 i).le (sq_nonneg _)) (Finset.mem_univ i)).trans (r.form x)
    have e : (Ω j j).im = (fun i => (A j i).re) ⬝ᵥ u.map im *ᵥ (fun i => (A j i).re) +
        (fun i => (A j i).im) ⬝ᵥ u.map im *ᵥ fun i => (A j i).im := by
      have := congrArg (fun M => (M j j).re) (a.far_im hβ)
      rw [dotProduct_mulVec, dotProduct_mulVec]
      simpa [cx, mul_apply, dotProduct, vecMul, Finset.sum_add_distrib] using this
    have s : (Ω j j).im ≤ ∑ j, (Ω j j).im := Finset.single_le_sum (f := fun j => (Ω j j).im)
      (fun j _ => (h.2.diag_pos (i := j)).le) (Finset.mem_univ j)
    rw [le_div_iff₀ (y0 i), Complex.sq_norm, normSq_apply]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s (by positivity))
    rw [e]
    linarith [q fun i => (A j i).re, q fun i => (A j i).im]
  obtain ⟨s, hs⟩ : ∃ s, β s (Fin.natAdd g i) ≠ 0 := by
    by_contra! z
    exact ((isUnit_iff_isUnit_det _).1 hβ.isUnit).ne_zero (det_eq_zero_of_column_eq_zero _ z)
  have o : (1 : ℝ) ≤ K * √(T / u.map im i i) := by
    have := hK.le_mul_norm (map_zero L) (zr fun s => β s (Fin.natAdd g i))
    rw [c] at this
    refine le_trans ?_ ((norm_le_pi_norm _ s).trans (this.trans (by gcongr)))
    rw [zr, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hs
  have T0 : 0 ≤ T := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => (h.2.diag_pos (i := j)).le)
  have := one_le_pow₀ (n := 2) o
  rwa [mul_pow, Real.sq_sqrt (div_nonneg T0 (y0 i).le), ← mul_div_assoc, one_le_div (y0 i)] at this

theorem far_normal (h : Sieg Ω) : ∃ β u A, Act β Ω u A ∧ IsSymplecticMatrix β ∧ (∀ i j, |(u i j).re| ≤ 1 / 2) ∧
    HermiteReduced (u.map im) ∧ (u.map im).det = (Ω.map im).det := by
  obtain ⟨⟨U, V, e, e'⟩, hU⟩ := exists_hermiteReduced h.2
  have s : IsSymplecticMatrix (blk U 0 0 Vᵀ) := isSymplectic_block (by simp) (by simp) (by simp [← transpose_mul, e'])
  obtain ⟨W, A, a⟩ := far_act h s
  have s' : IsSymplecticMatrix (blk 1 0 (of fun i j => -round (W i j).re) 1) :=
    isSymplectic_block (by ext i j; simp [a.2.1.1.apply i j]) (by simp) (by simp)
  obtain ⟨u, B, b⟩ := far_act a.2.1 s'
  obtain ⟨a₁, rfl⟩ := a.far_blocks
  obtain ⟨b₁, rfl⟩ := b.far_blocks
  have u₁ : ∀ i j, u i j = W i j - round (W i j).re := fun i j => by
    simpa [sub_eq_add_neg] using (congrFun (congrFun b₁ i) j).symm
  have m : (U.map ((↑) : ℤ → ℂ))ᵀ * Vᵀ.map (↑) = 1 := by
    refine (Matrix.map_mul (f := Int.castRingHom ℂ) (L := Uᵀ) (M := Vᵀ)).symm.trans ?_
    simp [← transpose_mul, e']
  have w : W = (U.map (↑))ᵀ * Ω * U.map (↑) := by
    simpa [← Matrix.mul_assoc, m] using (congrArg ((U.map ((↑) : ℤ → ℂ))ᵀ * ·) a₁).symm
  have y : u.map im = inBasis ⟨U, V, e, e'⟩ (Ω.map im) := by
    ext i j
    simp [u₁, w, inBasis, mul_apply]
  refine ⟨_, u, _, a.far_trans b, s.mul s', fun i j => ?_, y ▸ hU, ?_⟩
  · simpa [u₁] using abs_sub_round (W i j).re
  · have d := Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ e))
    rw [y, inBasis, det_mul, det_mul, det_transpose, mul_right_comm, ← Int.cast_det,
      ← Int.cast_mul, d]
    simp

theorem far_invert (h : Sieg Ω) (i) : ∃ β u A, Act β Ω u A ∧ IsSymplecticMatrix β ∧ A.det = Ω i i := by
  have s : IsSymplecticMatrix (blk (1 - single i i 1) (single i i 1) (-single i i 1) (1 - single i i (1 : ℤ))) :=
    isSymplectic_block (by simp [sub_mul, mul_sub]) (by simp [sub_mul, mul_sub])
      (by simp [sub_mul, mul_sub, ← sub_eq_add_neg])
  obtain ⟨u, A, a⟩ := far_act h s
  refine ⟨_, u, A, a, s, ?_⟩
  have e : A = (1 : Mat ℂ g).updateCol i fun j => Ω j i := by
    rw [← a.far_blocks.2]
    ext j k
    by_cases hj : i = j <;> by_cases hk : i = k <;>
      simp [mul_apply, single_apply, one_apply, updateCol_apply, eq_comm (b := i), hj, hk] <;>
      simp_all [eq_comm]
  rw [e, ← cramer_apply, cramer_one]
  rfl

theorem hasRed (g : ℕ) : HasRed g (2 + g + (g + 1).factorial) := fun Ω h => by
  obtain ⟨T, hT⟩ := far_bound h
  let D := {t | ∃ β u A, Act β Ω u A ∧ IsSymplecticMatrix β ∧ (∀ i j, |(u i j).re| ≤ 1 / 2) ∧
    HermiteReduced (u.map im) ∧ (u.map im).det = t}
  have bd : BddAbove D := ⟨T, fun _ ⟨β, u, A, a, s, _, r, e⟩ => e ▸ hT β u A a s r⟩
  have p : 0 < sSup D := h.2.det_pos.trans_le (le_csSup bd (far_normal h))
  obtain ⟨_, ⟨β, u, A, a, s, re, r, rfl⟩, big⟩ :=
    exists_lt_of_lt_csSup (s := D) ⟨_, far_normal h⟩ (half_lt_self p)
  have half : ∀ i, 1 / 2 ≤ (u i i).im := fun i => by
    by_contra! n
    obtain ⟨β₁, u₁, A₁, a₁, s₁, d⟩ := far_invert a.2.1 i
    obtain ⟨β₂, u₂, A₂, a₂, s₂, k⟩ := far_normal a₁.2.1
    have le := le_csSup bd ⟨_, _, _, (a.far_trans a₁).far_trans a₂, (s.mul s₁).mul s₂, k⟩
    have y : 0 < (u i i).im := a.2.1.2.diag_pos (i := i)
    have q : normSq (u i i) ≤ 1 / 2 := by
      rw [normSq_apply]
      nlinarith [abs_le.1 (re i i)]
    rw [a₁.far_det s₁, d] at big
    nlinarith [a₁.2.1.2.det_pos]
  have g0 : (0 : ℝ) ≤ g := by positivity
  have f0 : (0 : ℝ) ≤ (g + 1).factorial := by positivity
  refine ⟨β, u, A, s, ⟨a.2.1, fun i j => by linarith [re i j],
    fun i => by nlinarith [half i], fun i j => ?_, fun x => ?_⟩, a⟩
  · have : |(u i j).im| ≤ g * (u j j).im := r.size i j
    nlinarith [half j]
  · have p : 0 ≤ x ⬝ᵥ u.map im *ᵥ x := by
      simpa using a.2.1.2.posSemidef.dotProduct_mulVec_nonneg x
    exact (r.form x).trans (by nlinarith)

end MumfordTateTateForms.AH
