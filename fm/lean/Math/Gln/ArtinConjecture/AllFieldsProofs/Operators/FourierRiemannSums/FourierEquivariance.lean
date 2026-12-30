import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.Stabilisation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.TranslationDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.TranslatedTestSets
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.ChangeOfVariablesInvertible
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing IsDedekindDomain
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
open ArtinAllFields ArtinAllFields.EF.Op ArtinAllFields.Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}

theorem riemann_eq_gridSum (𝔰 : Stage Q K F) (Y : Set (Mat K N N)) (l : SquareMatrix₁₃ N K) (m : ℕ) :
    riemann 𝔰 Y l m = gridSum 𝔰.j (fval 𝔰 Y l) m := by
  have hj𝕜 : (𝔰.j : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 𝔰.prime.ne_zero
  unfold riemann gridSum
  refine Finset.sum_congr rfl fun c _ => ?_
  change (if 𝔰.pt l (xi (gridPt 𝔰.j m fun d => (c d : ℕ))) ∈ Y then
    (𝔰.j : ℂ_[p]) ^ ((N : ℤ) * padicValRat 𝔰.j (Algebra.norm ℚ (xi (gridPt 𝔰.j m fun d => (c d : ℕ))).det) - (m : ℤ) * Fintype.card (Dir K N N)) *
      𝔰.e (Algebra.trace ℚ K (xi (gridPt 𝔰.j m fun d => (c d : ℕ)) * l).trace) else 0) = _
  unfold fval
  split_ifs
  · rw [zpow_sub₀ hj𝕜, _root_.zpow_neg]; ring
  · rw [mul_zero]

theorem norm_det_ne (g : GeneralLinearOver K N) : Algebra.norm ℚ g.val.det ≠ 0 :=
  (Algebra.norm_ne_zero_iff).2 (g.isUnit.map Matrix.detMonoidHom).ne_zero

theorem val_norm_inv (j : ℕ) [Fact j.Prime] (g : GeneralLinearOver K N) :
    padicValRat j (Algebra.norm ℚ g⁻¹.val.det) = - padicValRat j (Algebra.norm ℚ g.val.det) := by
  have e : Algebra.norm ℚ g.val.det * Algebra.norm ℚ g⁻¹.val.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, map_one]
  have := padicValRat.mul (p := j) (norm_det_ne g) (norm_det_ne g⁻¹)
  rw [e, padicValRat.one] at this
  omega

theorem fval_move (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) (γ : GeneralLinearOver K N × GeneralLinearOver K N)
    (l : SquareMatrix₁₃ N K) (q : Dir K N N → ℚ) :
    fval 𝔰 (move (wild p K)ᶜ γ '' Y) (γ.2.val * l * γ.1⁻¹.val) q =
      (𝔰.j : ℂ_[p]) ^ ((N : ℤ) * (padicValRat 𝔰.j (Algebra.norm ℚ γ.1.val.det) + padicValRat 𝔰.j (Algebra.norm ℚ γ.2⁻¹.val.det))) *
        fval 𝔰 Y l (twoSidedMulCoordinateMatrix γ.1⁻¹.val γ.2.val *ᵥ q) := by
  haveI : Fact 𝔰.j.Prime := ⟨𝔰.prime⟩
  have hj𝕜 : (𝔰.j : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 𝔰.prime.ne_zero
  obtain ⟨m₀, hsl⟩ := slice_uniform 𝔰 h
  have hx := xi_bmat_mulVec γ.1⁻¹.val γ.2.val q
  unfold fval
  rw [hx, pt_mem_move]
  split_ifs with hP
  · have h1 : γ.1.val * γ.1⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 : γ.2.val * γ.2⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1' : γ.1⁻¹.val * γ.1.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hξ : xi q = γ.1.val * (γ.1⁻¹.val * xi q * γ.2.val) * γ.2⁻¹.val := by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]; rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    have hη := (hsl l _ hP).1
    have hdet : Algebra.norm ℚ (xi q).det = Algebra.norm ℚ γ.1.val.det * Algebra.norm ℚ (γ.1⁻¹.val * xi q * γ.2.val).det *
        Algebra.norm ℚ γ.2⁻¹.val.det := by
      conv_lhs => rw [hξ]
      rw [det_mul, det_mul, map_mul, map_mul]
    have hv : padicValRat 𝔰.j (Algebra.norm ℚ (xi q).det) = padicValRat 𝔰.j (Algebra.norm ℚ γ.1.val.det) +
        padicValRat 𝔰.j (Algebra.norm ℚ (γ.1⁻¹.val * xi q * γ.2.val).det) + padicValRat 𝔰.j (Algebra.norm ℚ γ.2⁻¹.val.det) := by
      rw [hdet, padicValRat.mul (mul_ne_zero (norm_det_ne _) ((Algebra.norm_ne_zero_iff).2 hη)) (norm_det_ne _),
        padicValRat.mul (norm_det_ne _) ((Algebra.norm_ne_zero_iff).2 hη)]
    have htr : (xi q * (γ.2.val * l * γ.1⁻¹.val)).trace = (γ.1⁻¹.val * xi q * γ.2.val * l).trace := by
      conv_lhs => rw [hξ]
      rw [show γ.1.val * (γ.1⁻¹.val * xi q * γ.2.val) * γ.2⁻¹.val * (γ.2.val * l * γ.1⁻¹.val) =
          γ.1.val * ((γ.1⁻¹.val * xi q * γ.2.val) * l * γ.1⁻¹.val) by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc γ.2⁻¹.val γ.2.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]]
      rw [trace_mul_comm, Matrix.mul_assoc, h1', Matrix.mul_one]
    rw [hv, htr, ← mul_assoc, ← zpow_add₀ hj𝕜]
    congr 2
    ring
  · rw [mul_zero]

theorem fourier_move_eq (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) (γ : GeneralLinearOver K N × GeneralLinearOver K N)
    (l : SquareMatrix₁₃ N K) : 𝔰.fourier (move (wild p K)ᶜ γ '' Y) (γ.2.val * l * γ.1⁻¹.val) = 𝔰.fourier Y l := by
  haveI : Fact 𝔰.j.Prime := ⟨𝔰.prime⟩
  have hj𝕜 : (𝔰.j : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 𝔰.prime.ne_zero
  have h' := isTest_move 𝔰 h γ
  obtain ⟨m₀, hgood⟩ := core 𝔰 h l
  have hB : (twoSidedMulCoordinateMatrix γ.1⁻¹.val γ.2.val).det ≠ 0 := by
    rw [det_twoSidedMulCoordinateMatrix, map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (norm_det_ne _)) (pow_ne_zero _ (norm_det_ne _))
  obtain ⟨m₁, -, hc⟩ := changeOfVariables_of_det_ne_zero 𝔰.prime hj𝕜 (twoSidedMulCoordinateMatrix γ.1⁻¹.val γ.2.val) hB (fval 𝔰 Y l) m₀ hgood
  obtain ⟨m, hm, e1, e2⟩ := ((eventually_ge_atTop m₁).and
    ((fourier_spec 𝔰 h' (γ.2.val * l * γ.1⁻¹.val)).and (fourier_spec 𝔰 h l))).exists
  apply Subtype.ext
  rw [e1, e2, riemann_eq_gridSum, riemann_eq_gridSum]
  have hsum : gridSum 𝔰.j (fval 𝔰 (move (wild p K)ᶜ γ '' Y) (γ.2.val * l * γ.1⁻¹.val)) m =
      (𝔰.j : ℂ_[p]) ^ ((N : ℤ) * (padicValRat 𝔰.j (Algebra.norm ℚ γ.1.val.det) + padicValRat 𝔰.j (Algebra.norm ℚ γ.2⁻¹.val.det))) *
        gridSum 𝔰.j (fun q => fval 𝔰 Y l (twoSidedMulCoordinateMatrix γ.1⁻¹.val γ.2.val *ᵥ q)) m := by
    unfold gridSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fval_move 𝔰 h γ l]; ring
  rw [hsum, hc m hm, ← mul_assoc, ← zpow_add₀ hj𝕜, det_twoSidedMulCoordinateMatrix, map_mul, map_pow, map_pow,
    padicValRat.mul (pow_ne_zero _ (norm_det_ne _)) (pow_ne_zero _ (norm_det_ne _)),
    padicValRat.pow (q := Algebra.norm ℚ γ.1⁻¹.val.det), padicValRat.pow (q := Algebra.norm ℚ γ.2.val.det),
    val_norm_inv 𝔰.j γ.1, val_norm_inv 𝔰.j γ.2]
  rw [show (N : ℤ) * (padicValRat 𝔰.j (Algebra.norm ℚ γ.1.val.det) + -padicValRat 𝔰.j (Algebra.norm ℚ γ.2.val.det)) +
      ((N : ℤ) * -padicValRat 𝔰.j (Algebra.norm ℚ γ.1.val.det) + (N : ℤ) * padicValRat 𝔰.j (Algebra.norm ℚ γ.2.val.det)) = 0 by ring,
    zpow_zero, one_mul]

end ArtinAllFieldsProofs.AdelicMatrixGridSums
