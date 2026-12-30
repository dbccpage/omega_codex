import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ProductCoefficientSystem
section
open scoped Matrix Topology Classical Matrix.Norms.Operator
open Matrix MeasureTheory Filter NormedSpace
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
variable {I : Type} [Fintype I]
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ
abbrev G2 (I : Type) : Type := I → GL (Fin 2) ℂ
def ut (I : Type) [Fintype I] : Submodule ℝ (I → M2) where
  carrier := {Z | ∀ i, Z i 1 0 = 0}
  add_mem' := fun {a b} ha hb i => by simp [ha i, hb i]
  zero_mem' := fun i => by simp
  smul_mem' := fun c x hx i => by simp [hx i]
theorem mem_upperTriangularMatrices {Z : I → M2} : Z ∈ ut I ↔ ∀ i, Z i 1 0 = 0 := Iff.rfl
theorem mul_mem_upperTriangularMatrices {Z W : I → M2} (h : Z ∈ ut I) (k : W ∈ ut I) : Z * W ∈ ut I := fun i => by
  have h1 := h i; have h2 := k i
  simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
theorem one_mem_upperTriangularMatrices : (1 : I → M2) ∈ ut I := fun i => by simp
theorem pow_mem_upperTriangularMatrices {Z : I → M2} (h : Z ∈ ut I) (n : ℕ) : Z ^ n ∈ ut I := by
  induction n with
  | zero => simpa using one_mem_upperTriangularMatrices
  | succ n ih => rw [pow_succ]; exact mul_mem_upperTriangularMatrices ih h
theorem exp_mem_upperTriangularMatrices {Z : I → M2} (h : Z ∈ ut I) : exp Z ∈ ut I := by
  have hc : IsClosed ((ut I : Submodule ℝ (I → M2)) : Set (I → M2)) := Submodule.closed_of_finiteDimensional _
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z).tendsto_sum_nat
  refine hc.mem_of_tendsto hs (Eventually.of_forall fun n => ?_)
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pow_mem_upperTriangularMatrices h k)
theorem lowerLeft_eq_zero_of_mul_eq_one (a b : M2) (h1 : a 1 0 = 0) (h3 : a * b = 1) : b 1 0 = 0 := by
  have e1 := congrFun (congrFun h3 1) 0
  have e2 := congrFun (congrFun h3 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, Matrix.one_apply] at e1 e2
  simp at e1 e2
  rcases e1 with e1 | e1
  · exact absurd e1 (by rintro e; simp [e] at e2)
  · exact e1
def pB (I : Type) [Fintype I] : Subgroup (G2 I) where
  carrier := {x | ∀ i, (x i).val 1 0 = 0}
  mul_mem' := fun {a b} ha hb i => by
    have h1 := ha i; have h2 := hb i
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
  one_mem' := fun i => by simp
  inv_mem' := fun {x} hx i => lowerLeft_eq_zero_of_mul_eq_one _ _ (hx i) (Units.mul_inv _)
theorem mem_borelSubgroup {x : G2 I} : x ∈ pB I ↔ ∀ i, (x i).val 1 0 = 0 := Iff.rfl
def dg (I : Type) : I → M2 := fun _ => Matrix.diagonal ![1, -1]
theorem diagGenerator_mem_upperTriangularMatrices : dg I ∈ ut I := fun i => by simp [dg]
theorem exp_smul_diagGenerator (t : ℝ) (i : I) : (exp (t • dg I)) i = Matrix.diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)] := by
  refine (Pi.coe_exp _ _).trans ?_
  have : (t • dg I) i = Matrix.diagonal ![(t : ℂ), -(t : ℂ)] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [dg]
  rw [this]
  refine (Matrix.exp_diagonal _).trans ?_
  congr 1
  ext a
  refine (Pi.coe_exp _ _).trans ?_
  fin_cases a <;> simp [Complex.ofReal_exp, ← Complex.exp_eq_exp_ℂ]
theorem uni_diag (a : M2) (h1 : a 1 0 = 0) (h : aᴴ * a = 1) : a 0 1 = 0 := by
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h1] at e0 e1
  rcases e1 with e1 | e1
  · simp [e1] at e0
  · exact e1
theorem frob_eq (Z H : M2) (hZ : Z 1 0 = 0) (hH : Hᴴ = H) (hW : (Z - H)ᴴ = -(Z - H)) :
    (Hᴴ * H).trace.re = (Z 0 0).re ^ 2 + (Z 1 1).re ^ 2 + Complex.normSq (Z 0 1) / 2 := by
  have hE : ∀ a b, H a b = (Z a b + star (Z b a)) / 2 := fun a b => by
    have e1 := congrFun (congrFun hW a) b
    have e2 := congrFun (congrFun hH a) b
    have e3 := congrFun (congrFun hH b) a
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, star_sub] at e1 e2 e3
    rw [e2] at e1
    linear_combination (-1 / 2) * e1
  rw [hH]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hE, hZ]
  simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.div_re]
  ring
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (G2 I)] [LG (G2 I)]
structure Hyp (S : Sym (G2 I) (I → M2) ι κ) : Prop where
  K : ∀ k, k ∈ S.K ↔ ∀ i, (k i).valᴴ * (k i).val = 1
  r : ∀ x i, S.r x i = (x i).val
  top : S.g = ⊤
  lie : MatrixLieAlgebraData (I := I) S
variable {S : Sym (G2 I) (I → M2) ι κ} (h : Hyp S)
include h
theorem rep_mem_upperTriangularMatrices_of_mem_borel {x : G2 I} (hx : x ∈ pB I) : S.r x ∈ ut I := fun i => by rw [h.r]; exact hx i
theorem ex_mem (Z : S.g) (hZ : Z.1 ∈ ut I) (t : ℝ) : S.ex Z t ∈ pB I := fun i => by
  rw [← h.r, S.r_ex]; exact exp_mem_upperTriangularMatrices (Submodule.smul_mem _ t hZ) i
theorem mem_g (Z : I → M2) : Z ∈ S.g := by rw [h.top]; trivial
def A0g : S.g := ⟨dg I, mem_g h _⟩
theorem diagGenerator_mem_range_hermitianVector : dg I ∈ Set.range (noncompactCombination S) := (h.lie.herm _).2 ⟨mem_g h _, fun i => by
  ext a b; fin_cases a <;> fin_cases b <;> simp [dg]⟩
theorem r_ex_A0 (t : ℝ) (i : I) : S.r (S.ex (A0g h) t) i =
    Matrix.diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)] := by
  rw [S.r_ex]; exact exp_smul_diagGenerator t i
theorem ex_A0 (t : ℝ) (i : I) : (S.ex (A0g h) t i).val =
    Matrix.diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)] := by
  rw [← h.r]; exact r_ex_A0 h t i
theorem ctr (t : ℝ) (ht : 0 ≤ t) (y y' : ι → ℝ) (Z : S.g) (hZ : Z.1 ∈ ut I) (h1 : InCompactLieAlgebra₂ S (Z.1 - noncompactCombination S y))
    (h2 : InCompactLieAlgebra₂ S (S.r (S.ex (A0g h) (-t)) * Z.1 * S.r (S.ex (A0g h) t) - noncompactCombination S y')) : y' ⬝ᵥ y' ≤ y ⬝ᵥ y := by
  obtain ⟨c, c0, hc⟩ := h.lie.nrm
  rw [hc y, hc y']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c0.le
  set W := S.r (S.ex (A0g h) (-t)) * Z.1 * S.r (S.ex (A0g h) t) with hWd
  have hW : W ∈ ut I := mul_mem_upperTriangularMatrices (mul_mem_upperTriangularMatrices (rep_mem_upperTriangularMatrices_of_mem_borel h (ex_mem h _ diagGenerator_mem_upperTriangularMatrices _)) hZ) (rep_mem_upperTriangularMatrices_of_mem_borel h (ex_mem h _ diagGenerator_mem_upperTriangularMatrices _))
  have herm : ∀ y i, (noncompactCombination S y i)ᴴ = noncompactCombination S y i := fun y => ((h.lie.herm _).1 ⟨y, rfl⟩).2
  have sk1 := ((h.lie.skew _).1 h1).2 i
  have sk2 := ((h.lie.skew _).1 h2).2 i
  rw [frob_eq (Z.1 i) _ (hZ i) (herm y i) sk1, frob_eq (W i) _ (hW i) (herm y' i) sk2]
  have hWi : W i = Matrix.diagonal ![(Real.exp (-t) : ℂ), (Real.exp (- -t) : ℂ)] * Z.1 i *
      Matrix.diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)] := by
    rw [hWd, Pi.mul_apply, Pi.mul_apply, r_ex_A0, r_ex_A0]
  have e0 : W i 0 0 = Z.1 i 0 0 := by
    rw [hWi]; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.exp_add]; simp
  have e1 : W i 1 1 = Z.1 i 1 1 := by
    rw [hWi]; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.exp_add]; simp
  have e2 : W i 0 1 = (Real.exp (-(2 * t)) : ℂ) * Z.1 i 0 1 := by
    rw [hWi]; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2; ring
  rw [e0, e1, e2, Complex.normSq_mul, Complex.normSq_ofReal]
  have : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 := Real.exp_pos (-(2 * t))
  have h3 := Complex.normSq_nonneg (Z.1 i 0 1)
  have : Real.exp (-(2 * t)) * Real.exp (-(2 * t)) ≤ 1 := by nlinarith
  nlinarith
def para (iw : ∀ x : G2 I, ∃ p ∈ pB I, ∃ k ∈ S.K, x = p * k) : ParabolicData S where
  P := pB I
  a := (diagGenerator_mem_range_hermitianVector h).choose
  A0 := A0g h
  hA := (diagGenerator_mem_range_hermitianVector h).choose_spec.symm
  mem := ex_mem h _ diagGenerator_mem_upperTriangularMatrices
  iw := iw
  cen := fun k hk hK t => S.emb.injective <| by
    rw [map_mul, map_mul]
    funext i
    have e0 := hk i
    have e1 := uni_diag _ e0 ((h.K k).1 hK i)
    rw [Pi.mul_apply, Pi.mul_apply, r_ex_A0, h.r]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul, e0, e1, mul_comm]
  lp := ut I
  lp_ex := fun Z hZ t => ex_mem h Z hZ t
  lie := fun y => by
    have herm := ((h.lie.herm _).1 ⟨y, rfl⟩).2
    set H := noncompactCombination S y
    refine ⟨⟨fun i => !![H i 0 0, 2 * H i 0 1; 0, H i 1 1], mem_g h _⟩, fun i => by simp, (h.lie.skew _).2 ⟨mem_g h _, fun i => ?_⟩⟩
    have e1 := congrFun (congrFun (herm i) 1) 0
    simp only [Matrix.conjTranspose_apply] at e1
    have e2 := congrFun (congrFun (herm i) 0) 1
    simp only [Matrix.conjTranspose_apply] at e2
    have e3 := congrFun (congrFun (herm i) 0) 0
    simp only [Matrix.conjTranspose_apply] at e3
    have e4 := congrFun (congrFun (herm i) 1) 1
    simp only [Matrix.conjTranspose_apply] at e4
    ext a b; fin_cases a <;> fin_cases b <;> simp [e1, e2, e3, e4] <;> ring
  ad := fun Z hZ t => mul_mem_upperTriangularMatrices (mul_mem_upperTriangularMatrices (rep_mem_upperTriangularMatrices_of_mem_borel h (ex_mem h _ diagGenerator_mem_upperTriangularMatrices _)) hZ) (rep_mem_upperTriangularMatrices_of_mem_borel h (ex_mem h _ diagGenerator_mem_upperTriangularMatrices _))
  kc := fun Z hZ hK => by
    funext i
    have e0 := hZ i
    have sk := ((h.lie.skew _).1 hK).2 i
    have e1 : Z.1 i 0 1 = 0 := by
      have := congrFun (congrFun sk 1) 0
      simp [e0] at this
      exact this
    show Z.1 i * dg I i = dg I i * Z.1 i
    ext a b; fin_cases a <;> fin_cases b <;> simp [dg, Matrix.mul_diagonal, Matrix.diagonal_mul, e0, e1]
  adK := fun m hm hK Z hZ => by
    have := mul_mem_upperTriangularMatrices (mul_mem_upperTriangularMatrices (rep_mem_upperTriangularMatrices_of_mem_borel h hm) hZ) (rep_mem_upperTriangularMatrices_of_mem_borel h ((pB I).inv_mem hm))
    exact this
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
open Matrix UnitaryBaseChange UnitaryBaseChange.Sy
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
variable {n : ℕ}
theorem det_exp_herm {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ = Y) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • Y)).det = Complex.exp (t * Y.trace) := by
  have hA : Y.IsHermitian := hY
  obtain ⟨U, hU, D, hD⟩ : ∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnit U ∧ ∃ D : Fin n → ℂ, Y = U * diagonal D * U⁻¹ := by
    have h1 : (hA.eigenvectorUnitary.1 : Matrix (Fin n) (Fin n) ℂ) * star hA.eigenvectorUnitary.1 = 1 :=
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
    refine ⟨hA.eigenvectorUnitary.1, ?_, RCLike.ofReal ∘ hA.eigenvalues, ?_⟩
    · refine (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one (star (hA.eigenvectorUnitary.1 : Matrix (Fin n) (Fin n) ℂ)).det ?_)
      rw [← Matrix.det_mul, h1, Matrix.det_one]
    · have := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      rw [Matrix.inv_eq_right_inv h1]
      exact this
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have e : (t : ℂ) • Y = U * diagonal (fun i => (t : ℂ) * D i) * U⁻¹ := by
    rw [hD, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h, diagonal]
  have tr : Y.trace = ∑ i, D i := by
    rw [hD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.trace_diagonal]
  rw [e, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_diagonal, tr,
    Finset.mul_sum, Complex.exp_sum]
  have e2 : ∀ i, (NormedSpace.exp fun i => (t : ℂ) * D i) i = Complex.exp ((t : ℂ) * D i) := fun i => by
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp only [e2]
  rw [mul_comm U.det, mul_assoc, Ring.mul_inverse_cancel _ hdet, mul_one]
theorem herm_fin : Module.finrank ℝ (hP n) = n * n := by
  let f : (hP n × hP n) →ₗ[ℝ] E n :=
    { toFun := fun p => toM.symm (toM p.1.1 + Complex.I • toM p.2.1)
      map_add' := fun p q => by
        rw [← map_add]; congr 1
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, smul_add]
        abel
      map_smul' := fun c p => by
        have e : toM (c • p).1.1 + Complex.I • toM (c • p).2.1 = c • (toM p.1.1 + Complex.I • toM p.2.1) := by
          show toM (c • p.1.1) + Complex.I • toM (c • p.2.1) = _
          rw [LinearEquiv.map_smul, LinearEquiv.map_smul, smul_add, smul_comm Complex.I c]
        show toM.symm _ = c • toM.symm _
        rw [e, LinearEquiv.map_smul] }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun p hp => ?_
    have h0 : toM p.1.1 + Complex.I • toM p.2.1 = 0 := toM.symm.map_eq_zero_iff.1 hp
    have hA : (toM p.1.1)ᴴ = toM p.1.1 := p.1.2
    have hB : (toM p.2.1)ᴴ = toM p.2.1 := p.2.2
    have h1 : toM p.1.1 - Complex.I • toM p.2.1 = 0 := by
      have := congrArg conjTranspose h0
      simpa [conjTranspose_add, conjTranspose_smul, hA, hB, sub_eq_add_neg] using this
    have a0 : toM p.1.1 = 0 := by
      ext a b
      have e0 := congrFun₂ h0 a b
      have e1 := congrFun₂ h1 a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e0 e1 ⊢
      linear_combination (e0 + e1) / 2
    have b0 : toM p.2.1 = 0 := by
      ext a b
      have e0 := congrFun₂ h0 a b
      have e1 := congrFun₂ h1 a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e0 e1 ⊢
      linear_combination (-Complex.I) * (e0 - e1) / 2 + toM p.2.1 a b * Complex.I_sq
    exact Prod.ext (Subtype.ext (toM.map_eq_zero_iff.1 a0)) (Subtype.ext (toM.map_eq_zero_iff.1 b0))
  have surj : Function.Surjective f := by
    intro y
    let X := toM y
    let A : Matrix (Fin n) (Fin n) ℂ := (2⁻¹ : ℂ) • (X + Xᴴ)
    let B : Matrix (Fin n) (Fin n) ℂ := (-Complex.I / 2) • (X - Xᴴ)
    have hA : Aᴴ = A := by
      ext a b
      simp [A, conjTranspose_apply]
      ring
    have hB : Bᴴ = B := by
      ext a b
      simp [B, conjTranspose_apply]
      ring
    refine ⟨(⟨toM.symm A, ?_⟩, ⟨toM.symm B, ?_⟩), ?_⟩
    · show (toM (toM.symm A))ᴴ = toM (toM.symm A)
      rw [LinearEquiv.apply_symm_apply, hA]
    · show (toM (toM.symm B))ᴴ = toM (toM.symm B)
      rw [LinearEquiv.apply_symm_apply, hB]
    · show toM.symm (toM (toM.symm A) + Complex.I • toM (toM.symm B)) = y
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_eq]
      ext a b
      simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(X a b - Xᴴ a b) / 2) * this
  have h := (LinearEquiv.ofBijective f ⟨inj, surj⟩).finrank_eq
  rw [Module.finrank_prod, finrank_euclideanSpace] at h
  simp at h
  nlinarith
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open Matrix UnitaryBaseChange UnitaryBaseChange.Sy LocalHarmonicAnalysis SimpleTraceFormula Filter Topology
open scoped Matrix.Norms.Operator ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
variable {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] [MeasurableSpace (I → GL (Fin N) ℂ)] [LG (I → GL (Fin N) ℂ)]
theorem Y_val (i : I) (k : ιP N) : ((symP N I).Y (toLex ⟨i, k⟩)).1 = Pi.single i (HermitianBasisMatrix₂ k) := rfl
theorem X_val (i : I) (a : ιK N) : ((symP N I).X ⟨i, a⟩).1 = Pi.single i (SkewHermitianBasisMatrix a) := rfl
theorem Y_zero (p : Σₗ _ : I, ιP N) (i : I) (h : i ≠ (ofLex p).1) : ((symP N I).Y p).1 i = 0 := Pi.single_eq_of_ne h _
theorem X_zero (p : Σ _ : I, ιK N) (i : I) (h : i ≠ p.1) : ((symP N I).X p).1 i = 0 := Pi.single_eq_of_ne h _
theorem hermitianVector_apply (y : (Σₗ _ : I, ιP N) → ℝ) (i : I) : noncompactCombination (symP N I) y i = ∑ k, y (toLex ⟨i, k⟩) • HermitianBasisMatrix₂ k := by
  simp only [noncompactCombination, Finset.sum_apply, Pi.smul_apply]
  rw [← Equiv.sum_comp (toLex : (Σ _ : I, ιP N) ≃ _), Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun k _ => by rw [Y_val, Pi.single_eq_same]
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => by rw [Y_val, Pi.single_eq_of_ne hb.symm, smul_zero]
  · simp
theorem sum_smul_compactBasis_apply (x : (Σ _ : I, ιK N) → ℝ) (i : I) :
    (∑ a, x a • ((symP N I).X a).1) i = ∑ k, x ⟨i, k⟩ • SkewHermitianBasisMatrix k := by
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun k _ => by rw [X_val, Pi.single_eq_same]
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => by rw [X_val, Pi.single_eq_of_ne hb.symm, smul_zero]
  · simp
theorem ip_sum_smul_Yv_self (c : ιP N → ℝ) : ip (∑ k, c k • HermitianBasisMatrix₂ k) (∑ k, c k • HermitianBasisMatrix₂ k) = ∑ k, c k * c k := by
  rw [realTraceInner_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realTraceInner_smul_right, realTraceInner_comm, realTraceInner_sum_right]
  simp [realTraceInner_smul_right, ip_Yv_Yv_orthonormal]
theorem cone_star {y : ιP N → ℝ} (hy : y ∈ Uset N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • y ∈ Uset N := by
  show (hY (t • y)).PosDef
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [zero_smul, hY_zero_eq_one]; exact PosDef.one
  have e : hY (t • y) = t • hY y + (1 - t) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [hY, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul, sub_smul, one_smul]
    have : ∀ i, (2 * (t * y i)) = t * (2 * y i) := fun i => by ring
    simp only [this]
    abel
  rw [e]
  exact (PosDef.smul hy h0).add_posSemidef (PosSemidef.one.smul (sub_nonneg.2 ht.2))
theorem herm_iff (Z : I → Matrix (Fin N) (Fin N) ℂ) :
    Z ∈ Set.range (noncompactCombination (symP N I)) ↔ Z ∈ (symP N I).g ∧ ∀ i, (Z i)ᴴ = Z i := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Subtype.mem _), fun i => ?_⟩
    rw [hermitianVector_apply]
    simp [conjTranspose_sum, conjTranspose_smul, hermitian_conjTranspose_Yv]
  · rintro ⟨-, h⟩
    refine ⟨fun p => ip (HermitianBasisMatrix₂ (ofLex p).2) (Z (ofLex p).1), funext fun i => ?_⟩
    rw [hermitianVector_apply]
    simp only [ofLex_toLex]
    exact sum_ip_smul_Yv_of_hermitian (h i)
theorem skew_iff (Z : I → Matrix (Fin N) (Fin N) ℂ) :
    InCompactLieAlgebra₂ (symP N I) Z ↔ Z ∈ (symP N I).g ∧ ∀ i, (Z i)ᴴ = -Z i := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Subtype.mem _), fun i => ?_⟩
    rw [sum_smul_compactBasis_apply]
    simp [conjTranspose_sum, conjTranspose_smul, conjTranspose_Xv_eq_neg]
  · rintro ⟨-, h⟩
    refine ⟨fun p => ip (SkewHermitianBasisMatrix p.2) (Z p.1), funext fun i => ?_⟩
    rw [sum_smul_compactBasis_apply]
    exact (sum_ip_smul_Xv_of_skewHermitian (h i)).symm
theorem nrm_eq (y : (Σₗ _ : I, ιP N) → ℝ) :
    y ⬝ᵥ y = 1 * ∑ i, ((noncompactCombination (symP N I) y i)ᴴ * noncompactCombination (symP N I) y i).trace.re := by
  have e : ∀ i, ((noncompactCombination (symP N I) y i)ᴴ * noncompactCombination (symP N I) y i).trace.re = ∑ k, y (toLex ⟨i, k⟩) * y (toLex ⟨i, k⟩) :=
    fun i => by rw [hermitianVector_apply]; exact ip_sum_smul_Yv_self _
  simp only [e, one_mul, dotProduct]
  rw [← Equiv.sum_comp (toLex : (Σ _ : I, ιP N) ≃ _), Fintype.sum_sigma]
theorem lieM : MatrixLieAlgebraData (I := I) (symP N I) where
  herm := herm_iff
  skew := skew_iff
  nrm := ⟨1, one_pos, nrm_eq⟩
  star y hy t ht i := cone_star (hy i) ht
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open Matrix UnitaryBaseChange UnitaryBaseChange.Sy LocalHarmonicAnalysis SimpleTraceFormula Filter Topology
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
variable {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] [MeasurableSpace (I → GL (Fin N) ℂ)] [LG (I → GL (Fin N) ℂ)]
  {r : ℕ} (e : Fin r ≃ I)
def cN (N : ℕ) : ℝ := (Real.sqrt N)⁻¹
theorem cN_ne_zero (hN : 0 < N) : cN N ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast hN))
abbrev sc (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := cN N • (1 : Matrix (Fin N) (Fin N) ℂ)
theorem sc_herm : (sc N)ᴴ = sc N := by simp [sc, conjTranspose_smul]
theorem ip_sc_self_eq_one (hN : 0 < N) : ip (sc N) (sc N) = 1 := by
  rw [realTraceInner_smul_left, realTraceInner_smul_right]
  have h1 : ip (1 : Matrix (Fin N) (Fin N) ℂ) 1 = N := by simp [ip]
  have h2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have h3 : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hN)
  rw [h1, cN]
  field_simp
  nlinarith [h2]
def zv (j : Fin r) (p : Σₗ _ : I, ιP N) : ℝ := if (ofLex p).1 = e j then ip (HermitianBasisMatrix₂ (ofLex p).2) (sc N) else 0
theorem hermitianVector_centralDirection (j : Fin r) (i : I) : noncompactCombination (symP N I) (zv e j) i = if i = e j then sc N else 0 := by
  rw [hermitianVector_apply]
  split_ifs with h
  · simp only [zv, ofLex_toLex, h, if_true]
    exact sum_ip_smul_Yv_of_hermitian sc_herm
  · simp [zv, h]
theorem centralDirection_orthogonal (hN : 0 < N) (i j : Fin r) : zv (N := N) e i ⬝ᵥ zv e j = if i = j then 1 else 0 := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp (toLex : (Σ _ : I, ιP N) ≃ _), Fintype.sum_sigma]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (e i)]
    · simp only [zv, ofLex_toLex, if_true]
      have := ip_sum_smul_Yv_self (N := N) fun k => ip (HermitianBasisMatrix₂ k) (sc N)
      rw [sum_ip_smul_Yv_of_hermitian sc_herm, ip_sc_self_eq_one hN] at this
      exact this.symm
    · intro b _ hb
      simp [zv, hb]
    · simp
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : a = e i
    · have h2 : a ≠ e j := fun c => h (e.injective (h1.symm.trans c))
      simp [zv, h2]
    · simp [zv, h1]
def CentralLieElement (j : Fin r) : (symP N I).g := ⟨noncompactCombination (symP N I) (zv e j), Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Subtype.mem _)⟩
theorem exp_sc (a : ℝ) : NormedSpace.exp ((a : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = ((Real.exp a : ℝ) : ℂ) • 1 := by
  have h : (a : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) = diagonal fun _ => (a : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [diagonal, one_apply, h]
  have e2 : (NormedSpace.exp fun _ : Fin N => (a : ℂ)) = fun _ => Complex.exp a := funext fun i => by
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [h, Matrix.exp_diagonal, e2]
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]
def sv (j : Fin r) (t : ℝ) (i : I) : ℝ := if i = e j then Real.exp (t * cN N) else 1
theorem zero_lt_sv (j : Fin r) (t : ℝ) (i : I) : 0 < sv (N := N) e j t i := by
  unfold sv
  split_ifs
  exacts [Real.exp_pos _, one_pos]
theorem ex_val (j : Fin r) (t : ℝ) (i : I) : ((symP N I).ex (CentralLieElement e j) t i).val = ((sv (N := N) e j t i : ℝ) : ℂ) • 1 := by
  show NormedSpace.exp ((t : ℂ) • noncompactCombination (symP N I) (zv e j) i) = _
  rw [hermitianVector_centralDirection, sv]
  split_ifs
  · have : (t : ℂ) • sc N = ((t * cN N : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext a b
      simp [sc, mul_assoc]
    rw [this, exp_sc]
  · simp
def ld (g : GL (Fin N) ℂ) : ℝ := Real.log (Complex.normSq g.val.det)
theorem normSq_det_ne_zero (g : GL (Fin N) ℂ) : Complex.normSq g.val.det ≠ 0 := by
  rw [Ne, map_eq_zero]
  exact g.det_ne_zero
theorem logDet_mul₂ (g h : GL (Fin N) ℂ) : ld (g * h) = ld g + ld h := by
  rw [ld, Units.val_mul, Matrix.det_mul, map_mul, Real.log_mul (normSq_det_ne_zero g) (normSq_det_ne_zero h)]
  rfl
theorem ld_expG_eq_two_mul_trace {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Yᴴ = Y) (t : ℝ) : ld (AutomorphicRepresentationsGL.matrixExpGL Y t) = 2 * (t * Y.trace.re) := by
  have h : (AutomorphicRepresentationsGL.matrixExpGL Y t).val.det = Complex.exp (t * Y.trace) := det_exp_herm hY t
  rw [ld, h, Complex.normSq_eq_norm_sq, Complex.norm_exp, Real.log_pow, Real.log_exp,
    Complex.re_ofReal_mul]
  norm_num
def lv (x : I → GL (Fin N) ℂ) (j : Fin r) : ℝ := cN N / 2 * ld (x (e j))
theorem cdn (i : I) : ContDiff ℝ ∞ fun m : I → Matrix (Fin N) (Fin N) ℂ => Complex.normSq (m i).det := by
  have hd : ContDiff ℝ ∞ fun m : I → Matrix (Fin N) (Fin N) ℂ => (m i).det := AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries fun a b =>
    (LinearMap.toContinuousLinearMap ({ toFun := fun m => m i a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (I → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] ℂ)).contDiff
  simp only [Complex.normSq_apply]
  have h1 := Complex.reCLM.contDiff.comp hd
  have h2 := Complex.imCLM.contDiff.comp hd
  exact (h1.mul h1).add (h2.mul h2)
theorem sm_symP_lv : UnitaryBaseChange.IsLocallySmoothRestriction (symP N I).toLG (lv (N := N) e) := by
  refine (smooth_r₂ (L := (symP N I).toLG)).comp_at (f := fun m j => cN N / 2 * Real.log (Complex.normSq ((m : I → Matrix (Fin N) (Fin N) ℂ) (e j)).det)) ?_
  intro x
  have ho : IsOpen {m : I → Matrix (Fin N) (Fin N) ℂ | ∀ i, Complex.normSq (m i).det ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (cdn i).continuous continuous_const
  filter_upwards [ho.mem_nhds fun i => normSq_det_ne_zero (x i)] with m hm
  exact contDiffAt_pi.2 fun j => contDiffAt_const.mul ((cdn (e j)).contDiffAt.log (hm _))
theorem K_iff {k : I → GL (Fin N) ℂ} : k ∈ (symP N I).K ↔ ∀ i, (k i).valᴴ * (k i).val = 1 :=
  (Sym.pi_mem_K (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I)).trans (forall_congr' fun i => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact)
theorem lv_ex_Y_eq_mul_zv (p : I) (k : ιP N) (t : ℝ) (j : Fin r) :
    lv e ((symP N I).ex ((symP N I).Y (toLex ⟨p, k⟩)) t) j = t * zv e j (toLex ⟨p, k⟩) := by
  rw [Sym.pi_ex_Y]
  unfold lv zv
  by_cases h : p = e j
  · subst h
    rw [Pi.mulSingle_eq_same]
    simp only [ofLex_toLex, if_true]
    show cN N / 2 * ld (AutomorphicRepresentationsGL.matrixExpGL (HermitianBasisMatrix₂ k) t) = t * ip (HermitianBasisMatrix₂ k) (sc N)
    have h1 : ip (HermitianBasisMatrix₂ k) 1 = (HermitianBasisMatrix₂ k).trace.re := by simp [ip, hermitian_conjTranspose_Yv]
    rw [ld_expG_eq_two_mul_trace (hermitian_conjTranspose_Yv k), realTraceInner_smul_right, h1]
    ring
  · rw [Pi.mulSingle_eq_of_ne (Ne.symm h)]
    simp [ld, h]
def centralDirections₂ (hN : 0 < N) : LocallySymmetricDeRham.CentralDirections (symP N I) r where
  z := zv e
  orth := centralDirection_orthogonal e hN
  Z := CentralLieElement e
  hZ _ := rfl
  comm j t x := funext fun i => Units.ext (by
    simp only [Pi.mul_apply, Units.val_mul, ex_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
  l := lv e
  l_mul x y := funext fun j => by
    simp only [lv, Pi.mul_apply, logDet_mul₂, Pi.add_apply]
    ring
  l_smooth := sm_symP_lv e
  l_K k hk := funext fun j => by
    have h := congrArg Matrix.det (K_iff.1 hk (e j))
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    have h2 : Complex.normSq (k (e j)).val.det = 1 := by
      have := Complex.normSq_eq_conj_mul_self (z := (k (e j)).val.det)
      exact_mod_cast this.trans h
    simp [lv, ld, h2]
  l_Y i t j := lv_ex_Y_eq_mul_zv e (ofLex i).1 (ofLex i).2 t j
theorem mem_centralDirections_iff (hN : 0 < N) (x : I → GL (Fin N) ℂ) :
    x ∈ (centralDirections₂ (I := I) e hN).CentralFlowSubgroup ↔ ∀ i, ∃ s : ℝ, 0 < s ∧ (x i).val = (s : ℂ) • 1 := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, t, rfl⟩ := hy
      exact fun i => ⟨_, zero_lt_sv e j t i, ex_val e j t i⟩
    | one => exact fun i => ⟨1, one_pos, by simp⟩
    | mul a b _ _ ha hb =>
      intro i
      obtain ⟨s, s0, hs⟩ := ha i
      obtain ⟨u, u0, hu⟩ := hb i
      refine ⟨s * u, mul_pos s0 u0, ?_⟩
      rw [Pi.mul_apply, Units.val_mul, hs, hu, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      simp
    | inv a _ ha =>
      intro i
      obtain ⟨s, s0, hs⟩ := ha i
      refine ⟨s⁻¹, inv_pos.2 s0, ?_⟩
      refine Units.inv_eq_of_mul_eq_one_right ?_
      have : (s : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
      rw [hs, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      simp [this]
  · intro hx
    choose s s0 hs using hx
    have P : ∀ F : Finset I, ∃ w ∈ (centralDirections₂ (I := I) e hN).CentralFlowSubgroup, ∀ i, (w i).val = (((if i ∈ F then s i else 1 : ℝ)) : ℂ) • 1 := by
      intro F
      induction F using Finset.induction_on with
      | empty => exact ⟨1, one_mem _, fun i => by simp⟩
      | insert a F ha ih =>
        obtain ⟨w, hw, hv⟩ := ih
        refine ⟨w * (symP N I).ex (CentralLieElement e (e.symm a)) (Real.log (s a) / cN N),
          mul_mem hw (Subgroup.subset_closure ⟨e.symm a, _, rfl⟩), fun i => ?_⟩
        rw [Pi.mul_apply, Units.val_mul, hv, ex_val, Matrix.smul_mul, Matrix.one_mul, smul_smul, sv]
        by_cases h : i = a
        · subst h
          have : Real.log (s i) / cN N * cN N = Real.log (s i) := div_mul_cancel₀ _ (cN_ne_zero hN)
          simp [ha, this, Real.exp_log (s0 i)]
        · have h2 : i ≠ e (e.symm a) := by simpa using h
          simp [h]
    obtain ⟨w, hw, hv⟩ := P Finset.univ
    have : x = w := funext fun i => Units.ext (by rw [hs, hv]; simp)
    rwa [this]
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
