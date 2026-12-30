import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.ShortVectorsInLattices
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.SpaceOfForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
section
open scoped Matrix
open MeasureTheory Module
namespace UnitaryTraceFormula.CocompactUnitaryLattice
theorem exists_bounded_off_hyperplane_of_no_short_vector {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c₀ c : ℝ) (hc : 0 < c) : ∃ r : ℝ, ∀ P : Matrix ι ι ℝ,
    P.det ≠ 0 → P.det ^ 2 ≤ c₀ → (∀ z : ι → ℤ, z ≠ 0 → ¬ ∀ j, |∑ i, (z i : ℝ) * P i j| < c) → ∀ v : ι → ℝ, v ≠ 0 →
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∑ j, v j * ∑ i, (z i : ℝ) * P i j ≠ 0 ∧ ∀ j, |∑ i, (z i : ℝ) * P i j| < r := by
  set m := Fintype.card ι with hm
  set ε := min c 1 with hε
  have ε0 : 0 < ε := lt_min hc one_pos
  have ε1 : ε ≤ 1 := min_le_right _ _
  have εc : ε ≤ c := min_le_left _ _
  set A : ℝ := (|c₀| + 1) * (ε⁻¹) ^ m + 1 with hA
  have A1 : 1 ≤ A := by
    have : 0 ≤ (|c₀| + 1) * (ε⁻¹) ^ m := by positivity
    linarith
  have A0 : 0 < A := by linarith
  refine ⟨ε + m * A + 1, fun P P0 P2 sh v v00 => ?_⟩
  have v0 : ∃ j, v j ≠ 0 := by
    by_contra n
    push Not at n
    exact v00 (funext n)
  obtain ⟨j₀, hj₀⟩ := v0
  set N2 := ∑ j, v j ^ 2 with hN2
  have N0 : 0 < N2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j₀, Finset.mem_univ _, by positivity⟩
  set N := √N2 with hN
  have Np : 0 < N := Real.sqrt_pos.2 N0
  have NN : N ^ 2 = N2 := Real.sq_sqrt N0.le
  let n : ι → ℝ := fun j => v j / N
  have nn : n ⬝ᵥ n = 1 := by
    have e : ∀ j, n j * n j = v j ^ 2 / N2 := fun j => by
      simp only [n]
      rw [← NN]
      field_simp
    simp only [dotProduct, e, ← Finset.sum_div]
    exact div_self N0.ne'
  have nb : ∀ j, |n j| ≤ 1 := fun j => by
    have h := Finset.single_le_sum (f := fun i => n i * n i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    have e : ∑ i, n i * n i = 1 := nn
    rw [e] at h
    exact abs_le_one_iff_mul_self_le_one.2 h
  set a : ℝ := ε / A - 1 with ha
  have a1 : 1 + a = ε / A := by rw [ha]; ring
  have εA : ε / A ≤ 1 := (div_le_one A0).2 (ε1.trans A1)
  have εA0 : 0 < ε / A := by positivity
  have aa : |a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  let T : Matrix ι ι ℝ := ε⁻¹ • (1 + Matrix.replicateCol Unit (a • n) * Matrix.replicateRow Unit n)
  have dT : T.det = (ε⁻¹) ^ m * (ε / A) := by
    rw [Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, nn, smul_eq_mul, mul_one, a1]
  have Ta : ∀ k j, T k j = ε⁻¹ * ((1 : Matrix ι ι ℝ) k j + a * n k * n j) := fun k j => by
    simp [T, Matrix.mul_apply]
    ring
  have Tv : ∀ (y : ι → ℝ) j, (y ᵥ* T) j = ε⁻¹ * (y j + a * (y ⬝ᵥ n) * n j) := fun y j => by
    have e : ∀ k, y k * T k j = ε⁻¹ * (y k * (1 : Matrix ι ι ℝ) k j) + (ε⁻¹ * a * n j) * (y k * n k) := fun k => by
      rw [Ta]; ring
    show ∑ k, y k * T k j = _
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, dotProduct]
    ring
  have dP : |(P * T).det| < 1 ^ Fintype.card ι := by
    rw [Matrix.det_mul, abs_mul, dT, one_pow, abs_of_pos (a := (ε⁻¹) ^ m * (ε / A)) (by positivity)]
    have t1 : |P.det| ≤ |c₀| + 1 := by
      have := le_abs_self c₀
      nlinarith [sq_abs P.det, abs_nonneg P.det, abs_nonneg c₀]
    have B0 : 0 < (ε⁻¹) ^ m := by positivity
    have t2 : |P.det| * (ε⁻¹) ^ m ≤ A - 1 := by
      rw [hA]
      nlinarith
    rw [show |P.det| * ((ε⁻¹) ^ m * (ε / A)) = |P.det| * (ε⁻¹) ^ m * ε / A by ring, div_lt_one A0]
    nlinarith [abs_nonneg P.det, mul_nonneg (abs_nonneg P.det) B0.le]
  have dn : (P * T).det ≠ 0 := by
    rw [Matrix.det_mul, dT]
    exact mul_ne_zero P0 (by positivity)
  obtain ⟨z, z0, hz⟩ := DefiniteUnitaryGroup.minkowski_exists_ne_zero_lattice_point_mem_cube (P * T) dn one_pos dP
  let y : ι → ℝ := fun j => ∑ i, (z i : ℝ) * P i j
  have yz : y = (fun i => (z i : ℝ)) ᵥ* P := rfl
  have ht : ∀ j, |(y ᵥ* T) j| < 1 := fun j => by
    rw [yz, Matrix.vecMul_vecMul]
    exact hz j
  set s := y ⬝ᵥ n with hs'
  have hl : ∑ j, v j * y j = N * s := by
    simp only [hs', dotProduct, n]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have Tv' : ∀ j, (y ᵥ* T) j = ε⁻¹ * (y j + a * s * n j) := fun j => Tv y j
  have sA : s / A = ∑ j, (y ᵥ* T) j * n j := by
    simp only [Tv']
    have e : ∀ j, ε⁻¹ * (y j + a * s * n j) * n j = ε⁻¹ * (y j * n j) + (ε⁻¹ * a * s) * (n j * n j) := fun j => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    have e1 : ∑ j, y j * n j = s := rfl
    have e2 : ∑ j, n j * n j = 1 := nn
    rw [e1, e2]
    have := a1
    field_simp
    rw [ha]
    field_simp
    ring
  have sb : |s| ≤ m * A := by
    have : |s / A| ≤ m := by
      rw [sA]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |(y ᵥ* T) j * n j| ≤ ∑ j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_one₀ (ht j).le (abs_nonneg _) (nb j)
        _ = m := by simp [hm]
    rwa [abs_div, abs_of_pos A0, div_le_iff₀ A0] at this
  have yj : ∀ j, y j = ε * (y ᵥ* T) j - a * s * n j := fun j => by
    rw [Tv']
    field_simp
    ring
  refine ⟨z, z0, fun e => ?_, fun j => ?_⟩
  · have s0 : s = 0 := by
      have : N * s = 0 := by rw [← hl]; exact e
      exact (mul_eq_zero.1 this).resolve_left Np.ne'
    refine sh z z0 fun j => ?_
    have : y j = ε * (y ᵥ* T) j := by rw [yj, s0]; ring
    show |y j| < c
    rw [this, abs_mul, abs_of_pos ε0]
    have := ht j
    nlinarith
  · show |y j| < _
    rw [yj]
    have h1 : |ε * (y ᵥ* T) j| ≤ ε := by
      rw [abs_mul, abs_of_pos ε0]
      nlinarith [ht j]
    have h2 : |a * s * n j| ≤ m * A := by
      rw [abs_mul, abs_mul]
      calc |a| * |s| * |n j| ≤ 1 * |s| * 1 := by gcongr; exact nb j
        _ ≤ _ := by linarith
    have := abs_sub (ε * (y ᵥ* T) j) (a * s * n j)
    linarith
end UnitaryTraceFormula.CocompactUnitaryLattice
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CocompactUnitaryLattice
theorem det_iso {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W)
    (hB : B.Nondegenerate) (L : W →ₗ[ℝ] W) (h : ∀ x y, B (L x) (L y) = B x y) : LinearMap.det L ^ 2 = 1 := by
  let e := Module.finBasis ℝ W
  have hG := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).1 hB
  have c : B.comp L L = B := by
    ext x y
    simp [h]
  have m := LinearMap.BilinForm.toMatrix_comp e e B L L
  rw [c] at m
  have d := congrArg Matrix.det m
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at d
  have : (LinearMap.BilinForm.toMatrix e B).det * (LinearMap.det L ^ 2 - 1) = 0 := by
    linear_combination -d
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hG)
variable {I : Type} [Fintype I] {N : ℕ}
abbrev WW (I : Type) (N : ℕ) : Type := I → Matrix (Fin N) (Fin N) ℂ
def fB (S : I → Matrix (Fin N) (Fin N) ℂ) : LinearMap.BilinForm ℝ (WW I N) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, (Matrix.trace (S i * (x i)ᴴ * S i * y i)).re)
    (fun x x' y => by simp [Matrix.conjTranspose_add, mul_add, add_mul, Matrix.trace_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Matrix.conjTranspose_smul, Matrix.trace_smul, Finset.mul_sum])
    (fun x y y' => by simp [mul_add, Matrix.trace_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Matrix.trace_smul, Finset.mul_sum])
theorem twistedTraceForm_apply (S : I → Matrix (Fin N) (Fin N) ℂ) (x y : WW I N) :
    fB S x y = ∑ i, (Matrix.trace (S i * (x i)ᴴ * S i * y i)).re := rfl
theorem re_tr (x : Matrix (Fin N) (Fin N) ℂ) : (Matrix.trace (xᴴ * x)).re = ∑ a, ∑ b, ‖x b a‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
theorem fB_nondegenerate {S : I → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ i, S i * S i = 1) : (fB S).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx => ?_
  have h := hx (fun i => S i * x i * S i)
  have e : ∀ i, (Matrix.trace (S i * (x i)ᴴ * S i * (S i * x i * S i))).re = ∑ a, ∑ b, ‖x i b a‖ ^ 2 := fun i => by
    rw [← re_tr]
    congr 1
    calc _ = Matrix.trace (S i * ((x i)ᴴ * ((S i * S i) * x i) * S i)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((x i)ᴴ * x i) * (S i * S i)) := by
        rw [hS, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, hS]
      _ = _ := by rw [hS, Matrix.mul_one]
  rw [twistedTraceForm_apply] at h
  simp only [e] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h
  funext i
  ext b a
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by positivity).1 (h0 i (Finset.mem_univ _)) a (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by positivity).1 h1 b (Finset.mem_univ _)
  simpa using h2
def Lm (g : I → Matrix (Fin N) (Fin N) ℂ) : WW I N →ₗ[ℝ] WW I N where
  toFun x i := g i * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp
theorem fB_Lm_Lm {S g : I → Matrix (Fin N) (Fin N) ℂ} (h : ∀ i, (g i)ᴴ * S i * g i = S i) (x y : WW I N) :
    fB S (Lm g x) (Lm g y) = fB S x y := by
  simp only [twistedTraceForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (Matrix.trace (S i * (g i * x i)ᴴ * S i * (g i * y i))).re = _
  rw [Matrix.conjTranspose_mul]
  congr 2
  calc _ = S i * (x i)ᴴ * ((g i)ᴴ * S i * g i) * y i := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (A : Arc (E := E) 𝔅 N)
theorem S_sq (i : A.I) : A.S i * A.S i = 1 := by
  rw [Arc.S, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rcases Int.units_eq_one_or (A.sg i a) with h | h <;> simp [h]
theorem emb_ind {d : ℕ} (f : Module.Basis (Fin d) ℚ E) (v : Fin d → ℝ) (h : ∀ i, ∑ a, (v a : ℂ) * A.φ i (f a) = 0) : v = 0 := by
  have hσ : ∀ σ : E →ₐ[ℚ] ℂ, ∑ a, (v a : ℂ) * σ (f a) = 0 := fun σ => by
    obtain ⟨i, hi⟩ := A.bij.2 (InfinitePlace.mk σ.toRingHom)
    rcases InfinitePlace.mk_eq_iff.1 hi with e | e
    · have := h i
      simpa [e] using this
    · have := congrArg (starRingEnd ℂ) (h i)
      simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e' := congrArg (fun φ : E →+* ℂ => φ (f a)) e
      simp only [ComplexEmbedding.conjugate_coe_eq] at e'
      rw [e']
      rfl
  have c : Fintype.card (Fin d) = Fintype.card (E →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, Fintype.card_fin, Module.finrank_eq_card_basis f, Fintype.card_fin]
  let e : Fin d ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq c
  have D : (Algebra.embeddingsMatrixReindex ℚ ℂ f e).det ≠ 0 := by
    intro z
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ f e
    rw [z] at this
    simp at this
    exact Algebra.discr_not_zero_of_basis ℚ f this
  have z := Matrix.eq_zero_of_vecMul_eq_zero D (v := fun a => (v a : ℂ)) (funext fun s => by
    simpa [Matrix.vecMul, dotProduct, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix] using hσ (e s))
  funext a
  simpa using congrFun z a
variable [Algebra ℚ 𝔅] [IsScalarTower ℚ E 𝔅] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ 𝔅)
def Th : (ι → ℝ) →ₗ[ℝ] WW A.I N := Fintype.linearCombination ℝ (fun j i => A.ψ i (b j))
theorem Th_apply (v : ι → ℝ) (i : A.I) : Th A b v i = ∑ j, v j • A.ψ i (b j) := by
  simp [Th, Fintype.linearCombination_apply, Finset.sum_apply]
theorem Th_rat (x : 𝔅) (i : A.I) : Th A b (fun j => (b.repr x j : ℝ)) i = A.ψ i x := by
  rw [Th_apply]
  conv_rhs => rw [← b.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CocompactLatticeForms.psi_q]
  ext a a'
  simp
def bb : Module.Basis (Fin (Module.finrank ℚ E) × Fin (Module.finrank E 𝔅)) ℚ 𝔅 :=
  (Module.finBasis ℚ E).smulTower (Module.finBasis E 𝔅)
theorem Th_inj (hN : 0 < N) : Function.Injective (Th A (bb (E := E) (𝔅 := 𝔅))) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  funext ⟨a₀, k₀⟩
  choose l hl using fun i => Sf.ex_l hN A i k₀
  have key : ∀ i, ∑ a, ((v (a, k₀) : ℝ) : ℂ) * A.φ i (Module.finBasis ℚ E a) = 0 := fun i => by
    have h0 := congrArg (l i) (congrFun hv i)
    rw [Th_apply, map_sum, Pi.zero_apply, map_zero, Fintype.sum_prod_type, Finset.sum_comm] at h0
    rw [← h0, Finset.sum_eq_single k₀]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have : (v (a, k₀) • A.ψ i (bb (a, k₀))) = (v (a, k₀) : ℂ) • A.ψ i (bb (E := E) (𝔅 := 𝔅) (a, k₀)) := by
        ext p p'
        simp
      rw [this, map_smul, hl, bb, Module.Basis.smulTower_apply, map_smul]
      simp [Finsupp.single_apply, smul_eq_mul]
    · intro k _ hk
      refine Finset.sum_eq_zero fun a _ => ?_
      have : (v (a, k) • A.ψ i (bb (a, k))) = (v (a, k) : ℂ) • A.ψ i (bb (E := E) (𝔅 := 𝔅) (a, k)) := by
        ext p p'
        simp
      rw [this, map_smul, hl, bb, Module.Basis.smulTower_apply, map_smul]
      simp [Finsupp.single_apply, smul_eq_mul, hk]
    · simp
  exact congrFun (emb_ind A (Module.finBasis ℚ E) (fun a => v (a, k₀)) key) a₀
theorem dim_eq : Module.finrank ℝ (Fin (Module.finrank ℚ E) × Fin (Module.finrank E 𝔅) → ℝ) = Module.finrank ℝ (WW A.I N) := by
  have c : Fintype.card A.I = InfinitePlace.nrComplexPlaces E + InfinitePlace.nrRealPlaces E := by
    rw [Fintype.card_of_bijective A.bij, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, add_comm]
  rw [IsTotallyComplex.nrRealPlaces_eq_zero, add_zero] at c
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, A.dim]
  rw [Module.finrank_pi_fintype, IsTotallyComplex.finrank]
  simp [Module.finrank_matrix, c]
  ring
theorem ex_tau {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ 𝔅) (hi : Function.Injective (Th A b))
    (hd : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (WW A.I N)) (g : A.I → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ i, (g i)ᴴ * A.S i * g i = A.S i) :
    ∃ τ : Matrix ι ι ℝ, τ.det ^ 2 = 1 ∧ ∀ v i, Th A b (τ *ᵥ v) i = g i * Th A b v i := by
  let e : (ι → ℝ) ≃ₗ[ℝ] WW A.I N := LinearMap.linearEquivOfInjective (Th A b) hi hd
  have ee : ∀ v, e v = Th A b v := fun v => rfl
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := e.symm.toLinearMap ∘ₗ Lm g ∘ₗ e.toLinearMap
  refine ⟨LinearMap.toMatrix' T, ?_, fun v i => ?_⟩
  · rw [LinearMap.det_toMatrix']
    have := LinearMap.det_conj (Lm g) e.symm
    simp only [LinearEquiv.symm_symm] at this
    show LinearMap.det (e.symm.toLinearMap ∘ₗ Lm g ∘ₗ e.toLinearMap) ^ 2 = 1
    rw [this]
    exact det_iso (fB A.S) (fB_nondegenerate (S_sq A)) _ (fB_Lm_Lm hg)
  · rw [LinearMap.toMatrix'_mulVec, ← ee]
    simp [T]
    rfl
end UnitaryTraceFormula.CocompactUnitaryLattice
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexOrder
open NumberField MeasureTheory
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CocompactUnitaryLattice
variable {N : ℕ}
theorem ucH {S : Matrix (Fin N) (Fin N) ℂ} (hS : S * S = 1) {g : Matrix (Fin N) (Fin N) ℂ} (hg : g * S * gᴴ = S) :
    gᴴ * S * g = S := by
  have h1 : g * (S * gᴴ * S) = 1 := by
    calc _ = (g * S * gᴴ) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg, hS]
  have h2 : (S * gᴴ * S) * g = 1 := mul_eq_one_comm.1 h1
  calc gᴴ * S * g = (S * S) * (gᴴ * S * g) := by rw [hS, Matrix.one_mul]
    _ = S * ((S * gᴴ * S) * g) := by simp only [Matrix.mul_assoc]
    _ = S := by rw [h2, Matrix.mul_one]
theorem ns (s : ℤˣ) : ‖((s : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]
theorem ent_bd {s : Fin N → ℤˣ} {M M' : Matrix (Fin N) (Fin N) ℂ} {c c' : ℝ} (hx : ∀ a a', ‖M a a'‖ ≤ c)
    (hy : ∀ a a', ‖M' a a'‖ ≤ c') (a a' : Fin N) :
    ‖(Matrix.diagonal (fun a => ((s a : ℤ) : ℂ)) * Mᴴ * Matrix.diagonal (fun a => ((s a : ℤ) : ℂ)) * M') a a'‖ ≤ N * (c * c') := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ k : Fin N, c * c' := Finset.sum_le_sum fun k _ => by
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, norm_mul, ns, ns, Matrix.conjTranspose_apply, norm_star, one_mul, mul_one]
        exact mul_le_mul (hx k a) (hy k a') (norm_nonneg _) ((norm_nonneg _).trans (hx k a))
    _ = _ := by simp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (A : Arc (E := E) 𝔅 N)
def iv (g : A.ArchimedeanUnitaryProduct) (i : A.I) : Matrix (Fin N) (Fin N) ℂ := (((g i).1)⁻¹ : GL (Fin N) ℂ).val
def tw (g : A.ArchimedeanUnitaryProduct) (x : 𝔅) (i : A.I) : Matrix (Fin N) (Fin N) ℂ := iv A g i * A.ψ i x
theorem conjTranspose_iv_mul_mul_iv (g : A.ArchimedeanUnitaryProduct) (i : A.I) : (iv A g i)ᴴ * A.S i * iv A g i = A.S i :=
  ucH (S_sq A i) (inv_mem (g i).2 : ((g i).1)⁻¹ ∈ UnitaryWhittaker.UC (A.S i))
theorem psi_gram (g : A.ArchimedeanUnitaryProduct) (x y : 𝔅) (i : A.I) :
    A.ψ i (star x * y) = A.S i * (tw A g x i)ᴴ * A.S i * tw A g y i := by
  have e : A.ψ i (star x) = A.S i * (A.ψ i x)ᴴ * A.S i := A.adj i x
  rw [map_mul, e, tw, tw, Matrix.conjTranspose_mul]
  calc _ = A.S i * (A.ψ i x)ᴴ * A.S i * A.ψ i y := rfl
    _ = A.S i * (A.ψ i x)ᴴ * ((iv A g i)ᴴ * A.S i * iv A g i) * A.ψ i y := by rw [conjTranspose_iv_mul_mul_iv]
    _ = _ := by simp only [Matrix.mul_assoc]
theorem gram_bd' (g : A.ArchimedeanUnitaryProduct) {x y : 𝔅} {c c' : ℝ} {i : A.I} (hx : ∀ a a', ‖tw A g x i a a'‖ ≤ c)
    (hy : ∀ a a', ‖tw A g y i a a'‖ ≤ c') (a a') : ‖A.ψ i (star x * y) a a'‖ ≤ N * (c * c') := by
  rw [psi_gram A g]
  exact ent_bd hx hy a a'
section pos
variable {i₀ : A.I} (hs₀ : ∀ p, A.sg i₀ p = 1) (hN : 0 < N)
include hs₀ hN
theorem eq_zero_of_star_mul_self (z : 𝔅) (h : star z * z = 0) : z = 0 := by
  have := A.simple
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine (A.ψ i₀).injective ?_
  have e := congrArg (A.ψ i₀) h
  have d : Matrix.diagonal (fun a => ((A.sg i₀ a : ℤ) : ℂ)) = 1 := by simp [hs₀]
  have s : A.ψ i₀ (star z) = (A.ψ i₀ z)ᴴ := by
    rw [A.adj, d]
    simp
  rw [map_mul, s, map_zero, Matrix.conjTranspose_mul_self_eq_zero] at e
  rw [e, map_zero]
theorem no_short_twisted_vector : ∃ c : ℝ, 0 < c ∧ ∀ (g : A.ArchimedeanUnitaryProduct) (u : FiniteAdelicUnits₃ E 𝔅), star u * u = 1 → ∀ x ∈ CocompactLatticeForms.AdelicUnitLattice u,
    (∀ i a a', ‖tw A g x i a a'‖ ≤ c) → x = 0 := by
  have := A.simple
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hY := Sf.fin_disc hN A (CocompactLatticeForms.StarLatticeProduct E 𝔅) 1 CocompactLatticeForms.isCompact_Qg₂
  set Y := {b : 𝔅 | (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ CocompactLatticeForms.StarLatticeProduct E 𝔅 ∧ ∀ i a a', ‖A.ψ i b a a'‖ ≤ 1}
  let ν : 𝔅 → ℝ := fun z => ∑ a, ∑ a', ‖A.ψ i₀ z a a'‖
  have ν0 : ∀ z, z ≠ 0 → 0 < ν z := fun z hz => by
    have : A.ψ i₀ z ≠ 0 := fun e => hz ((A.ψ i₀).injective (by rw [e, map_zero]))
    obtain ⟨a, a', h⟩ : ∃ a a', A.ψ i₀ z a a' ≠ 0 := by
      by_contra n
      push Not at n
      exact this (Matrix.ext n)
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨a', Finset.mem_univ _, norm_pos_iff.2 h⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Y, ν z < δ → z = 0 := by
    let F := hY.toFinset.filter (· ≠ 0)
    by_cases hF : F.Nonempty
    · obtain ⟨z₀, h₀, hm⟩ := Finset.exists_min_image F ν hF
      refine ⟨ν z₀, ν0 _ (Finset.mem_filter.1 h₀).2, fun z hz lt => ?_⟩
      by_contra n
      exact absurd (hm z (Finset.mem_filter.2 ⟨by simpa using hz, n⟩)) (not_le.2 lt)
    · refine ⟨1, one_pos, fun z hz _ => ?_⟩
      by_contra n
      exact hF ⟨z, Finset.mem_filter.2 ⟨by simpa using hz, n⟩⟩
  set P0 : ℝ := (N : ℝ) with hP0
  have P00 : 0 ≤ P0 := by positivity
  set K : ℝ := ((N : ℝ) * N + 1) * P0 + 1 with hK
  have K0 : 0 < K := by positivity
  set c : ℝ := min 1 (min δ 1 / K) with hc
  have c0 : 0 < c := lt_min one_pos (div_pos (lt_min δ0 one_pos) K0)
  have c1 : c ≤ 1 := min_le_left _ _
  have cK : c * c * K ≤ min δ 1 := by
    have h1 : c ≤ min δ 1 / K := min_le_right _ _
    have h2 : c * K ≤ min δ 1 := (le_div_iff₀ K0).1 h1
    nlinarith [mul_pos c0 K0]
  refine ⟨c, c0, fun g u hu x hx bx => ?_⟩
  have bg : ∀ i a a', ‖A.ψ i (star x * x) a a'‖ ≤ c * c * P0 := fun i a a' => by
    refine (gram_bd' A g (bx i) (bx i) a a').trans (le_of_eq ?_)
    rw [hP0]; ring
  have le1 : c * c * P0 ≤ 1 := by
    have : c * c * P0 ≤ c * c * K := by
      gcongr
      rw [hK]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) N)]
    exact this.trans (cK.trans (min_le_right _ _))
  have mY : star x * x ∈ Y := ⟨CocompactLatticeForms.gram_mem hu hx hx, fun i a a' => (bg i a a').trans le1⟩
  have lt : ν (star x * x) < δ := by
    have h1 : ν (star x * x) ≤ (N : ℝ) * N * (c * c * P0) := by
      calc ν (star x * x) ≤ ∑ a : Fin N, ∑ a' : Fin N, c * c * P0 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => bg _ a a'
        _ = _ := by simp; ring
    have h2 : (N : ℝ) * N * (c * c * P0) < c * c * K := by
      have : 0 < c * c := by positivity
      rw [hK]
      nlinarith [mul_nonneg this.le P00]
    exact h1.trans_lt (h2.trans_le (cK.trans (min_le_left _ _)))
  exact eq_zero_of_star_mul_self A hs₀ hN _ (hδ _ mY lt)
variable [Algebra ℚ 𝔅] [IsScalarTower ℚ E 𝔅] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (b : Module.Basis ι ℚ 𝔅) (hi : Function.Injective (Th A b)) (hd : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (WW A.I N))
include hi hd
theorem Th_bd : ∃ W : ℝ, 0 < W ∧ ∀ (y : ι → ℝ) (ρ : ℝ), 0 ≤ ρ → (∀ j, |y j| ≤ ρ) → ∀ i a a', ‖Th A b y i a a'‖ ≤ ρ * W := by
  refine ⟨∑ i, ∑ a, ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖ + 1, by positivity, fun y ρ r0 h i a a' => ?_⟩
  rw [Th_apply, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have s1 : ∑ j, ‖A.ψ i (b j) a a'‖ ≤ ∑ i, ∑ a, ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖ + 1 := by
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ a, ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖) (fun _ _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun a' => ∑ j, ‖A.ψ i (b j) a a'‖) (fun _ _ => by positivity) (Finset.mem_univ a')
  calc _ ≤ ∑ j, ρ * ‖A.ψ i (b j) a a'‖ := Finset.sum_le_sum fun j _ => by
        rw [Matrix.smul_apply, norm_smul, Real.norm_eq_abs]
        gcongr
        exact h j
    _ = ρ * ∑ j, ‖A.ψ i (b j) a a'‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr
theorem bas' [Nontrivial 𝔅] : ∃ r : ℝ, ∀ (g : A.ArchimedeanUnitaryProduct) (u : FiniteAdelicUnits₃ E 𝔅), star u * u = 1 → ∃ t : Module.Basis ι ℚ 𝔅,
    ∀ k, t k ∈ CocompactLatticeForms.AdelicUnitLattice u ∧ ∀ i a a', ‖tw A g (t k) i a a'‖ ≤ r := by
  obtain ⟨c, c0, hc⟩ := no_short_twisted_vector A hs₀ hN
  obtain ⟨D, D0, hD⟩ := CocompactLatticeForms.adelicTranslateLattice_dual (E := E) (𝔅 := 𝔅) A
  obtain ⟨c₀, hc₀⟩ := CocompactLatticeForms.exists_sublattice_matrix_det_sq_le b (CocompactLatticeForms.bt E 𝔅) (CocompactLatticeForms.bt_nondegenerate A) D
  obtain ⟨W, W0, hW⟩ := Th_bd A hs₀ hN b hi hd
  obtain ⟨r, hr⟩ := exists_bounded_off_hyperplane_of_no_short_vector (ι := ι) c₀ (c / W) (div_pos c0 W0)
  refine ⟨|r| * W, fun g u hu => ?_⟩
  obtain ⟨τ, d2, hτ⟩ := ex_tau A b hi hd (iv A g) (conjTranspose_iv_mul_mul_iv A g)
  obtain ⟨P, P0, P2, hP⟩ := hc₀ (CocompactLatticeForms.AdelicUnitLattice u) (CocompactLatticeForms.Lg_finitelyGenerated u) (CocompactLatticeForms.exists_nsmul_mem_Lg u) (hD u hu) D0
  have τ0 : τ.det ≠ 0 := fun e => by simp [e] at d2
  have tτ : ∀ x, ∀ i, tw A g x i = Th A b (τ *ᵥ fun j => (b.repr x j : ℝ)) i := fun x i => by
    rw [hτ, Th_rat, tw]
  set P' : Matrix ι ι ℝ := P * τᵀ with hP'
  have row : ∀ (z : ι → ℤ) (x : 𝔅), (∀ j, (b.repr x j : ℝ) = ∑ i, (z i : ℝ) * P i j) →
      ∀ j, ∑ i, (z i : ℝ) * P' i j = (τ *ᵥ fun j => (b.repr x j : ℝ)) j := fun z x h j => by
    have e : (fun j => (b.repr x j : ℝ)) = (fun i => (z i : ℝ)) ᵥ* P := funext h
    show ((fun i => (z i : ℝ)) ᵥ* P') j = _
    rw [e, ← Matrix.vecMul_transpose τ, Matrix.vecMul_vecMul]
  have wb : ∀ (x : 𝔅) (ρ : ℝ), 0 ≤ ρ → (∀ j, |(τ *ᵥ fun j => (b.repr x j : ℝ)) j| ≤ ρ) → ∀ i a a', ‖tw A g x i a a'‖ ≤ ρ * W :=
    fun x ρ r0 h i a a' => by
      rw [tτ]
      exact hW _ ρ r0 h i a a'
  have sh : ∀ z : ι → ℤ, z ≠ 0 → ¬ ∀ j, |∑ i, (z i : ℝ) * P' i j| < c / W := fun z z0 h => by
    obtain ⟨x, hx, hx0, hxj⟩ := hP z
    refine hx0 z0 (hc g u hu x hx fun i a a' => ?_)
    have := wb x (c / W) (by positivity) (fun j => by rw [← row z x hxj]; exact (h j).le) i a a'
    rwa [div_mul_cancel₀ _ W0.ne'] at this
  have dP : P'.det = P.det * τ.det := by rw [hP', Matrix.det_mul, Matrix.det_transpose]
  have hr' := hr P' (by rw [dP]; exact mul_ne_zero P0 τ0) (by rw [dP, mul_pow, d2, mul_one]; exact P2) sh
  let S : Set 𝔅 := {x | x ∈ CocompactLatticeForms.AdelicUnitLattice u ∧ ∀ i a a', ‖tw A g x i a a'‖ ≤ |r| * W}
  have top : Submodule.span ℚ S = ⊤ := by
    by_contra n
    obtain ⟨l, l0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    let v0 : ι → ℝ := fun j => ((l (b j) : ℚ) : ℝ)
    let v : ι → ℝ := v0 ᵥ* τ⁻¹
    have hv : v ᵥ* τ = v0 := by
      simp only [v]
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 τ0), Matrix.vecMul_one]
    have v00 : v ≠ 0 := fun e => l0 (b.ext fun j => by
      have := congrFun hv j
      rw [e, Matrix.zero_vecMul] at this
      simpa [v0] using this.symm)
    obtain ⟨z, z0, hne, hb⟩ := hr' v v00
    obtain ⟨x, hx, hx0, hxj⟩ := hP z
    have xs : x ∈ S := ⟨hx, fun i a a' => wb x |r| (abs_nonneg _)
      (fun j => by rw [← row z x hxj]; exact (hb j).le.trans (le_abs_self _)) i a a'⟩
    have lx : l x = 0 := hl (Submodule.subset_span xs)
    apply hne
    have e1 : ((l x : ℚ) : ℝ) = ∑ j, v0 j * (b.repr x j : ℝ) := by
      have e0 : l x = ∑ j, b.repr x j * l (b j) := by
        conv_lhs => rw [← b.sum_repr x, map_sum]
        simp only [map_smul, smul_eq_mul]
      rw [e0]
      push_cast
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [row z x hxj]
    have e2 : v ⬝ᵥ (τ *ᵥ fun j => (b.repr x j : ℝ)) = (v ᵥ* τ) ⬝ᵥ fun j => (b.repr x j : ℝ) := Matrix.dotProduct_mulVec _ _ _
    show v ⬝ᵥ _ = 0
    rw [e2, hv]
    show ∑ j, v0 j * (b.repr x j : ℝ) = 0
    rw [← e1, lx]
    simp
  obtain ⟨B, hB, hsp, hli⟩ := exists_linearIndependent ℚ S
  let t₀ : Module.Basis B ℚ 𝔅 := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hsp, top])
  let t := t₀.reindex (t₀.indexEquiv b)
  refine ⟨t, fun k => ?_⟩
  have : t k ∈ B := by
    simp only [t, Module.Basis.reindex_apply, t₀, Module.Basis.mk_apply]
    exact Subtype.prop _
  exact hB this
end pos
end UnitaryTraceFormula.CocompactUnitaryLattice
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexOrder
open NumberField MeasureTheory
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CocompactUnitaryLattice
variable {N : ℕ}
theorem unitary_val_eq {S : Matrix (Fin N) (Fin N) ℂ} (hS : S * S = 1) (h : UnitaryWhittaker.UC S) :
    h.1.val = S * ((h.1)⁻¹ : GL (Fin N) ℂ).valᴴ * S := by
  set x := ((h.1)⁻¹ : GL (Fin N) ℂ).val with hx
  have e : xᴴ * S * x = S := ucH hS (inv_mem h.2 : (h.1)⁻¹ ∈ UnitaryWhittaker.UC S)
  have k : x * h.1.val = 1 := by rw [hx, ← Units.val_mul]; simp
  calc h.1.val = (S * S) * h.1.val := by rw [hS, Matrix.one_mul]
    _ = S * (xᴴ * S * x) * h.1.val := by rw [e]
    _ = S * xᴴ * S * (x * h.1.val) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [k, Matrix.mul_one]
theorem isClosed_unitary₂ (S : Matrix (Fin N) (Fin N) ℂ) : IsClosed ((UnitaryWhittaker.UC S : Subgroup (GL (Fin N) ℂ)) : Set (GL (Fin N) ℂ)) := by
  have c : Continuous fun g : GL (Fin N) ℂ => g.val := Units.continuous_val
  exact isClosed_eq ((c.matrix_mul continuous_const).matrix_mul c.matrix_conjTranspose) continuous_const
theorem exists_isCompact_unitary_of_inv_bounded {S : Matrix (Fin N) (Fin N) ℂ} (hS : S * S = 1) (B : ℝ) : ∃ Q : Set (UnitaryWhittaker.UC S), IsCompact Q ∧
    ∀ h : UnitaryWhittaker.UC S, (∀ a a', ‖((h.1)⁻¹ : GL (Fin N) ℂ).val a a'‖ ≤ B) → h ∈ Q := by
  let Kb : Set (Matrix (Fin N) (Fin N) ℂ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 B
  have cK : IsCompact Kb := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 B
  have cf : Continuous fun x : Matrix (Fin N) (Fin N) ℂ => (S * xᴴ * S, MulOpposite.op x) :=
    (((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const)).prodMk MulOpposite.continuous_op
  have C₁ := cK.image cf
  have H := Units.isClosedEmbedding_embedProduct.isCompact_preimage C₁
  refine ⟨_, (isClosed_unitary₂ S).isClosedEmbedding_subtypeVal.isCompact_preimage H, fun h hb => ?_⟩
  refine ⟨((h.1)⁻¹ : GL (Fin N) ℂ).val, fun a _ b _ => ?_, ?_⟩
  · simpa using hb a b
  · show (_, _) = (h.1.val, MulOpposite.op ((h.1)⁻¹ : GL (Fin N) ℂ).val)
    rw [← unitary_val_eq hS]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (A : Arc (E := E) 𝔅 N)
theorem gl_mem (i : A.I) (γ : UnitarySubgroupOfUnits 𝔅) : A.gl i γ.1 ∈ UnitaryWhittaker.UC (A.S i) := by
  set M := A.ψ i γ.1.val with hM
  have e : A.ψ i (star γ.1.val) = A.S i * Mᴴ * A.S i := A.adj i _
  have u : star γ.1.val * γ.1.val = 1 := congrArg Units.val γ.2
  have h1 : (A.S i * Mᴴ * A.S i) * M = 1 := by
    rw [← e, hM, ← map_mul, u, map_one]
  have h2 : M * (A.S i * Mᴴ * A.S i) = 1 := mul_eq_one_comm.1 h1
  show M * A.S i * Mᴴ = A.S i
  calc M * A.S i * Mᴴ = (M * (A.S i * Mᴴ * A.S i)) * A.S i := by
        simp only [Matrix.mul_assoc, S_sq, Matrix.mul_one]
    _ = _ := by rw [h2, Matrix.one_mul]
variable [Algebra ℚ 𝔅] [IsScalarTower ℚ E 𝔅] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {i₀ : A.I} (hs₀ : ∀ p, A.sg i₀ p = 1) (hN : 0 < N)
  (b : Module.Basis ι ℚ 𝔅) (hi : Function.Injective (Th A b)) (hd : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (WW A.I N))
include hs₀ hN hi hd
theorem exists_isCompact_cocompact_unitary : ∃ Q : Set (A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅), IsCompact Q ∧ ∀ x : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅, ∃ (γ : UnitarySubgroupOfUnits 𝔅) (y : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅), y ∈ Q ∧
    (∀ i, (x.1 i).1 = A.gl i γ.1 * (y.1 i).1) ∧ x.2 = rationalUnitaryInclusion γ * y.2 := by
  have := A.simple
  have : Nontrivial 𝔅 := inferInstance
  obtain ⟨r, hr⟩ := bas' A hs₀ hN b hi hd
  have ug : ∀ g : FiniteAdelicUnitaryGroup₃ E 𝔅, star (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1 * (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1 = 1 := fun g => (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).2
  choose t ht using fun x : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅 => hr x.1 _ (ug x.2)
  set r' := |r| with hr'
  set C : ℝ := N * (r' * r') with hC
  have hY := Sf.fin_disc hN A (CocompactLatticeForms.StarLatticeProduct E 𝔅) C CocompactLatticeForms.isCompact_Qg₂
  set Y := {b : 𝔅 | (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ CocompactLatticeForms.StarLatticeProduct E 𝔅 ∧ ∀ i a a', ‖A.ψ i b a a'‖ ≤ C}
  let gram : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅 → ι → ι → 𝔅 := fun g i k => star (t g i) * t g k
  have bx : ∀ g i i' a a', ‖tw A g.1 (t g i) i' a a'‖ ≤ r' := fun g i i' a a' =>
    ((ht g i).2 i' a a').trans (le_abs_self _)
  have mg : ∀ g i k, gram g i k ∈ Y := fun g i k =>
    ⟨CocompactLatticeForms.gram_mem (ug g.2) (ht g i).1 (ht g k).1, fun i' a a' => gram_bd' A g.1 (bx g i i') (bx g k i') a a'⟩
  have fG : (Set.range gram).Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hY).subset (by
    rintro _ ⟨g, rfl⟩ i k
    exact mg g i k)
  obtain ⟨R, hR⟩ : ∃ R : Finset (A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅), ∀ g, ∃ g₀ ∈ R, gram g₀ = gram g := by
    have := fG.to_subtype
    have := Fintype.ofFinite (Set.range gram)
    let sec : Set.range gram → A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅 := fun G => G.2.choose
    refine ⟨Finset.univ.image sec, fun g => ⟨sec ⟨_, g, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
    exact Exists.choose_spec (p := fun x => gram x = gram g) ⟨g, rfl⟩
  let co : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅 → ι → FiniteAdelicAlgebra E 𝔅 := fun g₀ i => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] ((t g₀).repr 1 i • (1 : 𝔅))
  let QR : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅 → Set (FiniteAdelicAlgebra E 𝔅) := fun g₀ =>
    (fun p : ι → FiniteAdelicAlgebra E 𝔅 => ∑ i, p i * co g₀ i) '' Set.pi Set.univ fun _ => (CocompactLatticeForms.Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅))
  let QQ : Set (FiniteAdelicAlgebra E 𝔅) := ⋃ g₀ ∈ (R : Set (A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅)), QR g₀
  have cQ : IsCompact QQ := R.finite_toSet.isCompact_biUnion fun g₀ _ =>
    (isCompact_univ_pi fun _ => CocompactLatticeForms.isCompact_integralAdelicLattice₂).image (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
  let Bd : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E 𝔅 → ℝ := fun g₀ => ∑ k, |((t g₀).repr 1 k : ℝ)| * r'
  have Bd0 : ∀ g₀, 0 ≤ Bd g₀ := fun g₀ => Finset.sum_nonneg fun _ _ => by positivity
  set B : ℝ := ∑ g₀ ∈ R, Bd g₀ with hB
  choose Qi cQi mQi using fun i : A.I => exists_isCompact_unitary_of_inv_bounded (S_sq A i) B
  refine ⟨(Set.pi Set.univ Qi) ×ˢ _, (isCompact_univ_pi cQi).prod (CocompactLatticeForms.cpt_of cQ), fun g => ?_⟩
  obtain ⟨g₀, hg₀, e⟩ := hR g
  obtain ⟨γ, hγ⟩ := CocompactLatticeForms.exU (eq_zero_of_star_mul_self A hs₀ hN) (t g) (t g₀) fun i k => (congrFun (congrFun e i) k).symm
  set h : FiniteAdelicUnitaryGroup₃ E 𝔅 := rationalUnitaryInclusion γ * g.2 with hh
  let hI : A.ArchimedeanUnitaryProduct := fun i => ⟨A.gl i γ.1, gl_mem A i γ⟩ * g.1 i
  refine ⟨γ⁻¹, (hI, h), ⟨fun i _ => mQi i _ fun a a' => ?_, ?_⟩, fun i => ?_, by rw [hh, map_inv]; group⟩
  · have e3 : (hI i).1 = A.gl i γ.1 * (g.1 i).1 := rfl
    have key : ∀ k, ((hI i).1⁻¹ : GL (Fin N) ℂ).val * A.ψ i (t g₀ k) = tw A g.1 (t g k) i := fun k => by
      have e4 : A.ψ i (t g₀ k) = (A.gl i γ.1).val * A.ψ i (t g k) := by
        rw [hγ, map_mul]
        rfl
      have e5 : ((A.gl i γ.1)⁻¹ : GL (Fin N) ℂ).val * (A.gl i γ.1).val = 1 := by
        rw [← Units.val_mul]
        simp
      rw [e3, mul_inv_rev, Units.val_mul, e4, tw, iv, Matrix.mul_assoc, ← Matrix.mul_assoc _ (A.gl i γ.1).val, e5, Matrix.one_mul]
    have one : ∑ k, (((t g₀).repr 1 k : ℚ) : ℂ) • A.ψ i (t g₀ k) = 1 := by
      rw [← map_one (A.ψ i)]
      conv_rhs => rw [← (t g₀).sum_repr 1, map_sum]
      exact Finset.sum_congr rfl fun k _ => (CocompactLatticeForms.psi_q A i _ _).symm
    have ex : ((hI i).1⁻¹ : GL (Fin N) ℂ).val = ∑ k, (((t g₀).repr 1 k : ℚ) : ℂ) • tw A g.1 (t g k) i := by
      rw [← Matrix.mul_one ((hI i).1⁻¹ : GL (Fin N) ℂ).val, ← one, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, key]
    rw [ex, Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have s1 : ∑ k, ‖((((t g₀).repr 1 k : ℚ) : ℂ) • tw A g.1 (t g k) i) a a'‖ ≤ Bd g₀ := Finset.sum_le_sum fun k _ => by
      rw [Matrix.smul_apply, norm_smul]
      have n1 : ‖(((t g₀).repr 1 k : ℚ) : ℂ)‖ = |((t g₀).repr 1 k : ℝ)| := by simp
      rw [n1]
      exact mul_le_mul_of_nonneg_left (bx g k i a a') (abs_nonneg _)
    exact s1.trans (Finset.single_le_sum (f := Bd) (fun x _ => Bd0 x) hg₀)
  · show h ∈ _
    set x : FiniteAdelicAlgebra E 𝔅 := (h⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 with hx
    have xe : x = (g.2⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] (γ⁻¹).1.val := by
      rw [hx, hh, mul_inv_rev, ← CocompactLatticeForms.rationalUnitary_inv_val]
      rfl
    have pm : ∀ i, x * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g₀ i = (g.2⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g i := fun i => by
      have k : (γ⁻¹).1.val * t g₀ i = t g i := by
        rw [hγ, ← mul_assoc, ← Units.val_mul]
        simp
      rw [xe, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, k]
    have xq : x ∈ QQ := Set.mem_biUnion (Finset.mem_coe.2 hg₀) ⟨fun i => x * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g₀ i, fun i _ => ?_, ?_⟩
    · have hi' : star x = h.1.1 := by
        have e1 : (h⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1 = star h.1 := (eq_inv_of_mul_eq_one_left h.2).symm ▸ rfl
        rw [hx, e1]
        simp
      exact ⟨x, xq, show (star x, MulOpposite.op x) = (h.1.1, MulOpposite.op x) by rw [hi']⟩
    · show x * _ ∈ _
      rw [pm]
      exact (ht g i).1
    · have one : ∑ i, t g₀ i * ((t g₀).repr 1 i • (1 : 𝔅)) = 1 := by
        conv_rhs => rw [← (t g₀).sum_repr 1]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_one]
      show ∑ i, x * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g₀ i * co g₀ i = x
      simp only [co, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Finset.mul_sum, ← TensorProduct.tmul_sum, one]
      exact mul_one x
  · have e3 : (hI i).1 = A.gl i γ.1 * (g.1 i).1 := rfl
    show (g.1 i).1 = A.gl i (γ⁻¹).1 * (hI i).1
    rw [e3, show (γ⁻¹).1 = (γ.1)⁻¹ from rfl, map_inv, inv_mul_cancel_left]
end UnitaryTraceFormula.CocompactUnitaryLattice
end
end
