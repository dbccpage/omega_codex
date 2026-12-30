import Gln.GaussianModel.Cohomology.Rank.Comparability
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace GaussianCohomology
open RamanujanBound Function Filter Topology Matrix
variable {R : Type} [Ring R] [Norm R] [Neumann R]

section
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (A A' : Matrix ι κ R) (B : Matrix κ μ R)

omit [Norm R] [Neumann R] [Fintype μ] in
theorem vecMulLinear_mul : (A * B).vecMulLinear = B.vecMulLinear ∘ₗ A.vecMulLinear := LinearMap.ext fun _ => (vecMul_vecMul ..).symm

omit [Norm R] [Neumann R] [Fintype κ] in
theorem vecMulLinear_bijective : Bijective (vecMulLinear : Matrix ι κ R → _) := by classical exact Matrix.toLinearMapRight'.bijective

@[simp] theorem mrank_nonneg : 0 ≤ mrank A := realModuleDim_nonneg
@[simp] theorem mrank_eq_zero_iff : mrank A = 0 ↔ A = 0 := linearMapRealRank_eq_zero_iff.trans (vecMulLinear_bijective.1.eq_iff' (LinearMap.ext vecMul_zero))
@[simp] theorem mrank_zero : mrank (0 : Matrix ι κ R) = 0 := by simp
@[simp] theorem mrank_neg : mrank (-A) = mrank A := (congrArg linearMapRealRank (LinearMap.ext fun v => vecMul_neg v A)).trans (linearMapRealRank_neg A.vecMulLinear)

theorem mrank_add_le : mrank (A + A') ≤ mrank A + mrank A' :=
  (congrArg linearMapRealRank (LinearMap.ext (vecMul_add A A'))).trans_le (linearMapRealRank_add_le A.vecMulLinear A'.vecMulLinear)

theorem mrank_sub_le : mrank (A - A') ≤ mrank A + mrank A' := by simpa [sub_eq_add_neg] using mrank_add_le A (-A')

theorem abs_mrank_sub_le : |mrank A - mrank A'| ≤ mrank (A - A') :=
  abs_sub_le_iff.2 ⟨by simpa using mrank_add_le (A - A') A', by simpa [add_comm] using mrank_sub_le A (A - A')⟩

theorem mrank_mul_le_left : mrank (A * B) ≤ mrank A := by rw [mrank, vecMulLinear_mul]; exact linearMapRealRank_comp_le_right ..
theorem mrank_mul_le_right : mrank (A * B) ≤ mrank B := by rw [mrank, vecMulLinear_mul]; exact linearMapRealRank_comp_le_left ..

theorem mrank_frobenius (C : Matrix μ ν R) : mrank (A * B) + mrank (B * C) ≤ mrank B + mrank (A * B * C) := by
  simp only [mrank, vecMulLinear_mul]; exact (add_comm ..).trans_le (linearMapRealRank_frobenius ..)

theorem mrank_le_height : mrank A ≤ Fintype.card ι := (linearMapRealRank_le_src _).trans (by simp)
theorem mrank_le_width : mrank A ≤ Fintype.card κ := (linearMapRealRank_le_tgt _).trans (by simp)

theorem mrank_le_sum : mrank A ≤ ∑ i, ∑ j, ‖A i j‖ := by
  classical
  rw [← Fintype.sum_prod_type']
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (by simp)) (moduleDim_eq_tot.trans_le ((Dimension.rk_le_entries _).trans (by simp [ENNReal.ofReal_sum_of_nonneg])))

theorem norm_le_mrank (i j) : ‖A i j‖ ≤ mrank A := by
  classical exact le_of_eq_of_le (by simp) (norm_le_realDim (.proj j ∘ₗ A.vecMulLinear.range.subtype) ⟨_, Pi.single i 1, rfl⟩)

theorem mrank_unique [Unique ι] [Unique κ] : mrank A = ‖A default default‖ := ((mrank_le_sum A).trans (by simp)).antisymm (norm_le_mrank ..)

theorem mrank_submatrix_le (e : μ → ι) (f : ν → κ) : mrank (A.submatrix e f) ≤ mrank A := by
  classical
  convert (mrank_mul_le_left _ (submatrix 1 id f)).trans (mrank_mul_le_right (submatrix 1 e id) A)
  ext; simp [Matrix.mul_apply, Matrix.one_apply]

@[simp] theorem mrank_submatrix (e : μ ≃ ι) (f : ν ≃ κ) : mrank (A.submatrix e f) = mrank A :=
  (mrank_submatrix_le ..).antisymm (by simpa using mrank_submatrix_le (A.submatrix e f) e.symm f.symm)

theorem lrank_eq_realDim {L M N : Type} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : L →ₗ[R] N}
    (p : L →ₗ[R] M) (i : M →ₗ[R] N) (s : Surjective p) (j : Injective i) (w : ∀ x, i (p x) = f x) : linearMapRealRank f = rdim R M := by
  rw [← show i ∘ₗ p = f from LinearMap.ext w, linearMapRealRank, LinearMap.range_comp_of_range_eq_top i (p.range_eq_top_of_surjective s)]; exact linearMapRealRank_of_injective j

@[simp] theorem mrank_fromBlocks (D : Matrix μ ν R) : mrank (.fromBlocks A 0 0 D) = mrank A + mrank D :=
  (lrank_eq_realDim (A.vecMulLinear.rangeRestrict.prodMap D.vecMulLinear.rangeRestrict ∘ₗ (LinearEquiv.sumArrowLequivProdArrow ι μ R R).toLinearMap)
    ((LinearEquiv.sumArrowLequivProdArrow κ ν R R).symm.toLinearMap ∘ₗ A.vecMulLinear.range.subtype.prodMap D.vecMulLinear.range.subtype)
    ((A.vecMulLinear.surjective_rangeRestrict.prodMap D.vecMulLinear.surjective_rangeRestrict).comp (Equiv.sumArrowEquivProdArrow ..).surjective)
    ((Equiv.sumArrowEquivProdArrow ..).symm.injective.comp (Subtype.val_injective.prodMap Subtype.val_injective))
    fun v => by rw [vecMulLinear_apply, vecMul_fromBlocks]; simp only [vecMul_zero, add_zero, zero_add]; rfl).trans realModuleDim_prod

@[simp] theorem mrank_diagonal [DecidableEq ι] (d : ι → R) : mrank (.diagonal d) = ∑ i, ‖d i‖ := by
  let p (i) : R →ₗ[R] R ∙ d i := .toSpanSingleton R (R ∙ d i) ⟨d i, Submodule.mem_span_singleton_self _⟩
  have s (i) : Surjective (p i) := fun x => (Submodule.mem_span_singleton.1 x.2).imp fun _ => Subtype.ext
  rw [mrank, lrank_eq_realDim (.piMap p) (.piMap fun i => (R ∙ d i).subtype) (.piMap s) (.piMap fun i => (R ∙ d i).injective_subtype)]
  exacts [by simp only [realModuleDim_pi, realDim_span_singleton], fun v => funext fun i => (vecMul_diagonal v d i).symm]

@[simp] theorem mrank_one [DecidableEq ι] : mrank (1 : Matrix ι ι R) = Fintype.card ι := by simpa using mrank_diagonal fun _ : ι => (1 : R)

theorem mrank_sylvester : mrank A + mrank B ≤ Fintype.card κ + mrank (A * B) := by classical simpa using mrank_frobenius A 1 B

theorem exists_factor_of_mrank_le {A : Matrix ι κ R} {D : Matrix μ ν R} (h : mrank A ≤ mrank D) : ∃ (P : Matrix ι μ R) (Q : Matrix ν κ R), P * D * Q = A := by
  obtain ⟨j, i⟩ := exists_injective_of_realDim_le h
  obtain ⟨P, p⟩ := Module.projective_lifting_property _ (j ∘ₗ A.vecMulLinear.rangeRestrict) D.vecMulLinear.surjective_rangeRestrict
  obtain ⟨Q, q⟩ := exists_extend_of_ker (D.vecMulLinear.range.subtype ∘ₗ j) A.vecMulLinear.range.subtype
    ((LinearMap.ker_eq_bot.2 (by exact Subtype.val_injective.comp i)).trans_le bot_le)
  obtain ⟨P, rfl⟩ := vecMulLinear_bijective.2 P
  obtain ⟨Q, rfl⟩ := vecMulLinear_bijective.2 Q
  refine ⟨P, Q, ext_iff_vecMul.2 fun v => ?_⟩
  rw [← vecMul_vecMul, ← vecMul_vecMul]; exact congr(($p v).1 ᵥ* Q).trans (DFunLike.congr_fun q (A.vecMulLinear.rangeRestrict v))

theorem Neumann.exists_factor {x y : R} (h : ‖x‖ ≤ ‖y‖) : ∃ a b, a * y * b = x := by
  obtain ⟨P, Q, e⟩ := exists_factor_of_mrank_le (A := diagonal fun _ : Unit => x) (D := diagonal fun _ : Unit => y) (by simpa)
  exact ⟨P () (), Q () (), by simpa [Matrix.mul_apply] using congr($e () ())⟩

theorem Neumann.exists_norm_mul (x y : R) : ∃ θ, ‖x‖ * ‖y‖ ≤ ‖x * θ * y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h | h <;> obtain ⟨a, b, e⟩ := exists_factor h
  · obtain ⟨z, r⟩ := regular x
    exact ⟨z * a, (mul_le_of_le_one_right (nonneg x) (le_one y)).trans
      (le_of_eq_of_le (by congr 1; linear_combination (norm := noncomm_ring) -r - x * z * e) (mul_le_left _ b))⟩
  · obtain ⟨z, r⟩ := regular y
    exact ⟨b * z, (mul_le_of_le_one_left (nonneg y) (le_one x)).trans
      (le_of_eq_of_le (by congr 1; linear_combination (norm := noncomm_ring) -r - e * z * y) (mul_le_right a _))⟩

theorem exact_iff_mrank : Exact A.vecMulLinear B.vecMulLinear ↔ A * B = 0 ∧ mrank A + mrank B = Fintype.card κ := by
  rw [exact_iff_linearMapRealRank, ← vecMulLinear_mul, ← linearMapRealRank_eq_zero_iff]; exact and_congr (mrank_eq_zero_iff _) (by simp [mrank])

end

theorem Neumann.of_equiv {A : Type} [Ring A] [Norm A] (e : A ≃+* R) (h : ∀ x, ‖x‖ = ‖e x‖) : Neumann A where
  norm_one := by simp [h]
  eq_zero := by simp [h]
  add_le := by simp [h, add_le]
  mul_le_left := by simp [h, mul_le_left]
  mul_le_right := by simp [h, mul_le_right]
  add a b c d := by simp only [h, map_add]; apply add <;> simp [← map_mul, a, b, c, d]
  regular x := by simpa [e.surjective.exists, ← map_mul] using regular (e x)
  complete x k := by simpa [h, e.surjective.exists] using complete (e ∘ x) (by simpa [h] using k)
  prime {x y} := by simpa [e.surjective.exists, ← map_mul] using prime (x := e x) (y := e y)

scoped instance normOpposite : Norm Rᵐᵒᵖ := ⟨fun x => ‖x.unop‖⟩

open MulOpposite Neumann in
instance : Neumann Rᵐᵒᵖ where
  norm_one := one (R := R)
  eq_zero h := unop_injective (eq_zero h)
  add_le _ _ := add_le (R := R) ..
  mul_le_left _ _ := mul_le_right (R := R) ..
  mul_le_right _ _ := mul_le_left (R := R) ..
  add a b c d := add (R := R) congr(unop $a) congr(unop $b) congr(unop $d) congr(unop $c)
  regular := RegularRing.regular
  complete x h := let ⟨y, t⟩ := complete (unop ∘ x) h; ⟨op y, t⟩
  prime a b := let ⟨θ, h⟩ := prime (unop_injective.ne b) (unop_injective.ne a); ⟨op θ, fun z => h ((mul_assoc ..).trans congr(unop $z))⟩

section
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

scoped instance normEnd : Norm (Module.End R M) := ⟨fun f => linearMapRealRank f / rdim R M⟩

theorem norm_end (f : Module.End R M) : ‖f‖ = linearMapRealRank f / rdim R M := rfl

variable [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]

theorem exists_limit_linearMapRealRank (f : ℕ → M →ₗ[R] N) (h : Summable fun n => linearMapRealRank (f (n + 1) - f n)) : ∃ g, Tendsto (fun n => linearMapRealRank (f n - g)) atTop (𝓝 0) := by
  obtain ⟨m, p, s, -, -, a⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨n, q, t, -, -, b⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  obtain ⟨g, l⟩ := Dimension.exists_limit (fun n => t ∘ₗ f n ∘ₗ p) (ne_top_of_le_ne_top h.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => by
    rw [Dimension.rk_sub_rev, ← LinearMap.comp_sub, ← LinearMap.sub_comp, linearMapRealRank, ← moduleDim_eq_realDim, moduleDim_eq_tot]
    exact (Dimension.rk_comp_le_right ..).trans (Dimension.rk_comp_le_left ..)))
  refine ⟨q ∘ₗ g ∘ₗ s, squeeze_zero (by simp) (fun n => ?_) ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp l)⟩
  rw [Function.comp_apply, Dimension.rk, ← moduleDim_eq_tot]
  refine le_of_eq_of_le ?_ ((linearMapRealRank_comp_le_right q _).trans (linearMapRealRank_comp_le_left _ s))
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc, a]; simp [← LinearMap.comp_assoc, b]

instance [Nontrivial M] : Neumann (Module.End R M) :=
  have p := realDim_pos (R := R) (N := M)
  { norm_one := (div_eq_one_iff_eq p.ne').2 linearMapRealRank_id
    eq_zero := by simp [norm_end, p.ne']
    add_le f g := by simp only [norm_end]; grw [linearMapRealRank_add_le, add_div]
    mul_le_left _ _ := div_le_div_of_nonneg_right (linearMapRealRank_comp_le_left ..) p.le
    mul_le_right _ _ := div_le_div_of_nonneg_right (linearMapRealRank_comp_le_right ..) p.le
    add {e f} a b c d := by
      simp only [norm_end]
      rw [← add_div, (linearMapRealRank_add_le e f).antisymm (by simpa [← Module.End.mul_eq_comp, mul_add, add_mul, a, b, c] using linearMapRealRank_frobenius e (e + f) f)]
    regular := RegularRing.regular
    complete f h := (exists_limit_linearMapRealRank f (.of_nonneg_of_le (by simp) (fun n => (div_le_iff₀ p).1 (h n))
      ((summable_geometric_of_lt_one (by norm_num) two_inv_lt_one).mul_right _))).imp fun _ t => by simpa [norm_end] using t.div_const (rdim R M)
    prime {f g} a b := by
      have key {f : Module.End R M} (n : f ≠ 0) : ∃ (x : M) (φ : M →ₗ[R] R), φ (f x) ≠ 0 :=
        (DFunLike.ne_iff.1 n).imp fun x h => (exists_functional (f x)).imp fun φ e z => h (by rw [← e, z]; simp)
      obtain ⟨u, ψ, a⟩ := key a; obtain ⟨v, φ, b⟩ := key b
      obtain ⟨θ, h⟩ := Neumann.prime b a
      exact ⟨φ.smulRight (θ • u), fun z => h (by simpa [mul_assoc] using congr(ψ ($z v)))⟩ }

end

variable {ι : Type} [Fintype ι]

scoped instance normMatrix : Norm (Matrix ι ι R) := ⟨fun A => mrank A / Fintype.card ι⟩

theorem norm_matrix (A : Matrix ι ι R) : ‖A‖ = mrank A / Fintype.card ι := rfl

instance [DecidableEq ι] [Nonempty ι] : Neumann (Matrix ι ι R) :=
  have := Neumann.nontrivial R
  .of_equiv (R := (Module.End R (ι → R))ᵐᵒᵖ) ⟨(Equiv.ofBijective _ vecMulLinear_bijective).trans MulOpposite.opEquiv,
    fun A B => congrArg MulOpposite.op (vecMulLinear_mul A B), fun A B => congrArg MulOpposite.op (LinearMap.ext (vecMul_add A B))⟩
    fun A => congrArg (mrank A / ·) (by simp)

end GaussianCohomology
