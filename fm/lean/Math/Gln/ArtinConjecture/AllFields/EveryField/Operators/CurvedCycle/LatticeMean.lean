import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
noncomputable section
open Matrix MeasureTheory Set Module NumberField
namespace ArtinAllFields.EF.Op.CurvedCycle.Cv
open ArtinSoluble.L.Op
variable {k I D V : Type} [Field k] [NumberField k] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [AddCommGroup V]

def HasInt {X : Type} [MeasureSpace X] (f : X → ℂ) (x : ℂ) : Prop := Integrable f ∧ ∫ t, f t = x

theorem moment {ρ : ℝ} (h : 0 < ρ) (m : ℕ) : HasInt (fun z : ℂ => star z ^ m * Real.exp (-ρ * ‖z‖ ^ 2)) (0 ^ m * (Real.pi / ρ)) := by
  constructor
  · refine ((integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun r => r ^ m * Real.exp (-ρ * r ^ 2))).2 ?_).mono' (by fun_prop) (.of_forall fun z => ?_)
    · have := integrableOn_rpow_mul_exp_neg_mul_sq h (s := (m + 1 : ℕ)) (neg_one_lt_zero.trans_le (Nat.cast_nonneg _))
      simp only [Real.rpow_natCast, pow_succ' _ m] at this; simpa [mul_assoc] using this
    · rw [norm_mul, Complex.norm_real]; simp
  obtain rfl | m0 := eq_or_ne m 0
  · simp only [pow_zero, one_mul]; rw [integral_complex_ofReal, GaussianFourier.integral_rexp_neg_mul_sq_norm h]; simp
  obtain ⟨a, ha⟩ : ∃ a : Circle, (a : ℂ) ^ m = -1 := ⟨Circle.exp (Real.pi / m), by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1; push_cast; field_simp⟩
  have := (rotation a).measurePreserving.integral_comp (rotation a).toHomeomorph.measurableEmbedding fun z : ℂ => star z ^ m * Real.exp (-ρ * ‖z‖ ^ 2)
  simp only [rotation_apply, norm_mul, Circle.norm_coe, one_mul, ← star_pow, mul_pow, ha, neg_mul, star_neg, integral_neg] at this ⊢
  rw [zero_pow m0]; linear_combination -this / 2

theorem hasIntegral_antiholomorphic_mul_gaussian_via_fock {ρ : ℝ} (h : 0 < ρ) (Q : MvPolynomial I ℂ) :
    HasInt (fun y : I → ℂ => Q.eval (star y) * ∏ i, (Real.exp (-ρ * ‖y i‖ ^ 2) : ℂ)) (Q.eval 0 * (Real.pi / ρ) ^ Fintype.card I) := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q a b => simp only [map_add, add_mul]; exact ⟨a.1.add b.1, by rw [integral_add a.1 b.1, a.2, b.2]⟩
  | monomial m c =>
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_pow, mul_assoc, ← Finset.prod_mul_distrib, Pi.star_apply]
    refine ⟨(Integrable.fintype_prod fun i => (moment h (m i)).1).const_mul c, ?_⟩
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod fun i (z : ℂ) => star z ^ m i * Real.exp (-ρ * ‖z‖ ^ 2)]
    simp only [(moment h _).2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Pi.zero_apply]

theorem HasInt.mulVec {f : (D → ℝ) → ℂ} {x} (h : HasInt f x) {M : Matrix D D ℝ} (hM : M.det ≠ 0) : HasInt (fun τ => f (M *ᵥ τ)) (|M.det|⁻¹ • x) := by
  have e := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have i : Integrable f (.map (toLin' M) volume) := e ▸ h.1.smul_measure ENNReal.ofReal_ne_top
  have m := (toLin' M).continuous_of_finiteDimensional.measurable
  exact ⟨i.comp_measurable m, (integral_map m.aemeasurable i.1).symm.trans (by simp [e, h.2])⟩

theorem HasInt.comp {X Y : Type} [MeasureSpace X] [MeasureSpace Y] {f : Y → ℂ} {x} (h : HasInt f x) {e : X ≃ᵐ Y} (he : MeasurePreserving e) : HasInt (fun t => f (e t)) x :=
  ⟨he.integrable_comp_of_integrable h.1, (he.integral_comp' f).trans h.2⟩

theorem HasInt.tiles {f : (D → ℝ) → ℂ} {x} (h : HasInt f x) (y : D → ℝ) : ∑' n : D → ℤ, ∫ τ in Icc 0 1, f ((fun d => y d + n d) - τ) = x := by
  let p (t : D → ℝ) (d : D) := ⌈t d - y d⌉
  have m : Measurable p := measurable_pi_iff.2 fun d => ((measurable_pi_apply d).sub_const _).ceil
  have := integral_iUnion (fun n => m (measurableSet_singleton n)) (pairwise_disjoint_fiber p) h.1.integrableOn
  rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ, Measure.restrict_univ, h.2] at this
  refine (tsum_congr fun n => ?_).trans this.symm
  rw [← (Measure.measurePreserving_sub_left volume fun d => y d + n d).setIntegral_preimage_emb (measurableEmbedding_subLeft _) f]
  refine setIntegral_congr_set (Measure.univ_pi_Ico_ae_eq_Icc.symm.trans (.of_eq ?_))
  refine Set.ext fun τ => ?_
  simp only [mem_univ_pi, mem_preimage, mem_singleton_iff, funext_iff, p, Int.ceil_eq_iff, Pi.sub_apply, mem_Ico, Pi.zero_apply, Pi.one_apply]
  exact forall_congr' fun d => by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

theorem closure_le_per {φ : V → ℂ} {b : D → V} (h : ∀ d, φ.Periodic (b d)) : AddSubgroup.closure (range b) ≤ Tm.per φ :=
  (AddSubgroup.closure_le _).2 (range_subset_iff.2 h)

section
variable [Module ℚ V] (b δ : Basis D ℚ V) {φ : V → ℂ}

theorem full_closure : Tm.Full (.closure (range b)) := fun x => by
  obtain ⟨⟨n, n0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (S := ℚ) (b.repr x)
  have : n • x ∈ AddSubgroup.closure (range b) := by
    rw [← b.sum_repr x, Finset.smul_sum]
    refine sum_mem fun d _ => ?_
    obtain ⟨z, hz : (z : ℚ) = n • _⟩ := h d
    rw [← smul_assoc, ← hz, Int.cast_smul_eq_zsmul]; exact zsmul_mem (AddSubgroup.subset_closure (mem_range_self d)) _
  refine ⟨n.natAbs, by simpa using n0, ?_⟩
  rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]; exact zsmul_mem this _

variable (hφ : ∃ L, IsLattice L ∧ ∀ x, φ x ≠ 0 → x ∈ L)
include hφ

theorem finite_out : (Function.support fun q : V ⧸ AddSubgroup.closure (range b) => φ q.out).Finite := by
  obtain ⟨L, hL, h⟩ := hφ
  exact (Tm.finite_image (m := 1) (φ := QuotientAddGroup.mk (s := .closure (range b))) hL (full_closure b) fun x ⟨n, hx⟩ y => by simpa using hx).subset
    fun q hq => ⟨q.out, Tm.le_away (h _ hq), q.out_eq⟩

theorem hasSum_coset : HasSum (fun q : V ⧸ AddSubgroup.closure (range b) => φ q.out) (cosetSum (range b) φ) :=
  (summable_of_hasFiniteSupport (finite_out b hφ)).hasSum_iff.2 (tsum_eq_finsum (finite_out b hφ))

theorem cosetSum_of_le (hδ : ∀ d, φ.Periodic (δ d)) (h : ∀ d, b d ∈ AddSubgroup.closure (range δ)) : cosetSum (range b) φ = (|δ.det b| : ℚ) * cosetSum (range δ) φ := by
  have le := (AddSubgroup.closure_le _).2 (range_subset_iff.2 h)
  rw [← AddSubgroup.relIndex_eq_abs_det _ _ le b δ rfl rfl]
  let e := AddSubgroup.quotientEquivProdOfLE le
  have this (q) : φ (Quotient.out q) = φ (e q).1.out := Tm.per_eq (closure_le_per hδ (QuotientAddGroup.eq_iff_sub_mem.1 (by
    rw [QuotientAddGroup.out_eq']; conv_rhs => rw [← q.out_eq]
    rfl)))
  refine ((e.symm.hasSum_iff.2 (hasSum_coset b hφ)).tsum_eq.symm.trans ((e.symm.summable_iff.2 (hasSum_coset b hφ).summable).tsum_prod.trans ?_))
  simp only [Function.comp, this, e.apply_symm_apply, tsum_const, nsmul_eq_mul, tsum_mul_left, (hasSum_coset δ hφ).tsum_eq, Rat.cast_natCast]; rfl

theorem cosetSum_eq (hb : ∀ d, φ.Periodic (b d)) (hδ : ∀ d, φ.Periodic (δ d)) : cosetSum (range b) φ = (|δ.det b| : ℚ) * cosetSum (range δ) φ := by
  obtain ⟨n, n0, h⟩ := (full_closure δ).all b
  obtain ⟨c, hc⟩ : ∃ c : Basis D ℚ V, ∀ d, c d = n • b d := ⟨b.unitsSMul fun _ => .mk0 n (by simpa), by simp [Basis.unitsSMul_apply, Nat.cast_smul_eq_nsmul]⟩
  have := cosetSum_of_le c δ hφ hδ (by simpa only [hc] using h)
  rw [cosetSum_of_le c b hφ hb fun d => hc d ▸ nsmul_mem (AddSubgroup.subset_closure (mem_range_self d)) _, ← δ.det_mul_det b c, abs_mul, Rat.cast_mul] at this
  exact mul_left_cancel₀ (Rat.cast_ne_zero.2 (abs_ne_zero.2 (b.isUnit_det c).ne_zero)) (this.trans (by ring))

end

variable (σ : k →+* ℂ) (q : D ≃ I ⊕ I)

def co (j : I ⊕ I) : (I → k) →ₗ[ℚ] ℝ :=
  (AddMonoidHom.mk' (fun y : I → k => Sum.elim (fun i => (σ (y i)).re) (fun i => (σ (y i)).im) j) (by cases j <;> simp)).toRatLinearMap

def realCoordMatrix (b : D → I → k) : Matrix D D ℝ := of fun j d => co σ (q j) (b d)

variable {σ} (hσ : ¬ ComplexEmbedding.IsReal σ) (b δ : Basis D ℚ (I → k))
include hσ

theorem det_rmat_ne_zero : (realCoordMatrix σ q b).det ≠ 0 := fun h => by
  obtain ⟨v, v0, h⟩ := exists_vecMul_eq_zero_iff.2 h
  have : ∑ j, v (q.symm j) • co σ j = 0 := b.ext fun d => by rw [← q.sum_comp]; simpa [vecMul, dotProduct, realCoordMatrix] using congrFun h d
  have this (i x) : v (q.symm (.inl i)) * (σ x).re + v (q.symm (.inr i)) * (σ x).im = 0 := by
    simpa [co, Pi.single_apply, apply_ite σ, apply_ite Complex.re, apply_ite Complex.im] using LinearMap.congr_fun this (Pi.single i x)
  have l (i) : v (q.symm (.inl i)) = 0 := by simpa using this i 1
  obtain ⟨x, hx⟩ := not_forall.1 fun h : ∀ x, (σ x).im = 0 => hσ (RingHom.ext fun x => Complex.conj_eq_iff_im.2 (h x))
  exact v0 (funext (q.symm.surjective.forall.2 (Sum.rec l fun i => by simpa [l, hx] using this i x)))

theorem HasInt.basis {f : (I → ℂ) → ℂ} {x} (h : HasInt f x) : HasInt (fun τ : D → ℝ => f fun i => ∑ d, τ d * σ (b d i)) (|(realCoordMatrix σ q b).det|⁻¹ • x) := by
  convert ((((h.comp (volume_preserving_arrowCongr' (.refl I) _ Complex.volume_preserving_equiv_real_prod.symm)).comp
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ I).symm).comp (volume_measurePreserving_sumPiEquivProdPi fun _ : I ⊕ I => ℝ)).comp
    (volume_preserving_arrowCongr' q (.refl ℝ) (.id _))).mulVec (det_rmat_ne_zero q hσ b) using 3 with τ
  ext1 i
  change _ = Complex.mk ((realCoordMatrix σ q b *ᵥ τ) (q.symm (.inl i))) ((realCoordMatrix σ q b *ᵥ τ) (q.symm (.inr i)))
  apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, realCoordMatrix, co, mul_comm]

theorem mean {φ : (I → k) → ℂ} (hφ : ∃ L, IsLattice L ∧ ∀ x, φ x ≠ 0 → x ∈ L) (hb : ∀ d, φ.Periodic (b d)) (hδ : ∀ d, φ.Periodic (δ d))
    {f : (I → ℂ) → ℂ} {x} (h : HasInt f x) (hs : Summable fun y => φ y * ∫ τ in Icc (0 : D → ℝ) 1, f fun i => σ (y i) - ∑ d, τ d * σ (b d i)) :
    (∑' y, φ y * ∫ τ in Icc (0 : D → ℝ) 1, f fun i => σ (y i) - ∑ d, τ d * σ (b d i)) = cosetSum (range δ) φ * (x / (|(realCoordMatrix σ q δ).det| : ℝ)) := by
  let e (p : ((I → k) ⧸ AddSubgroup.closure (range b)) × (D → ℤ)) := p.1.out + ∑ d, p.2 d • b d
  have mem (n : D → ℤ) : ∑ d, n d • b d ∈ AddSubgroup.closure (range b) := AddSubgroup.mem_closure_range_iff_of_fintype.2 ⟨n, rfl⟩
  have bij : e.Bijective := by
    refine ⟨fun ⟨y, n⟩ ⟨y', n'⟩ h => ?_, fun y => ?_⟩
    · obtain rfl : y = y' := by simpa only [e, QuotientAddGroup.mk_add_of_mem _ (mem _), QuotientAddGroup.out_eq'] using congrArg (QuotientAddGroup.mk (s := .closure (range b))) h
      exact Prod.ext rfl ((b.linearIndependent.restrict_scalars' ℤ).fintypeLinearCombination_injective (add_left_cancel h))
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_range_iff_of_fintype.1 (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (y : _ ⧸ AddSubgroup.closure (range b))))
      exact ⟨(y, n), by simp only [e, ← hn, add_neg_cancel_left]⟩
  refine ((Equiv.ofBijective e bij).tsum_eq _).symm.trans ((hs.comp_injective bij.1).tsum_prod.trans ((tsum_congr fun y => ?_).trans
    (((hasSum_coset b hφ).mul_right (|(realCoordMatrix σ q b).det|⁻¹ • x)).tsum_eq.trans ?_)))
  · rw [← (h.basis q hσ b).tiles fun d => b.repr y.out d, ← tsum_mul_left]
    refine tsum_congr fun n => congrArg₂ _ (closure_le_per hb (mem n) _) ?_
    congr 1; ext τ; congr 1; ext i
    conv_lhs => simp only [e]; rw [← b.sum_repr y.out]
    simp [-Basis.sum_repr, Rat.smul_def, sub_mul, add_mul, Finset.sum_add_distrib]
  · have : (realCoordMatrix σ q b).det = (realCoordMatrix σ q δ).det * δ.det b := by
      rw [Basis.det_apply, Rat.cast_det, ← det_mul]; congr 1; ext j d
      rw [realCoordMatrix, of_apply, ← δ.sum_repr (b d)]
      simp [-Basis.sum_repr, mul_apply, realCoordMatrix, Basis.toMatrix_apply, Rat.smul_def, mul_comm]
    have n : ((|δ.det b| : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.2 (abs_ne_zero.2 (δ.isUnit_det b).ne_zero)
    rw [cosetSum_eq b δ hφ hb hδ, this, abs_mul, ← Rat.cast_abs, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ratCast]; field_simp

end ArtinAllFields.EF.Op.CurvedCycle.Cv
