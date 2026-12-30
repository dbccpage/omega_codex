import Gln.GaussianModel.ArthurParameters.BaseChange.Unfolding
import Gln.GaussianModel.ArthurParameters.BaseChange.TruncatedTraces
import Gln.GaussianModel.ArthurParameters.BaseChange.ArchimedeanTestFunction

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology Arithmetic
open Matrix (vecCons)
open scoped InnerProductSpace CompactlySupported Pointwise
variable {A A' R H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A]
  [SecondCountableTopology A] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R]
  [SecondCountableTopology R] {m : ℕ} (ρ : Measure R) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant] (ψ : C_c(R, ℝ))

local notation "ρ'" => Measure.pi fun _ => ρ

instance instIsHaarMeasureForallFinPi : (Measure.pi fun _ : Fin m => ρ).IsHaarMeasure := inferInstance
instance instIsMulRightInvariantForallFinPi : (Measure.pi fun _ : Fin m => ρ).IsMulRightInvariant := inferInstance

theorem tensor_steps (z : Fin m → R) (r) : tensor _ ψ (steps z r) = chain ψ 1 z * ψ (vecCons 1 z (.last m) * r) := by
  simp [tensor_apply, Fin.prod_univ_castSucc, steps, chain]

namespace Level
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S : Level A R) (π : A →* H ≃ₗᵢ[ℂ] H) [IsCont π]

theorem proj_smooth : proj π S.K * S.smooth ρ π ψ = S.smooth ρ π ψ := by ext; simp [smooth_eq]
theorem smooth_proj : S.smooth ρ π ψ * proj π S.K = S.smooth ρ π ψ := by ext; simp [smooth]

theorem smooth_convolve (f) : S.smooth ρ π (convolve ρ ψ f) = S.smooth ρ π ψ * S.smooth ρ π f := by
  rw [smooth, smooth, conv_convolve, mul_assoc, mul_assoc, proj_smooth]; rfl

theorem smooth_power (k) : S.smooth ρ π (power ρ ψ k) = S.smooth ρ π ψ ^ (k + 1) := by induction k <;> simp [power, smooth_convolve, pow_succ, *]

variable {ρ ψ}

theorem isPositive_smooth (d : Damps ρ ψ) : (S.smooth ρ π ψ).IsPositive := by
  obtain ⟨f, rfl⟩ := d.square
  rw [smooth_convolve, S.smooth_eq ρ π (reflect f), ← star_conv, ← show star (proj π S.K) = proj π S.K from isSelfAdjoint_starProjection _, ← star_mul]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint _

theorem norm_smooth (d : Damps ρ ψ) : ‖S.smooth ρ π ψ‖ ≤ 1 := (norm_mul_le_of_le (d.norm _ _) (Submodule.starProjection_norm_le _)).trans (one_mul _).le

end Level

section
variable {Λ : Subgroup A} [DiscreteTopology Λ] [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)]

theorem Level.kernel_test (S : Level A R) (μ : Measure (A ⧸ Λ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure A _ μ] [(lift μ).IsMulRightInvariant] (d : Damps ρ ψ)
    {a} (e : S.real a = 1) (k x y) : (kernel (S.test (lift μ) ρ a (power ρ ψ (k + 1))) x y : ℝ) =
      S.index a * ⟪S.probe ρ μ ψ x, regular A μ a ((S.smooth ρ (regular A μ) ψ ^ k) (S.probe ρ μ ψ y))⟫_ℂ := by
  refine (kernel_eq (B := (S.index a : ℂ) • (op (regular A μ) a * S.smooth ρ (regular A μ) ψ ^ k)) ?_ x y).trans (inner_smul_right ..)
  rw [S.conv_test_one, S.conv_test _ _ _ _ e, smooth_power, (S.isPositive_smooth _ d).isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, pow_succ' _ (k + 1)]
  simp only [mul_assoc, ← pow_succ]
  rw [pow_succ' _ k]
  nth_rw 1 [Level.smooth]
  rw [mul_assoc, (S.commute_op ρ (regular A μ) ψ e).left_comm, ← mul_assoc (proj _ _) (S.smooth ..), proj_smooth, ← mul_assoc, ← smooth_eq]

omit [IsTopologicalGroup R] in
theorem integral_kernel_parts {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f : C_c(A, ℝ)) {w : Ω → ℝ} {x y : Ω → A ⧸ Λ} (mw : Measurable w) (mx : Measurable x)
    (my : Measurable y) (fin : ∀ s : ℝ, ∫⁻ p, kernel (fun b => ENNReal.ofReal (s * w p * f b)) (x p) (y p) ∂μ ≠ ⊤) :
    ∫ p, w p * kernel f (x p) (y p) ∂μ = (∫⁻ p, kernel (fun b => ENNReal.ofReal (1 * w p * f b)) (x p) (y p) ∂μ).toReal -
      (∫⁻ p, kernel (fun b => ENNReal.ofReal (-1 * w p * f b)) (x p) (y p) ∂μ).toReal := by
  have : Measurable f := f.continuous.measurable
  refine integral_of_parts (fun p => ?_) (measurable_kernel (by fun_prop) mx my) (measurable_kernel (by fun_prop) mx my) (fin _) (fin _)
  simp only [kernel, ← tsum_mul_left, neg_mul, one_mul]
  exact tsum_eq_sub ((finite_kernel f.2 _ _).subset fun _ ne => subset_closure (right_ne_zero_of_mul ne))

end

variable [Group A'] [TopologicalSpace A'] [IsTopologicalGroup A'] [T2Space A'] [MeasurableSpace A'] [BorelSpace A'] [LocallyCompactSpace A'] [SecondCountableTopology A']
  (U : Ascent A A' R m) {Λ' : Subgroup A'} [DiscreteTopology Λ'] [MeasurableSpace (A' ⧸ Λ')] [BorelSpace (A' ⧸ Λ')] (μ : Measure (A' ⧸ Λ')) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure A' _ μ] [(lift μ).IsMulRightInvariant] {J : Type} [Fintype J] (O : J → Orbit U.j Λ') [∀ i, (lift (O i).μ).IsMulRightInvariant]
  {τ : A' ⧸ Λ' → A' ⧸ Λ'} {a : A} {a' : A'}

set_option maxHeartbeats 800000 in
open Classical in
theorem Ascent.trace_eq (M : Matching U.j U.θ τ U.S'.L (U.S.cell a) (U.S'.cell a')) (cont : Continuous τ) (spin : ∀ g x, τ (g • x) = U.θ g • τ x)
    (orbits : Set.BijOn (fun p : Σ i, A ⧸ (O i).Λ => (O p.1).emb p.2) .univ {x | τ x = x}) (root : ∀ c, U.S'.real (M.δ c) = Pi.mulSingle (Fin.last m) (U.S.real (M.h c)))
    (index : U.S.index a = U.S'.index a') (e : U.S.real a = 1) (e' : U.S'.real a' = 1) (d : Damps ρ ψ) (k : ℕ) {w' : A' ⧸ Λ' → ℝ} {w : (Fin m → R) → A' ⧸ Λ' → ℝ}
    (mw' : Measurable w') (mw : Measurable ↿w) (int : Integrable w' μ) (compact : HasCompactSupport w') (inv : ∀ k ∈ U.S'.K, ∀ x, w' (k • x) = w' x)
    (same : ∀ c g z, g * M.h c * g⁻¹ ∈ U.S.cell a → tensor _ (power ρ ψ (k + 1)) (steps z (U.S.real (g * M.h c * g⁻¹))) ≠ 0 →
      w' (U.up z • U.j g • M.ω' c) = w z (U.j g • M.ω c)) :
    ∫ x, w' x * ⟪U.S'.probe ρ' μ (tensor _ ψ) x, regular A' μ a' ((U.S'.smooth ρ' (regular A' μ) (tensor _ ψ) ^ k) (U.S'.probe ρ' μ (tensor _ ψ) (τ x)))⟫_ℂ ∂μ =
      ∑ i, ∫ p : (Fin m → R) × _, (w p.1 ((O i).emb p.2) * chain (power ρ ψ (k + 1)) 1 p.1 : ℝ) * ⟪U.S.probe ρ (O i).μ ψ (U.S.inc (vecCons 1 p.1 (.last m)) • p.2),
        regular A (O i).μ a ((U.S.smooth ρ (regular A (O i).μ) ψ ^ k) (U.S.probe ρ (O i).μ ψ p.2))⟫_ℂ ∂(ρ').prod (O i).μ := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (U.S.index_ne_zero a)) ?_
  nth_rw 1 [index]
  simp only [Finset.mul_sum, ← integral_const_mul, mul_left_comm ((_ : ℕ) : ℂ), ← U.S.kernel_test ρ ψ _ d e, ← U.S'.kernel_test ρ' _ _ (d.tensor _) e', ← Complex.ofReal_mul,
    integral_complex_ofReal, ← Complex.ofReal_sum, ← tensor_power, Complex.ofReal_inj]
  generalize power ρ ψ (k + 1) = Ψ at same
  have mΨ : Measurable (tensor (m + 1) Ψ) := (tensor _ Ψ).continuous.measurable
  have mW (i) : Measurable fun p : (Fin m → R) × _ => w p.1 ((O i).emb p.2) * chain Ψ 1 p.1 :=
    (mw.comp (measurable_id.prodMap ((O i).continuous_emb U.continuous_j).measurable)).mul ((continuous_chain Ψ 1).measurable.comp measurable_fst)
  have mx (i) : Measurable fun p : (Fin m → R) × A ⧸ (O i).Λ => U.S.inc (vecCons 1 p.1 (.last m)) • p.2 := Continuous.measurable (by fun_prop)
  have key (s : ℝ) : ∫⁻ x, kernel (fun b => ENNReal.ofReal (s * w' x * U.S'.test (lift μ) ρ' a' (tensor _ Ψ) b)) x (τ x) ∂μ =
      ∑ i, ∫⁻ p : (Fin m → R) × _, kernel (fun b => ENNReal.ofReal (s * (w p.1 ((O i).emb p.2) * chain Ψ 1 p.1) * U.S.test (lift (O i).μ) ρ a Ψ b))
        (U.S.inc (vecCons 1 p.1 (.last m)) • p.2) p.2 ∂(ρ').prod (O i).μ := by
    refine .trans ?_ ((U.lintegral_loops ρ μ O M spin orbits root (F' := fun x y => .ofReal (s * w' x * tensor _ Ψ y))
      (F := fun z x r => .ofReal (s * w z x * tensor _ Ψ (steps z r))) (((mw'.comp measurable_fst).const_mul s).mul (mΨ.comp measurable_snd)).ennreal_ofReal
      (((mw.comp (measurable_id.prodMap measurable_fst)).const_mul s).mul (mΨ.comp (continuous_steps.measurable.comp (measurable_id.prodMap measurable_snd)))).ennreal_ofReal
      (by simp +contextual [inv]) fun c g z m => congrArg _ (mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun ne => congrArg _ (same c g z m ne)))).trans
      (Finset.sum_congr rfl fun i _ => ?_))
    · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_congr fun x => (tsum_congr fun b => ?_).trans ENNReal.tsum_mul_left
      by_cases m : b.1 ∈ U.S'.cell a' <;> simp [Level.test_apply, m, mul_left_comm (s * _), ENNReal.ofReal_mul]
    rw [lintegral_prod _ (measurable_kernel (by exact ((((mW i).comp measurable_fst).const_mul s).mul
      ((U.S.test _ ρ a Ψ).continuous.measurable.comp measurable_snd)).ennreal_ofReal) (mx i) measurable_snd).aemeasurable]
    simp only [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, kernel_smul]
    refine lintegral_congr fun z => lintegral_congr fun x => ENNReal.tsum_mul_left.symm.trans (tsum_congr fun b => ?_)
    by_cases m : b.1 ∈ U.S.cell a <;> simp [Level.test_apply, m, U.S.mul_mem_cell (U.S.inc_mem _), tensor_steps]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    ring_nf
  have fin (f : C_c(A', ℝ)) (s : ℝ) : ∫⁻ x, kernel (fun b => ENNReal.ofReal (s * w' x * f b)) x (τ x) ∂μ ≠ ⊤ := by
    let g : C_c(A', ℝ) := ⟨⟨fun b => ‖s * f b‖, by fun_prop⟩, f.2.mul_left.norm⟩
    refine ne_top_of_le_ne_top (integrable_mul (f := fun x => (kernel g x (τ x) : ℝ)) int compact (by fun_prop)).2.ne (lintegral_mono fun x => ?_)
    have pos (b : A') : 0 ≤ g b := norm_nonneg (s * f b)
    rw [← ofReal_norm, norm_mul, Complex.norm_real, kernel, kernel, Complex.norm_of_nonneg (tsum_nonneg fun _ => pos _), ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (pos _))]
    swap; exact summable_of_hasFiniteSupport ((finite_kernel g.2 _ _).subset fun _ ne => subset_closure (right_ne_zero_of_mul ne))
    exact ENNReal.tsum_le_tsum fun b => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans_eq (by simp [g]; ring))
  have fins (s i) := ENNReal.sum_ne_top.1 (key s ▸ fin _ s) i (Finset.mem_univ i)
  rw [integral_kernel_parts (x := fun x => x) _ mw' measurable_id cont.measurable (fin _), key, key, ENNReal.toReal_sum fun i _ => fins _ i,
    ENNReal.toReal_sum fun i _ => fins _ i, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (integral_kernel_parts _ (mW i) (mx i) measurable_snd (fins · i)).symm

end ArthurParameters.Change
