import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Main
import Gln.Functoriality.Statements.AutomorphicForms.Growth.OneParameterSubgroups
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasimirEstimates
section alg
variable {V H : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Skw (S : V →ₗ[ℂ] H) (T : Module.End ℂ V) : Prop := ∀ u v, ⟪S (T v), S u⟫_ℂ = -⟪S v, S (T u)⟫_ℂ
theorem skew_S (S : V →ₗ[ℂ] H) (T : Module.End ℂ V) (h : Skw S T) {N C : ℝ} (hN : 0 < N) {w}
    (hw : ∀ m, ‖S ((T ^ m) w)‖ ≤ C * N ^ m) : ‖S (T w)‖ ≤ N * ‖S w‖ := by
  by_contra! c
  have w0 : 0 < ‖S w‖ := norm_pos_iff.2 fun z => by
    have := h (T w) w
    rw [z, inner_zero_left, neg_zero, inner_self_eq_zero] at this
    rw [this, z] at c; simp at c
  set r := ‖S (T w)‖ / ‖S w‖
  have r1 : N < r := (lt_div_iff₀ w0).2 c
  have r0 := hN.trans r1
  have k : ∀ m, 0 < ‖S ((T ^ m) w)‖ ∧ r * ‖S ((T ^ m) w)‖ ≤ ‖S ((T ^ (m + 1)) w)‖ := fun m => by
    induction m with
    | zero => exact ⟨w0, by simp [r, w0.ne']⟩
    | succ m ih =>
      have p := (mul_pos r0 ih.1).trans_le ih.2
      refine ⟨p, le_of_mul_le_mul_left ?_ ih.1⟩
      have : ‖S ((T ^ (m + 1)) w)‖ ^ 2 ≤ ‖S ((T ^ m) w)‖ * ‖S ((T ^ (m + 1 + 1)) w)‖ := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        refine (RCLike.re_le_norm _).trans ?_
        rw [pow_succ' T (m + 1), pow_succ' T m, Module.End.mul_apply, h, norm_neg]
        exact norm_inner_le_norm _ _
      nlinarith [ih.2]
  have k2 : ∀ m, r ^ m * ‖S w‖ ≤ ‖S ((T ^ m) w)‖ := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact le_trans (by rw [pow_succ', mul_assoc]; gcongr) (k m).2
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖S w‖) ((one_lt_div hN).2 r1)
  rw [div_pow, div_lt_div_iff₀ w0 (by positivity)] at hm
  linarith [k2 m, hw m]
def IsLocallyFiniteVector (T : Module.End ℂ V) (w : V) : Prop := ∃ N : Submodule ℂ V, FiniteDimensional ℂ N ∧ w ∈ N ∧ ∀ x ∈ N, T x ∈ N
theorem IsLocallyFiniteVector.smul {T : Module.End ℂ V} {w : V} (h : IsLocallyFiniteVector T w) (c : ℂ) : IsLocallyFiniteVector (c • T) w :=
  let ⟨N, a, b, d⟩ := h; ⟨N, a, b, fun x hx => N.smul_mem c (d x hx)⟩
theorem fd_skew {T : Module.End ℂ V} {w : V} (h : IsLocallyFiniteVector T w) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : V →ₗ[ℂ] H, Skw S T → ‖S (T w)‖ ≤ c * ‖S w‖ := by
  obtain ⟨N, fd, hw, st⟩ := h
  let e := (Module.finBasis ℂ N).equivFun
  let T' := LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ T.restrict st ∘ₗ e.symm.toLinearMap)
  refine ⟨‖T'‖ + 1, by positivity, fun S hS => ?_⟩
  let S' := LinearMap.toContinuousLinearMap (S ∘ₗ N.subtype ∘ₗ e.symm.toLinearMap)
  have k : ∀ m : ℕ, ∃ x, (e.symm x).1 = (T ^ m) w ∧ ‖x‖ ≤ ‖e ⟨w, hw⟩‖ * (‖T'‖ + 1) ^ m := fun m => by
    induction m with
    | zero => exact ⟨e ⟨w, hw⟩, by simp only [LinearEquiv.symm_apply_apply]; rfl, by simp⟩
    | succ m ih =>
      obtain ⟨x, a, b⟩ := ih
      refine ⟨T' x, ?_, (T'.le_opNorm x).trans ?_⟩
      · rw [pow_succ', Module.End.mul_apply, ← a]
        exact congrArg Subtype.val (e.symm_apply_apply (T.restrict st (e.symm x)))
      · calc _ ≤ (‖T'‖ + 1) * (‖e ⟨w, hw⟩‖ * (‖T'‖ + 1) ^ m) := by gcongr; linarith
          _ = _ := by ring
  refine skew_S S T hS (C := ‖S'‖ * ‖e ⟨w, hw⟩‖) (by positivity) fun m => ?_
  obtain ⟨x, a, b⟩ := k m
  rw [← a, mul_assoc]
  exact (S'.le_opNorm x).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
variable {ι : Type} [Fintype ι]
def Omg (A : ι → ι → Module.End ℂ V) : Module.End ℂ V := ∑ a, ∑ b, A a b * A b a
theorem Omg_sym {S : V →ₗ[ℂ] H} {A : ι → ι → Module.End ℂ V} (h : ∀ a b, Skw S (A a b)) (u v) :
    ⟪S (Omg A v), S u⟫_ℂ = ⟪S v, S (Omg A u)⟫_ℂ := by
  simp only [Omg, LinearMap.sum_apply, map_sum, sum_inner, inner_sum, Module.End.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h, h, neg_neg]
theorem Omg_re {S : V →ₗ[ℂ] H} {A : ι → ι → Module.End ℂ V} (h : ∀ a b, Skw S (A a b)) (u) :
    RCLike.re ⟪S (Omg A u), S u⟫_ℂ = -∑ a, ∑ b, RCLike.re ⟪S (A a b u), S (A b a u)⟫_ℂ := by
  simp only [Omg, LinearMap.sum_apply, map_sum, sum_inner, Module.End.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h, map_neg, inner_re_symm]
theorem energy (A B : ι → ι → Module.End ℂ V) {w : V} (h1 : ∀ a b, IsLocallyFiniteVector (A a b - A b a) w)
    (h2 : ∀ a b, IsLocallyFiniteVector (B a b + B b a) w) (h3 : IsLocallyFiniteVector (Omg A - Omg B) w) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : V →ₗ[ℂ] H, (∀ a b, Skw S (A a b)) → (∀ a b, Skw S (B a b)) →
      ∀ a b, ‖S (A a b w)‖ ≤ c * ‖S w‖ ∧ ‖S (B a b w)‖ ≤ c * ‖S w‖ := by
  choose c1 p1 q1 using fun a b => fd_skew (H := H) (h1 a b)
  choose c2 p2 q2 using fun a b => fd_skew (H := H) (h2 a b)
  obtain ⟨c3, p3, q3⟩ := fd_skew (H := H) (h3.smul Complex.I)
  set M : ℝ := ∑ a, ∑ b, c1 a b ^ 2 + ∑ a, ∑ b, c2 a b ^ 2 + 2 * c3 with hM
  have M0 : 0 ≤ M := by positivity
  refine ⟨M + 1, by positivity, fun S hA hB => ?_⟩
  have s3 := q3 S fun u v => by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, Omg_sym hA, Omg_sym hB, Complex.conj_I, smul_sub]
    ring
  rw [LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_I, one_mul] at s3
  have r3 : -(c3 * ‖S w‖ ^ 2) ≤ RCLike.re ⟪S ((Omg A - Omg B) w), S w⟫_ℂ := by
    have := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (S ((Omg A - Omg B) w)) (S w)))
    nlinarith [norm_nonneg (S w)]
  rw [LinearMap.sub_apply, map_sub, inner_sub_left, map_sub, Omg_re hA, Omg_re hB] at r3
  have eA : ∑ a, ∑ b, ‖S (A a b w) - S (A b a w)‖ ^ 2 = 2 * ∑ a, ∑ b, ‖S (A a b w)‖ ^ 2 -
      2 * ∑ a, ∑ b, RCLike.re ⟪S (A a b w), S (A b a w)⟫_ℂ := by
    simp only [norm_sub_sq (𝕜 := ℂ), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a b => ‖S (A b a w)‖ ^ 2)]; ring
  have eB : ∑ a, ∑ b, ‖S (B a b w) + S (B b a w)‖ ^ 2 = 2 * ∑ a, ∑ b, ‖S (B a b w)‖ ^ 2 +
      2 * ∑ a, ∑ b, RCLike.re ⟪S (B a b w), S (B b a w)⟫_ℂ := by
    simp only [norm_add_sq (𝕜 := ℂ), Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a b => ‖S (B b a w)‖ ^ 2)]; ring
  have lA : ∑ a, ∑ b, ‖S (A a b w) - S (A b a w)‖ ^ 2 ≤ (∑ a, ∑ b, c1 a b ^ 2) * ‖S w‖ ^ 2 := by
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [← mul_pow, ← map_sub]
    refine pow_le_pow_left₀ (norm_nonneg _) (q1 a b S fun u v => ?_) 2
    simp only [LinearMap.sub_apply, map_sub, inner_sub_left, inner_sub_right, hA a b u v, hA b a u v]; ring
  have lB : ∑ a, ∑ b, ‖S (B a b w) + S (B b a w)‖ ^ 2 ≤ (∑ a, ∑ b, c2 a b ^ 2) * ‖S w‖ ^ 2 := by
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [← mul_pow, ← map_add]
    refine pow_le_pow_left₀ (norm_nonneg _) (q2 a b S fun u v => ?_) 2
    simp only [LinearMap.add_apply, map_add, inner_add_left, inner_add_right, hB a b u v, hB b a u v]; ring
  have one : ∀ (C : ι → ι → Module.End ℂ V) a b, ‖S (C a b w)‖ ^ 2 ≤ ∑ a, ∑ b, ‖S (C a b w)‖ ^ 2 := fun C a b =>
    (Finset.single_le_sum (f := fun b => ‖S (C a b w)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖S (C a b w)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))
  have tot : 2 * ∑ a, ∑ b, ‖S (A a b w)‖ ^ 2 + 2 * ∑ a, ∑ b, ‖S (B a b w)‖ ^ 2 ≤ M * ‖S w‖ ^ 2 := by
    rw [hM]; linarith
  have pA : 0 ≤ ∑ a, ∑ b, ‖S (A a b w)‖ ^ 2 := by positivity
  have pB : 0 ≤ ∑ a, ∑ b, ‖S (B a b w)‖ ^ 2 := by positivity
  have fi : M * ‖S w‖ ^ 2 ≤ ((M + 1) * ‖S w‖) ^ 2 := by
    rw [mul_pow]; gcongr; nlinarith
  intro a b
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  · linarith [one A a b]
  · linarith [one B a b]
end alg
open LocalHarmonicAnalysis in
theorem orth_fin {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] (π : UnitaryContinuousRep G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (h : CompactApproximateIdentity π μ) {I : Type} (v : I → π.E)
    (v0 : ∀ i, v i ≠ 0) (o : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (nb : ∀ᶠ g in 𝓝 (1 : G), ∀ i, ‖π.ρ g (v i) - v i‖ ≤ 1 / 4 * ‖v i‖) : Finite I := by
  obtain ⟨α, ac, as, aU, a0, a1, C, hC, hn⟩ := h _ nb
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hn
  have ai : Integrable α μ := ac.integrable_of_hasCompactSupport as
  let u : I → π.E := fun i => ((r / 2 / ‖v i‖ : ℝ) : ℂ) • v i
  have un : ∀ i, ‖u i‖ = r / 2 := fun i => by
    have := norm_pos_iff.2 (v0 i)
    simp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ this.ne']
  let A : I → π.E := fun i => ∫ x, (α x : ℂ) • π.ρ x (u i) ∂μ
  have AC : ∀ i, A i ∈ C := fun i => hr (a := u i) (by rw [mem_ball_zero_iff, un]; linarith)
  have An : ∀ i, ‖A i - u i‖ ≤ r / 8 := fun i => near ai a0 a1 (π.op_int ai.ofReal _) fun x hx => by
    have := aU hx i
    have e := un i
    simp only [u] at e ⊢
    rw [map_smul, ← smul_sub]
    rw [norm_smul] at e ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg ((r / 2 / ‖v i‖ : ℝ) : ℂ))]
  obtain ⟨t, tf, ht⟩ := Metric.totallyBounded_iff.1 hC.totallyBounded (r / 16) (by positivity)
  have : Finite t := tf
  choose y hy hy' using fun i => mem_iUnion₂.1 (ht (AC i))
  refine Finite.of_injective (fun i => (⟨y i, hy i⟩ : t)) fun i j e => by_contra fun ne => ?_
  have e' : y i = y j := congrArg Subtype.val e
  have a := hy' i
  have b := hy' j
  rw [Metric.mem_ball, dist_eq_norm] at a b
  rw [← e'] at b
  have d : ‖u i - u j‖ ≤ ‖A i - u i‖ + ‖A i - y i‖ + ‖A j - y i‖ + ‖A j - u j‖ := by
    rw [show u i - u j = -(A i - u i) + (A i - y i) - (A j - y i) + (A j - u j) by abel]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans_eq (by rw [norm_neg])) _)) _)
  have q : ‖u i - u j‖ ^ 2 = (r / 2) ^ 2 + (r / 2) ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), un, un]
    simp only [u, inner_smul_left, inner_smul_right, o i j ne]; simp
  have := An i
  have := An j
  have : ‖u i - u j‖ ≤ 3 * r / 8 := by linarith
  nlinarith [norm_nonneg (u i - u j)]
end AutomorphicRepComparison.CasimirEstimates
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical InnerProductSpace
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.CasimirEstimates
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_val mem_unitaryMaximalCompact lD)
open RamanujanSelberg (GK GLFin SquareMatrix₇ SmoothAt elementaryLieDerivative cj)
open RamanujanSelberg.CapelliOperatorCalculus (RightLieDerivative rightLieDerivative_add Rt_real_smul)
open SymplecticTransfer (rt)
open AutomorphicRepComparison.Cen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {V : Submodule ℂ (Fa K n)}
section place
variable {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
theorem lie_addX {φ : Fa K n} (s : SmoothAt j φ) (X Y) : lieDerivativeAlong j (X + Y) φ = lieDerivativeAlong j X φ + lieDerivativeAlong j Y φ := funext fun g => by
  have := congrArg (fun P => (P ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt s g⟩).1 1) (rightLieDerivative_add X Y)
  simp only [Pi.add_apply, ← lD_at_one_eq_lieD]
  exact this
theorem lieDeriv_smul_direction₂ {φ : Fa K n} (s : SmoothAt j φ) (c : ℝ) (X) : lieDerivativeAlong j (c • X) φ = (c : ℂ) • lieDerivativeAlong j X φ := funext fun g => by
  have := congrArg (fun P => (P ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt s g⟩).1 1) (Rt_real_smul c X)
  simp only [Pi.smul_apply, ← lD_at_one_eq_lieD]
  exact this
variable (V j) in
structure IsSmoothStableAtPlace : Prop where
  sm : ∀ φ ∈ V, SmoothAt j φ
  st : ∀ φ ∈ V, ∀ X, lieDerivativeAlong j X φ ∈ V
def IsSmoothStableAtPlace.lv (h : IsSmoothStableAtPlace V j) (X : SquareMatrix₇ n 𝕜) : Module.End ℂ V where
  toFun ψ := ⟨lieDerivativeAlong j X ψ.1, h.st _ ψ.2 _⟩
  map_add' a b := Subtype.ext (lie_add (h.sm _ a.2) (h.sm _ b.2) _)
  map_smul' a b := Subtype.ext (lie_smul _ _ _ _)
theorem IsSmoothStableAtPlace.restrictedLieDeriv_val₂ (h : IsSmoothStableAtPlace V j) (X) (ψ : V) : (h.lv X ψ).1 = lieDerivativeAlong j X ψ.1 := rfl
theorem IsSmoothStableAtPlace.add (h : IsSmoothStableAtPlace V j) (X Y) : h.lv (X + Y) = h.lv X + h.lv Y :=
  LinearMap.ext fun ψ => Subtype.ext (lie_addX (h.sm _ ψ.2) X Y)
theorem IsSmoothStableAtPlace.smul (h : IsSmoothStableAtPlace V j) (c : ℝ) (X) : h.lv (c • X) = (c : ℂ) • h.lv X :=
  LinearMap.ext fun ψ => Subtype.ext (lieDeriv_smul_direction₂ (h.sm _ ψ.2) c X)
def IsSmoothStableAtPlace.lA (h : IsSmoothStableAtPlace V j) : SquareMatrix₇ n 𝕜 →+ Module.End ℂ V := AddMonoidHom.mk' h.lv h.add
theorem IsSmoothStableAtPlace.neg (h : IsSmoothStableAtPlace V j) (X) : h.lv (-X) = -h.lv X := by
  rw [← neg_one_smul ℝ X, h.smul]
  exact LinearMap.ext fun ψ => Subtype.ext (by show ((-1 : ℝ) : ℂ) • lieDerivativeAlong j X ψ.1 = -lieDerivativeAlong j X ψ.1; simp)
theorem IsSmoothStableAtPlace.sub (h : IsSmoothStableAtPlace V j) (X Y) : h.lv (X - Y) = h.lv X - h.lv Y := by
  rw [sub_eq_add_neg, h.add, h.neg]
  exact LinearMap.ext fun ψ => Subtype.ext (sub_eq_add_neg (lieDerivativeAlong j X ψ.1) (lieDerivativeAlong j Y ψ.1)).symm
theorem IsSmoothStableAtPlace.zero (h : IsSmoothStableAtPlace V j) : h.lv 0 = 0 := h.lA.map_zero
theorem skew_K {Y : SquareMatrix₇ n 𝕜} (hY : Yᴴ = -Y) (t : ℝ) : matrixExpGL Y t ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
  have : ((t : 𝕜) • Y)ᴴ = ((-t : ℝ) : 𝕜) • Y := by simp [hY]
  rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
  simp [expG_zero])
theorem fd_comap (N : Submodule ℂ (Fa K n)) [FiniteDimensional ℂ N] : FiniteDimensional ℂ (N.comap V.subtype) :=
  FiniteDimensional.of_injective (V.subtype.restrict (p := N.comap V.subtype) (q := N) fun _ h => h)
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : N => z.1) e))
theorem der_mem {Z : Type} (N : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ N] {f : ℝ → Z → ℂ} {f' : Z → ℂ}
    (m : ∀ t, f t ∈ N) (d : ∀ z, HasDerivAt (fun t => f t z) (f' z) 0) : f' ∈ N := by
  have hc : IsClosed (N : Set (Z → ℂ)) := Submodule.closed_of_finiteDimensional N
  have T : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (f (0 + t) - f 0)) (𝓝[≠] (0 : ℝ)) (𝓝 f') := by
    refine tendsto_pi_nhds.2 fun g => ?_
    simpa only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 (d g)
  exact hc.mem_of_tendsto T (.of_forall fun t => N.smul_mem _ (N.sub_mem (m _) (m _)))
theorem IsSmoothStableAtPlace.locallyFinite_of_skewHermitian (h : IsSmoothStableAtPlace V j) {φ : V} {N : Submodule ℂ (Fa K n)} [FiniteDimensional ℂ N] (hφ : φ.1 ∈ N)
    (hN : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ ψ ∈ N, rt (j k) ψ ∈ N) {Y : SquareMatrix₇ n 𝕜} (hY : Yᴴ = -Y) : IsLocallyFiniteVector (h.lv Y) φ := by
  refine ⟨N.comap V.subtype, fd_comap N, hφ, fun ψ hψ => ?_⟩
  show lieDerivativeAlong j Y ψ.1 ∈ N
  exact der_mem N (f := fun t => rt (j (matrixExpGL Y t)) ψ.1) (fun t => hN _ (skew_K hY t) _ hψ) (hasDerivAt_lieD_zero (h.sm _ ψ.2) Y)
def nrm (X : SquareMatrix₇ n 𝕜) : ℝ := ∑ a, ∑ b, ‖X a b‖
theorem IsSmoothStableAtPlace.bound (h : IsSmoothStableAtPlace V j) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : V}
    {N : Submodule ℂ (Fa K n)} [FiniteDimensional ℂ N] (hφ : φ.1 ∈ N) (hN : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ ψ ∈ N, rt (j k) ψ ∈ N)
    (hc : IsLocallyFiniteVector (Omg (fun a b => h.lv (single a b 1)) - Omg fun a b => h.lv (single a b RCLike.I)) φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : V →ₗ[ℂ] H, (∀ X, Skw S (h.lv X)) → ∀ X, ‖S (h.lv X φ)‖ ≤ c * nrm X * ‖S φ‖ := by
  obtain ⟨c, c0, b⟩ := energy (H := H) _ _ (fun a b => by
      rw [← h.sub]; exact h.locallyFinite_of_skewHermitian hφ hN (by simp [conjTranspose_single]))
    (fun a b => by
      rw [← h.add]
      refine h.locallyFinite_of_skewHermitian hφ hN ?_
      simp only [conjTranspose_add, conjTranspose_single, RCLike.star_def, RCLike.conj_I, neg_add]
      rw [add_comm, ← single_neg, ← single_neg]) hc
  refine ⟨2 * c, by positivity, fun S hS X => ?_⟩
  have e : X = ∑ a, ∑ b, (RCLike.re (X a b) • single a b (1 : 𝕜) + RCLike.im (X a b) • single a b RCLike.I) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_single, smul_single, ← single_add]
    congr 1
    rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
  have e2 : h.lv X = ∑ a, ∑ b, (((RCLike.re (X a b) : ℝ) : ℂ) • h.lv (single a b (1 : 𝕜)) +
      ((RCLike.im (X a b) : ℝ) : ℂ) • h.lv (single a b RCLike.I)) := by
    conv_lhs => rw [e]
    refine (map_sum h.lA _ _).trans (Finset.sum_congr rfl fun a _ => (map_sum h.lA _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_))
    rw [← h.smul, ← h.smul, ← h.add]; rfl
  rw [e2, nrm]
  simp only [LinearMap.sum_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun d _ => ?_
  obtain ⟨p, q⟩ := b S (fun _ _ => hS _) (fun _ _ => hS _) a d
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real]
  have r1 := mul_le_mul (RCLike.norm_re_le_norm (X a d)) p (norm_nonneg _) (norm_nonneg _)
  have r2 := mul_le_mul (RCLike.norm_im_le_norm (X a d)) q (norm_nonneg _) (norm_nonneg _)
  linarith
theorem IsSmoothStableAtPlace.elementaryDeriv_eq_restrictedLieDeriv (h : IsSmoothStableAtPlace V j) (a b) (ψ : V) : elementaryLieDerivative j a b ψ.1 =
    (((Module.finrank ℝ 𝕜 : ℂ)⁻¹ • (h.lv (single a b 1) - Complex.I • h.lv (single a b RCLike.I))) ψ).1 :=
  funext fun g => by
    show (_ : ℂ) / _ = (_ : ℂ) * (_ - _ * _)
    rw [div_eq_inv_mul]; rfl
theorem sum_elementaryDeriv_eq_casimir_val (P : Fin n → Fin n → Module.End ℂ V) (h : ∀ a b (ψ : V), elementaryLieDerivative j a b ψ.1 = (P a b ψ).1) (ψ : V) :
    ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ.1) = (Omg P ψ).1 := by
  simp only [Omg, LinearMap.sum_apply, Submodule.coe_sum, Module.End.mul_apply, h]
open scoped Matrix.Norms.Operator in
theorem exp_nhds {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ g in 𝓝 (1 : GLFin n 𝕜), ∃ X, nrm X < δ ∧ matrixExpGL X 1 = g := by
  have a : HasStrictFDerivAt (NormedSpace.exp : SquareMatrix₇ n 𝕜 → SquareMatrix₇ n 𝕜)
      (ContinuousLinearEquiv.refl 𝕜 (SquareMatrix₇ n 𝕜) : SquareMatrix₇ n 𝕜 →L[𝕜] SquareMatrix₇ n 𝕜) 0 := hasStrictFDerivAt_exp_zero (𝕂 := 𝕜)
  have b := a.map_nhds_eq_of_equiv
  rw [NormedSpace.exp_zero] at b
  have c : Continuous (nrm : SquareMatrix₇ n 𝕜 → ℝ) := by
    unfold nrm
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (continuous_id.matrix_elem a b).norm
  have d : {X : SquareMatrix₇ n 𝕜 | nrm X < δ} ∈ 𝓝 0 := (isOpen_lt c continuous_const).mem_nhds (by simpa [nrm] using hδ)
  have e := Filter.image_mem_map (m := NormedSpace.exp) d
  rw [b] at e
  filter_upwards [(Units.continuous_val.tendsto (1 : GLFin n 𝕜)) e] with g ⟨X, p, q⟩
  exact ⟨X, p, Units.ext (by rw [expG_val, RCLike.ofReal_one, one_smul, q])⟩
end place
theorem isLocallyFiniteVector_casimir_real {j : GLFin n ℝ →* GK K n} (h : IsSmoothStableAtPlace V j) {φ : V} {U : Submodule ℂ (Fa K n)} [FiniteDimensional ℂ U] (hφ : φ.1 ∈ U)
    (hU : ∀ ψ ∈ U, (∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ)) ∈ U) :
    IsLocallyFiniteVector (Omg (fun a b => h.lv (single a b 1)) - Omg fun a b => h.lv (single a b RCLike.I)) φ := by
  refine ⟨U.comap V.subtype, fd_comap U, hφ, fun ψ hψ => ?_⟩
  have := hU _ hψ
  rw [Submodule.subtype_apply, sum_elementaryDeriv_eq_casimir_val (fun a b => h.lv (single a b 1)) (fun a b ψ => by
    rw [h.elementaryDeriv_eq_restrictedLieDeriv]; simp [h.zero])] at this
  simpa [Omg, h.zero] using this
theorem lieDeriv_comp_conj (j : GLFin n ℂ →* GK K n) (X : SquareMatrix₇ n ℂ) (φ : Fa K n) : lieDerivativeAlong (j.comp (cj n)) X φ = lieDerivativeAlong j (X.map (starRingEnd ℂ)) φ := by
  have : ∀ t, cj n (matrixExpGL X t) = matrixExpGL (X.map (starRingEnd ℂ)) t := AutomorphicRepComparison.DeterminantTwist₂.conj_expG X
  funext g
  simp only [lieDerivativeAlong, MonoidHom.comp_apply, this]
theorem casimir_holomorphic_add_antiholomorphic {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι] (A B : ι → ι → Module.End ℂ M) :
    (2 : ℂ) • (Omg (fun a b => (Module.finrank ℝ ℂ : ℂ)⁻¹ • (A a b - Complex.I • B a b)) +
      Omg fun a b => (Module.finrank ℝ ℂ : ℂ)⁻¹ • (A a b + Complex.I • B a b)) = Omg A - Omg B := by
  simp only [Omg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Complex.finrank_real_complex, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  match_scalars <;> first | ring1 | linear_combination Complex.I_sq
theorem isLocallyFiniteVector_casimir_complex {j : GLFin n ℂ →* GK K n} (h : IsSmoothStableAtPlace V j) {φ : V} {U : Submodule ℂ (Fa K n)} [FiniteDimensional ℂ U] (hφ : φ.1 ∈ U)
    (hU : ∀ ψ ∈ U, (∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ)) ∈ U)
    (hU' : ∀ ψ ∈ U, (∑ a, ∑ b, elementaryLieDerivative (j.comp (cj n)) a b (elementaryLieDerivative (j.comp (cj n)) b a ψ)) ∈ U) :
    IsLocallyFiniteVector (Omg (fun a b => h.lv (single a b 1)) - Omg fun a b => h.lv (single a b RCLike.I)) φ := by
  refine ⟨U.comap V.subtype, fd_comap U, hφ, fun ψ hψ => ?_⟩
  have p := hU _ hψ
  have q := hU' _ hψ
  rw [Submodule.subtype_apply, sum_elementaryDeriv_eq_casimir_val _ h.elementaryDeriv_eq_restrictedLieDeriv] at p
  rw [Submodule.subtype_apply, sum_elementaryDeriv_eq_casimir_val (fun a b =>
    (Module.finrank ℝ ℂ : ℂ)⁻¹ • (h.lv (single a b 1) + Complex.I • h.lv (single a b RCLike.I))) (fun a b ψ => by
      have e1 : lieDerivativeAlong (j.comp (cj n)) (single a b 1) ψ.1 = lieDerivativeAlong j (single a b 1) ψ.1 := by
        rw [lieDeriv_comp_conj, map_single, map_one]
      have e2 : lieDerivativeAlong (j.comp (cj n)) (single a b RCLike.I) ψ.1 = -lieDerivativeAlong j (single a b RCLike.I) ψ.1 := by
        rw [lieDeriv_comp_conj, map_single, RCLike.conj_I, ← single_neg]
        exact congrArg (fun P : Module.End ℂ V => (P ψ).1) (h.neg _)
      funext g
      show (lieDerivativeAlong _ _ _ g - _ * lieDerivativeAlong _ _ _ g) / _ = _ * (lieDerivativeAlong _ _ _ g + _ * lieDerivativeAlong _ _ _ g)
      rw [e1, e2, div_eq_inv_mul, Pi.neg_apply, mul_neg, sub_neg_eq_add])] at q
  have := U.smul_mem 2 (U.add_mem p q)
  rw [← Submodule.coe_add, ← Submodule.coe_smul, ← LinearMap.add_apply, ← LinearMap.smul_apply] at this
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  convert this using 3
  exact (casimir_holomorphic_add_antiholomorphic _ _).symm
end AutomorphicRepComparison.CasimirEstimates
end
end
section
open NumberField Matrix Filter Topology MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.CasimirEstimates
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_val mem_unitaryMaximalCompact lD)
open RamanujanSelberg (GK GLFin SquareMatrix₇ ipK PairsWithCuspidal)
open SymplecticTransfer (rt)
open AutomorphicRepComparison.Cen AutomorphicRepComparison.InvariantPairing AutomorphicRepComparison.Pair
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
variable (μ D) in
def IsSquareIntegrableCuspidal (a : Fa K n) : Prop := res1 a ∈ SymplecticTransfer.C2 (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D
open LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing GT.Spa EisensteinContinuation.N in
theorem ex_R (h : IsPeterssonData μ D) : ∃ (ρ : LocalHarmonicAnalysis.UnitaryContinuousRep (G1 K (Fin n))) (R : Fa K n →ₗ[ℂ] ρ.E), LocalHarmonicAnalysis.CompactApproximateIdentity ρ μ ∧
    (∀ a b, IsSquareIntegrableCuspidal μ D a → IsSquareIntegrableCuspidal μ D b → ⟪R b, R a⟫_ℂ = ipK μ D a b) ∧
    ∀ (g : G1 K (Fin n)) a, IsSquareIntegrableCuspidal μ D a → R (rt g.1 a) = ρ.ρ g (R a) := by
  obtain ⟨hμ, hD⟩ := h
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := 𝒩 K (Fin n)) hD
  obtain ⟨p, hp⟩ := (C2S (Γ1 K (Fin n)) μ D (𝒩 K (Fin n))).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have e : ∀ a (ha : IsSquareIntegrableCuspidal μ D a), p (res1 a) = ⟨res1 a, ha⟩ := fun a ha => LinearMap.congr_fun hp ⟨res1 a, ha⟩
  refine ⟨lTwoClosureRep hσ hD, jH hσ ∘ₗ p ∘ₗ res1, compactApproximateIdentity_of_smoother hσ hD Γ1_fin hf sm, fun a b ha hb => ?_, fun g a ha => ?_⟩
  · show ⟪jH hσ (p (res1 b)), jH hσ (p (res1 a))⟫_ℂ = _
    rw [e a ha, e b hb, inner_hilbertEmbedding]
    exact integral_congr_ae ((jH_ae_eq_restrict hσ ⟨res1 b, hb⟩).mono fun y hy => by simp only [hy]; rfl)
  · show jH hσ (p (res1 (rt g.1 a))) = π0 hσ g (jH hσ (p (res1 a)))
    rw [e a ha, π0_j hσ hD, e (rt g.1 a) (hσ.2.1 g _ ha)]
    rfl
variable {π : Cusp K (Fin n)} {φ : Fa K n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : Fa K n →ₗ[ℂ] H}
theorem lt_of (p : PairsWithCuspidal φ π μ D) {a} (ha : a ∈ π.1) : IsSquareIntegrableCuspidal μ D a := p.2.2.1.1.1 ⟨a, ha, rfl⟩
theorem norm_map_rightTranslate (hR : ∀ a b, IsSquareIntegrableCuspidal μ D a → IsSquareIntegrableCuspidal μ D b → ⟪R b, R a⟫_ℂ = ipK μ D a b) (p : PairsWithCuspidal φ π μ D) {a} (ha : a ∈ π.1) (x) :
    ‖R (rt x a)‖ = ‖R a‖ := by
  have := p.1
  have e := petersson_rightTranslate p.2.1 (π.rat ha) (π.rat ha) (sameSplitCentreAction_of_pairable (pairable_of_mem p ha) ha) x
  rw [← hR _ _ (lt_of p ha) (lt_of p ha), ← hR _ _ (lt_of p (π.rinv x _ ha)) (lt_of p (π.rinv x _ ha))] at e
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, e]
theorem mem_fin (hn : 0 < n) {ψ} : ψ ∈ fin π ↔ ψ ∈ π.fin := by rw [← (u1 K n hn π).1]; rfl
theorem step (hn : 0 < n) (hR : ∀ a b, IsSquareIntegrableCuspidal μ D a → IsSquareIntegrableCuspidal μ D b → ⟪R b, R a⟫_ℂ = ipK μ D a b) (p : PairsWithCuspidal φ π μ D) {u} (hu : u ∈ π.fin)
    {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} (hj : AtOne 𝕜 j) (X) :
    ‖R (rt (j (matrixExpGL X 1)) u) - R u‖ ^ 2 ≤ 2 * (‖R u‖ * ‖R (lieDerivativeAlong j X u)‖) := by
  have f := hj _ flow_all X
  have hv : lieDerivativeAlong j X u ∈ π.fin := (mem_fin hn).1 (hj _ ((u1 K n hn π).2.1 u ((mem_fin hn).2 hu)).1 X)
  have su := u2 K n hn π (unitary_of_pairable p) u hu
  have sv := u2 K n hn π (unitary_of_pairable p) _ hv
  have P := ((pair mgB K n hn μ D ⟨p.1, p.2.1⟩ _ u (cm_fin hn p hv sv) su (sameSplitCentreAction_of_pairable (pairable_of_mem p hv.1) hu.1)).2.2.2
    ℝ volume (indicator (Icc 0 1) 1) _ (Icc 0 1)
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) f.cont isCompact_Icc
    fun z hz => indicator_of_notMem hz _).1
  have ind : ∀ F : ℝ → ℂ, ∫ z, indicator (Icc 0 1) 1 z * F z = ∫ z in (0 : ℝ)..1, F z := fun F => by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1; funext z
    by_cases h : z ∈ Icc (0 : ℝ) 1 <;> simp [h]
  simp only [ind] at P
  have e : (fun g => ∫ z in (0 : ℝ)..1, lieDerivativeAlong j X u (g * j (matrixExpGL X z))) = rt (j (matrixExpGL X 1)) u - u := funext fun g => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u (g * j (matrixExpGL X t)))
      (f' := fun z => lieDerivativeAlong j X u (g * j (matrixExpGL X z))) (fun s _ => f.der su.sm g s)
      ((sv.cont.comp (continuous_const.mul f.cont)).intervalIntegrable _ _)]
    simp [rt, expG_zero]
  rw [e, ← hR _ _ (lt_of p (sub_mem (π.rinv _ _ hu.1) hu.1)) (lt_of p hu.1), map_sub] at P
  have b : ‖⟪R u, R (rt (j (matrixExpGL X 1)) u) - R u⟫_ℂ‖ ≤ ‖R u‖ * ‖R (lieDerivativeAlong j X u)‖ := by
    rw [P]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => ?_).trans_eq (by rw [sub_zero, abs_one, mul_one])
    rw [← hR _ _ (lt_of p (π.rinv _ _ hv.1)) (lt_of p hu.1), ← norm_map_rightTranslate hR p hv.1 (j (matrixExpGL X z))]
    exact norm_inner_le_norm _ _
  have c := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans b)
  rw [inner_sub_right, map_sub, inner_self_eq_norm_sq] at c
  rw [norm_sub_sq (𝕜 := ℂ), norm_map_rightTranslate hR p hu.1, inner_re_symm]
  linarith
section td
variable {I : Type} (R) (u : I → Fa K n)
def IsUniformlyNearIdentity (y : GK K n → GK K n) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 1, ∀ i, ‖R (rt (y x) (u i)) - R (u i)‖ ≤ ε * ‖R (u i)‖
variable {R u}
theorem IsUniformlyNearIdentity.mul (iv : ∀ i x y, ‖R (rt x (rt y (u i) - u i))‖ = ‖R (rt y (u i) - u i)‖) {y z} (a : IsUniformlyNearIdentity R u y) (b : IsUniformlyNearIdentity R u z) :
    IsUniformlyNearIdentity R u fun x => y x * z x := fun ε hε => by
  filter_upwards [a (ε / 2) (by positivity), b (ε / 2) (by positivity)] with x p q i
  have e : R (rt (y x * z x) (u i)) - R (u i) = R (rt (y x) (rt (z x) (u i) - u i)) + (R (rt (y x) (u i)) - R (u i)) := by
    rw [← map_sub, ← map_sub, ← map_add]
    congr 1; funext g; simp [rt, mul_assoc]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [iv, map_sub]
  linarith [p i, q i]
theorem isUniformlyNearIdentity_one : IsUniformlyNearIdentity R u fun _ => 1 := fun ε hε => .of_forall fun x i => by
  rw [rightTranslate_one₁₃, sub_self, norm_zero]; positivity
theorem piecewise_insert_eq_mulSingle_mul {W G : Type} [DecidableEq W] [Group G] {s : Finset W} {a : W} (h : a ∉ s) (g : W → G) :
    (insert a s).piecewise g 1 = Pi.mulSingle a (g a) * s.piecewise g 1 := funext fun v => by
  by_cases e : v = a
  · subst e; simp [Finset.piecewise, h]
  · simp [Finset.piecewise, e]
theorem isUniformlyNearIdentity_id (iv : ∀ i x y, ‖R (rt x (rt y (u i) - u i))‖ = ‖R (rt y (u i) - u i)‖)
    (h1 : ∀ w, IsUniformlyNearIdentity R u fun x => jR w (x.1.1 w)) (h2 : ∀ w, IsUniformlyNearIdentity R u fun x => jC w (x.1.2 w)) (h3 : IsUniformlyNearIdentity R u fun x => (1, x.2)) :
    IsUniformlyNearIdentity R u fun x => x := by
  have a : ∀ s : Finset (RP K), IsUniformlyNearIdentity R u fun x => ((s.piecewise x.1.1 1, 1), 1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.piecewise_empty]; exact isUniformlyNearIdentity_one
    | insert w s h ih =>
      convert (h1 w).mul iv ih using 2 with x
      rw [piecewise_insert_eq_mulSingle_mul h]
      exact Prod.ext (Prod.ext rfl (mul_one _).symm) (mul_one _).symm
  have b : ∀ s : Finset (CP K), IsUniformlyNearIdentity R u fun x => ((1, s.piecewise x.1.2 1), 1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.piecewise_empty]; exact isUniformlyNearIdentity_one
    | insert w s h ih =>
      convert (h2 w).mul iv ih using 2 with x
      rw [piecewise_insert_eq_mulSingle_mul h]
      exact Prod.ext (Prod.ext (mul_one _).symm rfl) (mul_one _).symm
  convert ((a Finset.univ).mul iv (b Finset.univ)).mul iv h3 using 2 with x
  simp
theorem isUniformlyNearIdentity_place {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {c : ℝ} (c0 : 0 < c)
    (h : ∀ i X, ‖R (rt (j (matrixExpGL X 1)) (u i)) - R (u i)‖ ^ 2 ≤ 2 * (‖R (u i)‖ * (c * nrm X * ‖R (u i)‖)))
    {q : GK K n → GLFin n 𝕜} (hq : Continuous q) (q1 : q 1 = 1) : IsUniformlyNearIdentity R u fun x => j (q x) := fun ε hε => by
  have := (hq.tendsto' 1 1 q1).eventually (exp_nhds (δ := ε ^ 2 / (2 * c)) (by positivity))
  filter_upwards [this] with x ⟨X, a, b⟩ i
  rw [← b]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((h i X).trans ?_)
  rw [lt_div_iff₀ (by positivity)] at a
  nlinarith [mul_le_mul_of_nonneg_right a.le (sq_nonneg ‖R (u i)‖)]
end td
theorem pairable_transfer_of_ne_zero {π' : Cusp K (Fin n)} (h0 : φ ≠ 0) (p : PairsWithCuspidal φ π μ D) (p' : PairsWithCuspidal φ π' μ D) {ψ} (h : ψ ∈ π.1) : PairsWithCuspidal ψ π' μ D := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨-, -, -, s, -, c, d⟩ := p
  obtain ⟨a1, a2, a3, s', a4, c', d'⟩ := p'
  refine ⟨a1, a2, a3, s', a4, c', End.cen_span fun t x => ?_⟩
  have m := Submodule.mem_span_singleton_self (R := ℂ) φ
  rw [c ψ h, mul_right_cancel₀ hg ((d φ m t g).symm.trans (d' φ m t g))]
theorem orth (hn : 0 < n) {π' : Cusp K (Fin n)} (h0 : φ ≠ 0) (p : PairsWithCuspidal φ π μ D) (p' : PairsWithCuspidal φ π' μ D) (ne : π ≠ π')
    {a b} (ha : a ∈ π.fin) (hb : b ∈ π'.fin) : ipK μ D a b = 0 := by
  have I := u4 u1 K n hn π
  have C := (u5 u1 u2 u4 twP K n hn π).1
  obtain ⟨T, eT, hT⟩ := d4 u1 u2 mgB pair K n hn (fin π) π' μ D I.1 fun ψ h =>
    have h' := (mem_fin hn).1 h
    ⟨cm_fin hn p h' (u2 K n hn π (unitary_of_pairable p) ψ h'), (C.2 ψ h).1.toFin', pairable_transfer_of_ne_zero h0 p p' h'.1⟩
  rcases I.2.2 _ inf_le_left (End.isAdelicLieCompactSubmodule_inf_ker I.1 eT) with z | z
  · exact absurd (m1 u1 u6 K n hn π π' T eT fun ψ h => ⟨(hT ψ h).1.1, fun e =>
      (Submodule.mem_bot ℂ).1 (z ▸ Submodule.mem_inf.2 ⟨h, e⟩)⟩) ne
  · have m : a ∈ fin π ⊓ LinearMap.ker T := by rw [z]; exact (mem_fin hn).2 ha
    rw [← (hT a m.1).2 b hb, show T a = 0 from m.2]
    exact End.innerProduct_zero_left _
end AutomorphicRepComparison.CasimirEstimates
end
end
section
open NumberField Matrix Filter Topology MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ ipK PairsWithCuspidal)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (mem_KA')
open AutomorphicRepComparison.Cen AutomorphicRepComparison.InvariantPairing AutomorphicRepComparison.Pair
namespace CasimirEstimates
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
  {V : Submodule ℂ (Fa K n)} {φ : Fa K n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : Fa K n →ₗ[ℂ] H}
theorem place (hn : 0 < n) (hR : ∀ a b, IsSquareIntegrableCuspidal μ D a → IsSquareIntegrableCuspidal μ D b → ⟪R b, R a⟫_ℂ = ipK μ D a b) (hφ : φ ∈ V) (F : Fin' φ)
    {I : Type} {π : I → Cusp K (Fin n)} (p : ∀ i, PairsWithCuspidal φ (π i) μ D) {T : I → Fa K n →ₗ[ℂ] Fa K n} (eT : ∀ i, Eqv V (T i))
    (mT : ∀ i, ∀ ψ ∈ V, T i ψ ∈ (π i).fin) {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} (hj : AtOne 𝕜 j) (h : IsSmoothStableAtPlace V j)
    (jk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ StandardMaximalCompactAdelic K n)
    (hc : IsLocallyFiniteVector (Omg (fun a b => h.lv (single a b 1)) - Omg fun a b => h.lv (single a b RCLike.I)) ⟨φ, hφ⟩)
    {q : GK K n → GLFin n 𝕜} (hq : Continuous q) (q1 : q 1 = 1) : IsUniformlyNearIdentity R (fun i => T i φ) fun x => j (q x) := by
  have : FiniteDimensional ℂ (compactOrbitSpan (StandardMaximalCompactAdelic K n) φ) := fin_K F
  obtain ⟨c, c0, b⟩ := h.bound (H := H) (φ := ⟨φ, hφ⟩) (mem_orb (StandardMaximalCompactAdelic K n) φ) (fun k hk => orb_st _ φ _ (jk k hk)) hc
  have eq : ∀ i X (ψ : V), T i (h.lv X ψ).1 = lieDerivativeAlong j X (T i ψ.1) := fun i X ψ => hj _ (eT i ψ.1 ψ.2).1 X
  refine isUniformlyNearIdentity_place c0 (fun i X => (step hn hR (p i) (mT i φ hφ) hj X).trans ?_) hq q1
  have := b (R ∘ₗ T i ∘ₗ V.subtype) (fun Y a c => ?_) X
  · have e : ‖R (T i (h.lv X ⟨φ, hφ⟩).1)‖ ≤ c * nrm X * ‖R (T i φ)‖ := this
    rw [eq] at e
    gcongr
  show ⟪R (T i (h.lv Y c).1), R (T i a.1)⟫_ℂ = -⟪R (T i c.1), R (T i (h.lv Y a).1)⟫_ℂ
  have ma := mT i _ a.2
  have mc := mT i _ c.2
  have ma' := mT i _ (h.lv Y a).2
  have mc' := mT i _ (h.lv Y c).2
  have sc := u2 K n hn (π i) (unitary_of_pairable (p i))
  rw [hR _ _ (lt_of (p i) ma.1) (lt_of (p i) mc'.1), hR _ _ (lt_of (p i) ma'.1) (lt_of (p i) mc.1)]
  rw [eq] at ma' mc'
  rw [eq, eq, eq_neg_iff_add_eq_zero, add_comm]
  exact hj _ (pair mgB K n hn μ D ⟨(p i).1, (p i).2.1⟩ _ _ (cm_fin hn (p i) ma (sc _ ma)) (sc _ mc)
    (sameSplitCentreAction_of_pairable (pairable_of_mem (p i) ma.1) mc.1)).2.2.1 Y (sc _ ma).sm (cm_fin hn (p i) ma' (sc _ ma')) (sc _ mc')
end CasimirEstimates
open CasimirEstimates
theorem o1b : O1b := by
  intro K _ _ n hn V μ D hPD hV hC ⟨om, hom, _⟩ φ hφ ⟨U, fU, mU, _, cU⟩
  rw [← Set.finite_coe_iff]
  set I := {π : Cusp K (Fin n) | PairsWithCuspidal φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0}
  have p : ∀ i : I, PairsWithCuspidal φ i.1 μ D := fun i => i.2.1
  have h0 : ∀ i : I, φ ≠ 0 := fun i e => by
    obtain ⟨ψ, -, h⟩ := i.2.2
    exact h (e ▸ End.innerProduct_zero_left ψ)
  have prV : ∀ i : I, ∀ ψ ∈ V, PairsWithCuspidal ψ i.1 μ D := fun i ψ h => by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 (h0 i)
    obtain ⟨p1, p2, p3, s, hs, c, d⟩ := p i
    refine ⟨p1, p2, p3, s, hs, c, End.cen_span fun t x => ?_⟩
    have a := d φ (Submodule.mem_span_singleton_self _) t g
    rw [hom φ hφ] at a
    rw [hom ψ h, mul_right_cancel₀ hg a]
  choose T eT hT using fun i : I => d4 u1 u2 mgB pair K n hn V i.1 μ D hV fun ψ h => ⟨(hC ψ h).1, (hC ψ h).2, prV i ψ h⟩
  obtain ⟨ρ, R, compactApproximateIdentity₂, hR, eR⟩ := ex_R hPD
  have mT : ∀ i : I, ∀ ψ ∈ V, T i ψ ∈ i.1.fin := fun i ψ h => (hT i ψ h).1
  have lt : ∀ i : I, IsSquareIntegrableCuspidal μ D (T i φ) := fun i => lt_of (p i) (mT i φ hφ).1
  have F := (hC φ hφ).2
  have td : IsUniformlyNearIdentity R (fun i => T i φ) fun x => x := by
    refine isUniformlyNearIdentity_id (fun i x y => norm_map_rightTranslate hR (p i) (sub_mem (i.1.rinv y _ (mT i φ hφ).1) (mT i φ hφ).1) x)
      (fun w => ?_) (fun w => ?_) fun ε hε => ?_
    · have h : IsSmoothStableAtPlace V (jR w) := ⟨fun ψ a => smoothAt_jR (hC ψ a).2.sm w, fun ψ a => (hV ψ a).1.1 w⟩
      exact place hn hR hφ F p eT mT (fun Q q => q.1 w) h (fun k hk => mem_KA'.2 ⟨⟨mulSingle_mem_pi_KU w hk, one_mem _⟩, one_mem _⟩)
        (isLocallyFiniteVector_casimir_real h mU (cU.1 w)) ((continuous_apply w).comp (continuous_fst.comp continuous_fst)) rfl
    · have h : IsSmoothStableAtPlace V (jC w) := ⟨fun ψ a => smoothAt_jC (hC ψ a).2.sm w, fun ψ a => ((hV ψ a).1.2 w).1⟩
      exact place hn hR hφ F p eT mT (fun Q q => (q.2 w).1) h (fun k hk => mem_KA'.2 ⟨⟨one_mem _, mulSingle_mem_pi_KU w hk⟩, one_mem _⟩)
        (isLocallyFiniteVector_casimir_complex h mU (cU.2 w).1 (cU.2 w).2) ((continuous_apply w).comp (continuous_snd.comp continuous_fst)) rfl
    · obtain ⟨J, o, f⟩ := F.lev
      filter_upwards [(o.preimage continuous_snd).mem_nhds (show (1 : GK K n) ∈ _ from J.one_mem)] with x hx i
      rw [← (eT i φ hφ).2.2, show rt ((1, x.2) : GK K n) φ = φ from funext (f _ hx), sub_self, norm_zero]
      positivity
  have := hPD.1
  refine orth_fin ρ μ compactApproximateIdentity₂ (fun i : I => R (T i φ)) (fun i z => ?_) (fun i k ne => ?_) ?_
  · obtain ⟨ψ, a, b⟩ := i.2.2
    apply b
    rw [← (hT i φ hφ).2 ψ a, ← hR _ _ (lt i) (lt_of (p i) a.1), z, inner_zero_right]
  · rw [hR _ _ (lt k) (lt i)]
    exact orth hn (h0 i) (p k) (p i) (fun e => ne (Subtype.ext e).symm) (mT k φ hφ) (mT i φ hφ)
  · filter_upwards [(continuous_subtype_val.tendsto (1 : G1 K (Fin n))).eventually (td (1 / 4) (by norm_num))] with g hg i
    rw [← eR g _ (lt i)]
    exact hg i
end AutomorphicRepComparison
end
end
