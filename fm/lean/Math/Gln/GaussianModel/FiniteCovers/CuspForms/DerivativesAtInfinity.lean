import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCuspForms
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.LieAlgebraAction
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FiniteCoverTheory.Forms
open GaussianFoundations.Ideles hiding near
open NumberField MeasureTheory Topology Automorphic Automorphic.Vectors ComplexConjugate
open Complex (I)
open Statement (atEmbedding near HasExponents)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical

variable {F : Type} [Field F] [NumberField F] {σ : F →+* ℂ}

theorem embAt_ext {x y : mixedSpace F} (h : ∀ τ, embAt τ x = embAt τ y) : x = y :=
  Prod.ext (funext fun w => by simpa [embAt_real] using h w.1.embedding) (funext fun w => by simpa [embAt_complex] using h w.1.embedding)

open InfinitePlace ComplexEmbedding in
theorem embAt_atEmbedding (σ τ : F →+* ℂ) (z) : embAt τ (atEmbedding σ z) =
    (mk σ).mult / 2 * ((if τ = σ then z else 0) + if τ = conjugate σ then conj z else 0) := by
  have inv := involutive_conjugate F
  have h (w : InfinitePlace F) : embAt w.embedding (atEmbedding σ z) =
      (mk σ).mult / 2 * ((if w.embedding = σ then z else 0) + if w.embedding = conjugate σ then conj z else 0) := by
    obtain r | c := w.isReal_or_isComplex
    · have : w.embedding = conjugate σ ↔ w.embedding = σ := by rw [← inv.eq_iff, conjugate_embedding_eq_of_isReal r]
      simp only [embAt_real ⟨w, r⟩, atEmbedding, this]
      split_ifs with e
      · simp [← e, mult, r, Complex.add_conj]
      · simp
    · have n : ¬w.IsReal := not_isReal_iff_isComplex.2 c
      have : w.embedding ≠ conjugate w.embedding := fun e => n (InfinitePlace.isReal_iff.2 e.symm)
      simp only [embAt_complex ⟨w, c⟩, atEmbedding]
      split_ifs with e e' e
      · exact (this (e ▸ e')).elim
      · simp [← e, mult, n]
      · rw [← mk_conjugate_eq, ← e]; simp [mult, n]
      · simp
  obtain e | e := embedding_mk_eq τ
  · exact e ▸ h _
  have := congrArg conj (h (mk τ))
  simpa [e, embAt_conjugate, inv.eq_iff, inv σ, apply_ite conj, map_ofNat, add_comm] using this

theorem mul_atEmbedding (y : mixedSpace F) (z) : y * atEmbedding σ z = atEmbedding σ (embAt σ y * z) := embAt_ext fun τ => by
  simp only [map_mul, embAt_atEmbedding]
  rw [mul_left_comm, mul_add]; congr 2 <;> split_ifs with e <;> simp [e, embAt_conjugate]

theorem atEmbedding_add (z w) : atEmbedding σ (z + w) = atEmbedding σ z + atEmbedding σ w := embAt_ext fun τ => by
  simp only [map_add, embAt_atEmbedding]; split_ifs <;> ring

@[simp] theorem atEmbedding_zero : atEmbedding σ 0 = 0 := by simpa using atEmbedding_add (σ := σ) 0 0

variable (σ) in
def up : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Mat F where
  toFun M := M.map (atEmbedding σ)
  map_add' _ _ := Matrix.ext fun _ _ => atEmbedding_add ..
  map_smul' c M := Matrix.ext fun i j => by
    simp only [Matrix.map_apply, Matrix.smul_apply, RingHom.id_apply]
    rw [Algebra.smul_def c (atEmbedding _ _), mul_atEmbedding, AlgHom.commutes, Algebra.smul_def]

theorem up_apply (M i j) : up σ M i j = atEmbedding σ (M i j) := rfl

theorem up_single (i j z) : up σ (.single i j z) = .single i j (atEmbedding σ z) :=
  Matrix.ext fun _ _ => by simp [up_apply, Matrix.single_apply, apply_ite (atEmbedding σ)]

theorem conj_up (A B : Mat F) (M) : A * up σ M * B = up σ (A.map (embAt σ) * M * B.map (embAt σ)) := Matrix.ext fun i j => by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, up_apply, Matrix.map_apply, mul_comm _ (B _ _), mul_atEmbedding, ← atEmbedding_add]; ring_nf

variable (σ) in
def part (L : Mat F → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := (L (up σ M) - I * L (up σ (I • M))) / (InfinitePlace.mk σ).mult

theorem part_eq (L : Mat F →ₗ[ℝ] ℂ) (M) : part σ L M = ∑ i, ∑ j, M i j * part σ L (.single i j 1) := by
  let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ := ⟨⟨part σ L, fun _ _ => by simp only [part, smul_add, map_add]; ring⟩, fun c M => by
    have (M : Matrix (Fin 2) (Fin 2) ℂ) : c • M = c.re • M + c.im • I • M := by
      ext; simp [← mul_assoc, ← add_mul]
    simp only [part, smul_comm I c]
    simp only [this, map_add, map_smul, smul_smul I I, Complex.I_mul_I, neg_one_smul, map_neg, RingHom.id_apply,
      Complex.real_smul, smul_eq_mul]
    conv_rhs => rw [← c.re_add_im]
    ring_nf; simp only [Complex.I_sq]; ring⟩
  show T M = ∑ i, ∑ j, M i j • T _
  simp only [← map_smul, ← map_sum]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one, ← Matrix.matrix_eq_sum_single]

theorem lie_eq_part (M) (φ : Fn F) (T : Fn F →ₗ[ℂ] ℂ) : T (lie σ M φ) = part σ (fun X => T (der X φ)) M := by
  have e (τ) : (up σ M).map (embAt τ) - I • (up σ (I • M)).map (embAt τ) = if τ = σ then ((InfinitePlace.mk σ).mult : ℂ) • M else 0 := by
    ext; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, up_apply, embAt_atEmbedding]
    split_ifs <;> simp <;> ring_nf <;> simp <;> ring
  have := congr(T ((∑ τ, lie τ $(e τ)) φ))
  simp only [apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_smul, map_sub, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← der_eq_sum, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
  rw [part, this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 InfinitePlace.mult_ne_zero)]

variable (σ) in
def casimirOf (B : Mat F → Mat F → ℂ) : ℂ := ∑ i, ∑ j, part σ (fun X => part σ (B X) (.single j i 1)) (.single i j 1)

theorem part_conj (L : Mat F → ℂ) (A B : Mat F) (M) : part σ (fun X => L (A * X * B)) M = part σ L (A.map (embAt σ) * M * B.map (embAt σ)) := by
  simp only [part, conj_up, Matrix.mul_smul, Matrix.smul_mul]

theorem map_inv_mul (y : (Mat F)ˣ) : y⁻¹.1.map (embAt σ) * y.1.map (embAt σ) = 1 := (Units.map (embAt σ).mapMatrix.toMonoidHom y).inv_mul

variable (σ) in
theorem exists_part (M) : ∃ T : (Mat F →L[ℝ] ℂ) →L[ℝ] ℂ, ∀ L, T L = part σ L M :=
  ⟨((InfinitePlace.mk σ).mult : ℂ)⁻¹ • (.apply ℝ ℂ (up σ M) - I • .apply ℝ ℂ (up σ (I • M))), fun _ => by simp [part, div_eq_inv_mul]⟩

theorem casimirOf_conj (B : Mat F →L[ℝ] Mat F →L[ℝ] ℂ) (y : (Mat F)ˣ) :
    casimirOf σ (fun X Y => B (y⁻¹.1 * X * y) (y⁻¹.1 * Y * y)) = casimirOf σ (B ·) := by
  obtain ⟨b, e⟩ : ∃ b : _ → _ → _ → _ → ℂ, ∀ M N, part σ (fun X => part σ (B X) N) M = ∑ i, ∑ j, M i j * ∑ k, ∑ l, N k l * b i j k l := by
    refine ⟨fun i j k l => part σ (fun X => part σ (B X) (.single k l 1)) (.single i j 1), fun M N => ?_⟩
    obtain ⟨T, e⟩ := exists_part σ N
    have := part_eq (σ := σ) (T ∘L B).1 M
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_def, e] at this
    rw [this]; congr! 3
    simp only [show ∀ X, part σ (B X) N = _ from fun X => part_eq (B X).1 N, ContinuousLinearMap.coe_coe]
    simp only [part, Fin.sum_univ_two]; ring
  have k (P Q : Matrix (Fin 2) (Fin 2) ℂ) : ∑ i, ∑ j, part σ (fun X => part σ (B X) (P * .single j i 1 * Q)) (P * .single i j 1 * Q) =
      ∑ i, ∑ j, part σ (fun X => part σ (B X) (P * Q * .single j i 1 * (P * Q))) (.single i j 1) := by
    simp [e, Fin.sum_univ_two, Matrix.mul_apply]; ring
  have := k (y⁻¹.1.map (embAt σ)) (y.1.map (embAt σ))
  simp only [map_inv_mul, one_mul, mul_one] at this
  simpa only [← part_conj] using! this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : GA F → E} {n : ℕ}

def slice (φ : GA F → E) (g : GA F) (A : Mat F) : E := φ (g * archGL (Function.invFun Units.val A))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem slice_unit (g) (y : (Mat F)ˣ) : slice φ g y = φ (g * archGL y) := by
  rw [slice, Function.leftInverse_invFun Units.val_injective]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem slice_near (g) (y : (Mat F)ˣ) : slice φ g =ᶠ[𝓝 y.1] fun A => slice φ (g * archGL y) (y⁻¹.1 * A) := by
  filter_upwards [y.nhds]; rintro _ ⟨z, rfl⟩
  rw [← Units.val_mul, slice_unit, slice_unit, mul_assoc, ← map_mul, mul_inv_cancel_left]

def HasDerivs (n : ℕ) (φ : GA F → E) : Prop := ∀ g, ContDiffAt ℝ n (slice φ g) 1

def grad (φ : GA F → E) (g : GA F) : Mat F →L[ℝ] E := fderiv ℝ (slice φ g) 1

namespace HasDerivs

theorem contDiffAt (h : HasDerivs n φ) (g) (y : (Mat F)ˣ) : ContDiffAt ℝ n (slice φ g) y :=
  (ContDiffAt.comp (g := slice φ _) (f := (y⁻¹.1 * ·)) y.1 (by rw [y.inv_mul]; exact h _) (by fun_prop)).congr_of_eventuallyEq (slice_near g y)

theorem continuous (h : HasDerivs n φ) (g) : Continuous fun y => φ (g * archGL y) := continuous_iff_continuousAt.2 fun y => by
  simpa [Function.comp_def] using (h.contDiffAt g y).continuousAt.comp Units.continuous_val.continuousAt

theorem hasFDerivAt (h : HasDerivs (n + 1) φ) (g) (y : (Mat F)ˣ) : HasFDerivAt (slice φ g) (grad φ (g * archGL y) ∘L .mul ℝ (Mat F) y⁻¹.1) y :=
  (HasFDerivAt.comp (g := slice φ _) (f := (y⁻¹.1 * ·)) y.1 (by rw [y.inv_mul]; exact ((h _).differentiableAt (by simp)).hasFDerivAt)
    (ContinuousLinearMap.mul ℝ (Mat F) y⁻¹.1).hasFDerivAt).congr_of_eventuallyEq (slice_near g y)

protected theorem grad (h : HasDerivs (n + 1) φ) : HasDerivs n (grad φ) := fun g => by
  refine (((h g).fderiv_right (m := n) le_rfl).clm_comp (ContinuousLinearMap.mul ℝ (Mat F)).contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [Units.nhds (1 : (Mat F)ˣ)]; rintro _ ⟨y, rfl⟩
  rw [(h.hasFDerivAt g y).fderiv, slice_unit]
  exact ContinuousLinearMap.ext fun X => congrArg (grad φ _) (y.inv_mul_cancel_left X).symm

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]
  {y : K → (Mat F)ˣ} {ψ : Fn F}

theorem der_integral (h : HasDerivs (n + 1) φ) (cy : Continuous y) {T : K → E →L[ℝ] ℂ} (cT : Continuous T) (s : Smooth ψ)
    (e : ∀ g, ψ g = ∫ x, T x (φ (g * archGL (y x))) ∂μ) (X : Mat F) (g) :
    der X ψ g = ∫ x, T x (grad φ (g * archGL (y x)) ((y x)⁻¹.1 * X * y x)) ∂μ := by
  obtain ⟨c, zero, d⟩ : ∃ c : ℝ → (Mat F)ˣ, c 0 = 1 ∧ ∀ t, HasDerivAt (fun t => (c t).1) ((c t).1 * X) t :=
    let := NormedAlgebra.restrictScalars ℚ ℝ (Mat F)
    ⟨fun t => (NormedSpace.isUnit_exp (t • X)).unit, by simp, hasDerivAt_exp_smul_const X⟩
  have cc : Continuous c := Units.isOpenEmbedding_val.continuous_iff.2 (continuous_iff_continuousAt.2 fun t => (d t).continuousAt)
  have int {u : K → ℂ} (c : Continuous u) : Integrable u μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  let u (t x) := T x (grad φ (g * archGL (c t * y x)) ((y x)⁻¹.1 * X * y x))
  have cu : Continuous u.uncurry := cT.snd'.clm_apply (((h.grad.continuous g).comp (cc.fst'.mul cy.snd')).clm_apply
    ((((Units.continuous_coe_inv.comp cy).mul continuous_const).mul (Units.continuous_val.comp cy)).snd'))
  have cv (t) : Continuous fun x => T x (φ (g * archGL (c t * y x))) := cT.clm_apply ((h.continuous g).comp (continuous_const.mul cy))
  obtain ⟨C, l⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn cu.continuousOn
  have k := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := u) (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    (.of_forall fun t => (int (cv t)).1) (int (cv 0)) (int (cu.uncurry_left 0)).1 (.of_forall fun x t m => l (t, x) ⟨m, trivial⟩)
    (integrable_const C) (.of_forall fun x t _ => by
      simpa [u, Function.comp_def, mul_assoc, -Matrix.coe_units_inv] using (T x).hasFDerivAt.comp_hasDerivAt t
        ((h.hasFDerivAt g (c t * y x)).comp_hasDerivAt (f := fun t => (c t * y x).1) t ((d t).mul_const (y x).1) |>.congr_of_eventuallyEq
          (f₁ := fun t => φ (g * archGL (c t * y x))) (.of_forall fun _ => (slice_unit ..).symm)))).2
  have k' := (BoundedContinuousFunction.evalCLM ℝ g).hasFDerivAt.comp_hasDerivAt 0 ((s.hasFDerivAt (c 0)).comp_hasDerivAt 0 (d 0))
  simpa [u, zero, s.der_eq, -Matrix.coe_units_inv] using k'.unique (k.congr_of_eventuallyEq (.of_forall fun t => by simp [e, mul_assoc]))

end HasDerivs

variable {φ : GA F → ℂ} {s t : ℂ}

theorem near_unit (g) {A} {y : (Mat F)ˣ} (e : y.1 = 1 + .of A) : near φ g A = φ (g * archGL y) := by
  have : 1 + (Matrix.of A).map Statement.infiniteAdele = (archGL y).1 := Matrix.ext fun i j => by
    rw [archGL_apply, e]
    have (x : mixedSpace F) : Statement.infiniteAdele x = withArch x 0 := rfl
    by_cases h : i = j <;> apply Adele.ext <;> simp [h, this]
  simp [near, this]

theorem near_eq (g) : near φ g =ᶠ[𝓝 0] fun A => slice φ g (1 + ofEntries A) := by
  filter_upwards [((ofEntries (F := F)).continuous.const_add 1).tendsto' 0 1 (by simp) (Units.nhds (1 : (Mat F)ˣ))] with A ⟨y, e⟩
  exact (near_unit g e).trans ((slice_unit ..).symm.trans (congrArg _ e))

theorem _root_.FiniteCoverTheory.Statement.HasExponents.hasDerivs (h : HasExponents φ σ s t) : HasDerivs 2 φ := fun g => by
  let T : Mat F →L[ℝ] Fin 2 → Fin 2 → mixedSpace F := (Matrix.ofLinearEquiv ℝ).symm.toLinearMap.toContinuousLinearMap
  refine (ContDiffAt.comp (g := near φ g) (f := fun A => T (A - 1)) 1 (by simpa using h.smooth g)
    (T.contDiff.comp_contDiffAt _ (contDiffAt_id.sub contDiffAt_const))).congr_of_eventuallyEq ?_
  filter_upwards [Units.nhds (1 : (Mat F)ˣ)]; rintro _ ⟨y, rfl⟩
  exact (slice_unit ..).trans (near_unit g (add_sub_cancel 1 y.1).symm).symm

theorem deriv_near {g} {L : Mat F →L[ℝ] ℂ} (d : HasFDerivAt (slice φ g) L 1) (X : Fin 2 → Fin 2 → mixedSpace F) :
    deriv (fun t : ℝ => near φ g (t • X)) 0 = L (ofEntries X) := by
  have t : Filter.Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine (HasDerivAt.congr_of_eventuallyEq (d.hasLineDerivAt (ofEntries X)) ?_).deriv
  filter_upwards [t.eventually (near_eq (φ := φ) g)] with t e
  rw [e, map_smul]

theorem lie_eq {g} {L : Mat F →L[ℝ] ℂ} (d : HasFDerivAt (slice φ g) L 1) (i j) : Statement.lie σ i j φ g = part σ L (.single i j 1) := by
  rw [part, Matrix.smul_single, up_single, up_single, smul_eq_mul, mul_one]
  have e (z : ℂ) := deriv_near d (Matrix.single i j (atEmbedding σ z))
  exact congrArg₂ (fun a b : ℂ => (a - I * b) / (InfinitePlace.mk σ).mult) (e 1) (e I)

theorem _root_.FiniteCoverTheory.Statement.HasExponents.convolve (h : HasExponents φ σ s t) {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ] {y : K → (Mat F)ˣ} (cy : Continuous y) (k : C(K, ℂ)) {ψ : Fn F} (sm : Smooth ψ)
    (e : ∀ g, ψ g = ∫ x, k x * φ (g * archGL (y x)) ∂μ) : lie σ 1 ψ = (s + t) • ψ ∧ Vectors.casimir σ ψ = ((s - t) ^ 2 - 1) • ψ := by
  have d := h.hasDerivs
  have ad (X : Mat F) : Continuous fun x => (y x)⁻¹.1 * X * y x :=
    ((Units.continuous_coe_inv.comp cy).mul continuous_const).mul (Units.continuous_val.comp cy)
  have cT := (ContinuousLinearMap.mul ℝ ℂ).continuous.comp k.continuous
  have one := d.der_integral (n := 1) cy cT sm e
  have two (Y) := (d.grad (n := 1)).der_integral (n := 0) cy (cT.clm_comp ((ContinuousLinearMap.apply ℝ ℂ).continuous.comp (ad Y))) (smooth_der Y ψ) (one Y)
  let Is (a : ℂ) (u : K → ℂ) := Continuous u ∧ a = ∫ x, k x * u x ∂μ
  have int {u : K → ℂ} (c : Continuous u) : Integrable (fun x => k x * u x) μ :=
    (k.continuous.mul c).integrable_of_hasCompactSupport (.of_compactSpace _)
  have lin {a b u v} (p : Is a u) (q : Is b v) (c c' : ℂ) : Is (c * a + c' * b) fun x => c * u x + c' * v x :=
    ⟨by have := p.1; have := q.1; fun_prop, by
      simp only [mul_add, mul_left_comm (k _)]
      rw [integral_add ((int p.1).const_mul _) ((int q.1).const_mul _), integral_const_mul, integral_const_mul, ← p.2, ← q.2]⟩
  have add {a b u v} (p : Is a u) (q : Is b v) : Is (a + b) fun x => u x + v x := by simpa only [one_mul] using lin p q 1 1
  have parts {L : Mat F → ℂ} {u : K → Mat F → ℂ} (p : ∀ X, Is (L X) (u · X)) (M) : Is (part σ L M) fun x => part σ (u x) M := by
    have := lin (p (up σ M)) (p (up σ (I • M))) (InfinitePlace.mk σ).mult⁻¹ (-I / (InfinitePlace.mk σ).mult)
    convert this using 1 <;> [skip; ext] <;> unfold part <;> ring
  have first (i j g) := lie_eq (σ := σ) ((d g).differentiableAt (by simp)).hasFDerivAt i j
  have centre : lie σ 1 ψ = (s + t) • ψ := by
    ext g
    refine (lie_eq_part 1 ψ (BoundedContinuousFunction.evalCLM ℂ g).1).trans
      ((parts (fun X => ⟨(((d.grad (n := 1)).continuous g).comp cy).clm_apply (ad X), one X g⟩) 1).2.trans ?_)
    rw [BoundedContinuousFunction.smul_apply, e, ← integral_smul]; congr 1 with x
    dsimp only [Function.comp]
    rw [smul_eq_mul, mul_left_comm, ← h.centre, part_conj, mul_one, map_inv_mul]
    exact congrArg _ ((part_eq (grad φ _).1 1).trans (by simp [first, grad]))
  have quad : quadratic (lie σ) ψ = (s ^ 2 + t ^ 2 - 1 / 2) • ψ := by
    ext g
    have c (M N) := parts (fun X => parts (fun Y =>
      ⟨(((((d.grad (n := 1)).grad (n := 0)).continuous g).comp cy).clm_apply (ad X)).clm_apply (ad Y), two Y X g⟩) N) M
    have l (M N) : lie σ M (lie σ N ψ) g = part σ (fun X => part σ (fun Y => der X (der Y ψ) g) N) M :=
      (lie_eq_part M _ (BoundedContinuousFunction.evalCLM ℂ g).1).trans
        congr(part σ (fun X => $(lie_eq_part (σ := σ) N ψ ((BoundedContinuousFunction.evalCLM ℂ g).1 ∘ₗ der X))) M)
    have : Is (quadratic (lie σ) ψ g) fun x =>
        casimirOf σ fun X Y => grad (grad φ) (g * archGL (y x)) ((y x)⁻¹.1 * X * y x) ((y x)⁻¹.1 * Y * y x) := by
      simp only [quadratic, casimirOf, Fin.sum_univ_two, LinearMap.add_apply, Module.End.mul_apply, BoundedContinuousFunction.add_apply, l]
      exact add (add (c ..) (c ..)) (add (c ..) (c ..))
    rw [this.2, BoundedContinuousFunction.smul_apply, e, ← integral_smul]; congr 1 with x
    rw [smul_eq_mul, mul_left_comm, ← h.casimir]
    refine congrArg _ ((casimirOf_conj ..).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_))
    obtain ⟨T, e⟩ := exists_part σ (.single j i 1)
    rw [show Statement.lie σ j i φ = T ∘ grad φ from funext fun g => (first ..).trans (e _).symm,
      lie_eq (φ := T ∘ grad φ) (T.hasFDerivAt.comp 1 ((d.grad (n := 1) _).differentiableAt (by simp)).hasFDerivAt)]
    simp only [← e]; rfl
  refine ⟨centre, ?_⟩
  simp only [casimir_eq, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, quad, centre, map_smul]; module

end FiniteCoverTheory.Forms
