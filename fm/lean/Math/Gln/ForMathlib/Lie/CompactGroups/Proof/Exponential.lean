import Gln.ForMathlib.Lie.CompactGroups.Proof.Basic

open NormedSpace Filter Topology
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

theorem eventually_exists_exp_eq {G : Submonoid A} (closed : IsClosed (G : Set A)) (inv : ∀ g ∈ G, Ring.inverse g ∈ G)
    {U : Set A} (hU : U ∈ 𝓝 0) : ∀ᶠ g in 𝓝 1, g ∈ G → ∃ X ∈ lieAlgebraOf G, X ∈ U ∧ exp X = g := by
  have := FiniteDimensional.complete ℝ A
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨𝔤, h𝔤⟩ := exists_lieSubalgebra closed inv
  obtain ⟨C, hC⟩ := 𝔤.toSubmodule.exists_isCompl
  have := FiniteDimensional.complete ℝ (𝔤.toSubmodule × C)
  have d := ((hasStrictFDerivAt_exp.comp (0 : 𝔤.toSubmodule × C)
    (𝔤.toSubmodule.subtypeL ∘L .fst ℝ _ C).hasStrictFDerivAt).mul' (hasStrictFDerivAt_exp.comp (0 : 𝔤.toSubmodule × C)
      (C.subtypeL ∘L .snd ℝ _ C).hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun x => by
        obtain ⟨p, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hC).surjective x
        exact ⟨p, by simp [add_comm]⟩)
  simp only [Pi.mul_apply, map_zero, exp_zero, mul_one] at d
  rw [← d, eventually_map]
  filter_upwards [((continuous_subtype_val.comp continuous_fst).tendsto' 0 0 rfl).eventually hU,
    (continuous_snd.tendsto' 0 0 rfl).eventually (eventually_eq_zero (fun _ h _ => closed.closure_subset h) inv (D := C)
      fun Y hY h => Submodule.disjoint_def.1 hC.disjoint Y (h𝔤.ge h) hY)] with p h₁ h₂ h₃
  have := mul_mem (inv _ (h𝔤.le p.1.2 1)) (show exp p.1.1 * exp p.2.1 ∈ G from h₃)
  rw [one_smul, Ring.inverse_mul_cancel_left _ _ (by exact isUnit_exp _)] at this
  exact ⟨p.1, h𝔤.le p.1.2, h₁, by simp [h₂ this]⟩

private theorem injOn_projection_exp (P : A →ₗ[ℝ] A) :
    ∃ U ∈ 𝓝 (0 : A), Set.InjOn (fun X => P (exp X) + (X - P X)) U := by
  have := FiniteDimensional.complete ℝ A
  have h : HasStrictFDerivAt (fun X => P (exp X) + (X - P X)) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := by
    refine (((LinearMap.toContinuousLinearMap P).hasStrictFDerivAt.comp 0 hasStrictFDerivAt_exp_zero).add
      ((hasStrictFDerivAt_id 0).sub (LinearMap.toContinuousLinearMap P).hasStrictFDerivAt)).congr_fderiv ?_
    ext; simp
  exact ⟨_, (h.toOpenPartialHomeomorph _).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source,
    (h.toOpenPartialHomeomorph _).injOn⟩

end

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
private theorem exists_nhds_eq_of_orthogonal (W : Submodule ℝ (Matrix n n ℝ)) : ∃ U ∈ 𝓝 (0 : Matrix n n ℝ),
    ∀ X ∈ W, ∀ Y ∈ W, X ∈ U → Y ∈ U → (∀ Z ∈ W, ⟪Z, exp X⟫ = ⟪Z, exp Y⟫) → X = Y := by
  obtain ⟨P, h₁, h₂, h₃⟩ := exists_projection W
  obtain ⟨U, hU, h⟩ := injOn_projection_exp P
  refine ⟨U, hU, fun X hX Y hY a b e => h a b ?_⟩
  simp only [h₂ X hX, h₂ Y hY, sub_self, add_zero]
  rw [← sub_eq_zero, ← map_sub, ← traceInner_self_eq_zero]
  have := h₃ (exp X - exp Y) _ (h₁ (exp X - exp Y))
  rwa [map_sub, map_sub _ (exp X), e _ (h₁ _), sub_self, zero_sub, neg_eq_zero] at this

private def sqDistOne (x : Matrix n n ℝ) : ℝ := ⟪x - 1, x - 1⟫

private theorem continuous_sqDistOne : Continuous (sqDistOne : Matrix n n ℝ → ℝ) :=
  continuous_traceInner.comp (f := fun x : Matrix n n ℝ => (x - 1, x - 1)) (by fun_prop)

private theorem sqDistOne_mul_transpose {p q : Matrix n n ℝ} (hp : p ∈ Matrix.orthogonalGroup n ℝ)
    (hq : q ∈ Matrix.orthogonalGroup n ℝ) : sqDistOne (q * pᵀ) = 2 * Fintype.card n - 2 * ⟪p, q⟫ := by
  have h₁ : ⟪q * pᵀ, q * pᵀ⟫ = Fintype.card n := by
    rw [traceInner_apply, show (q * pᵀ)ᵀ * (q * pᵀ) = 1 from (mul_mem hq (Unitary.star_mem hp)).1, Matrix.trace_one]
  have h₂ : ⟪q * pᵀ, 1⟫ = ⟪p, q⟫ := by rw [traceInner_mul_right, traceInner_comm]; simp
  simp only [sqDistOne, map_sub, LinearMap.sub_apply, h₁, h₂, traceInner_comm 1 (q * pᵀ)]
  simp [traceInner_apply]
  ring

open scoped Matrix.Norms.Operator in
private theorem tendsto_mul_sqDistOne (X : Matrix n n ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) * sqDistOne (exp ((M : ℝ)⁻¹ • X))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv_atTop_nhds_zero_nat, (eventually_gt_atTop 0).mono fun M h => by simpa using h.ne'⟩
  have h₂ := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)).comp h₁
  have h₃ := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul ((continuous_traceInner.tendsto _).comp (h₂.prodMk_nhds h₂))
  rw [zero_mul] at h₃
  refine h₃.congr' ((eventually_gt_atTop 0).mono fun M h => ?_)
  have : (M : ℝ) ≠ 0 := by simpa using h.ne'
  simp only [Function.comp, slope_def_module, sqDistOne, sub_zero, inv_inv, zero_smul, exp_zero, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  field_simp
  rfl

open scoped Matrix.Norms.Operator in
private theorem eq_zero_of_max {A B Z : Matrix n n ℝ} (h : ∀ s : ℝ, ⟪A, exp (s • Z) * B⟫ ≤ ⟪A, B⟫) : ⟪A, Z * B⟫ = 0 := by
  have d := (LinearMap.toContinuousLinearMap (traceInner A)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0).mul_const B)
  rw [zero_smul, exp_zero, one_mul] at d
  exact IsLocalMax.hasDerivAt_eq_zero (.of_forall fun s => (h s).trans_eq (by simp)) d

variable {G : Submonoid (Matrix n n ℝ)} (compact : IsCompact (G : Set (Matrix n n ℝ)))
  (orth : G ≤ Matrix.orthogonalGroup n ℝ)

include compact orth

open scoped Matrix.Norms.Operator in
private theorem transpose_mem {g : Matrix n n ℝ} (hg : g ∈ G) : gᵀ ∈ G :=
  inverse_eq_transpose (orth hg) ▸ inverse_mem compact (fun _ h => (Unitary.toUnits ⟨_, orth h⟩).isUnit) hg

open scoped Matrix.Norms.Operator in
private theorem exists_exp_mul_exp_eq {𝔤 : LieSubalgebra ℝ (Matrix n n ℝ)} (h𝔤 : ↑𝔤 = lieAlgebraOf G) {X Y : Matrix n n ℝ}
    (hX : X ∈ 𝔤) (hY : Y ∈ 𝔤) : ∃ T ∈ 𝔤, exp T = exp X * exp Y := by
  have mem {Z} (hZ : Z ∈ 𝔤) (t : ℝ) : exp (t • Z) ∈ G := h𝔤.le hZ t
  have cancel {g} (hg : g ∈ G) (x) : x * g * gᵀ = x ∧ x * gᵀ * g = x := by
    rw [mul_assoc, mul_assoc, show g * gᵀ = 1 from (orth hg).2, show gᵀ * g = 1 from (orth hg).1, mul_one, and_self]
  obtain ⟨U, hU, inj⟩ := exists_nhds_eq_of_orthogonal 𝔤.toSubmodule
  obtain ⟨V, hV, hVo, hV1⟩ := mem_nhds_iff.1 (eventually_exists_exp_eq compact.isClosed
    (fun g hg => inverse_eq_transpose (orth hg) ▸ transpose_mem compact orth hg) hU)
  obtain ⟨δ, hδ, small⟩ : ∃ δ > 0, ∀ x ∈ G, sqDistOne x < δ → x ∈ V := by
    obtain ⟨δ, hδ, h⟩ := (compact.diff hVo).exists_forall_le' (a := 0) continuous_sqDistOne.continuousOn fun x hx =>
      traceInner_self_pos fun e => hx.2 (sub_eq_zero.1 e ▸ hV1)
    exact ⟨δ, hδ, fun x hx hl => by_contra fun hn => (h x ⟨hx, hn⟩).not_gt hl⟩
  obtain ⟨M, hM, hM0⟩ := ((((tendsto_mul_sqDistOne X).add (tendsto_mul_sqDistOne Y)).eventually
    (gt_mem_nhds (show (0 : ℝ) + 0 < δ / 2 by linarith))).and (eventually_gt_atTop 0)).exists
  have hM' : (M : ℝ) ≠ 0 := by simpa using hM0.ne'
  obtain ⟨a, ha⟩ : ∃ a : Matrix n n ℝ, a = exp ((M : ℝ)⁻¹ • Y) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Matrix n n ℝ, b = exp ((M : ℝ)⁻¹ • X) := ⟨_, rfl⟩
  have pw (Z : Matrix n n ℝ) : exp ((M : ℝ)⁻¹ • Z) ^ M = exp Z := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hM']
  let E (p : ℕ → Matrix n n ℝ) : ℝ := ∑ j ∈ Finset.range (M + M), sqDistOne (p (j + 1) * (p j)ᵀ)
  let C := {p : ℕ → Matrix n n ℝ | ∀ j, p j ∈ G} ∩ {p | p 0 = 1 ∧ p (M + M) = exp X * exp Y}
  have hC : IsCompact C := (isCompact_pi_infinite fun _ => compact).inter_right
    ((isClosed_eq (continuous_apply _) continuous_const).inter (isClosed_eq (continuous_apply _) continuous_const))
  let p₀ (j : ℕ) := b ^ (j - M) * a ^ min j M
  have h₀ : p₀ ∈ C := ⟨fun j => mul_mem (pow_mem (hb ▸ mem hX _) _) (pow_mem (ha ▸ mem hY _) _), by simp [p₀],
    by simp [p₀, ha, hb, pw]⟩
  obtain ⟨p, ⟨hp, hp0, hpN⟩, hmin⟩ := hC.exists_isMinOn ⟨_, h₀⟩ (f := E) (continuous_finsetSum _ fun j _ =>
    continuous_sqDistOne.comp (f := fun p : ℕ → Matrix n n ℝ => p (j + 1) * (p j)ᵀ) (by fun_prop)).continuousOn
  have nn (x : Matrix n n ℝ) : 0 ≤ sqDistOne x := traceInner_self_nonneg _
  have hE : E p < δ := by
    refine (hmin h₀).trans_lt ((Finset.sum_le_card_nsmul _ _ (sqDistOne b + sqDistOne a) fun j _ => ?_).trans_lt ?_)
    · rcases lt_or_ge j M with h | h
      · rw [show p₀ (j + 1) = a * p₀ j by
          simp [p₀, Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h), min_eq_left h.le,
            min_eq_left (Nat.succ_le_of_lt h), pow_succ'], (cancel (h₀.1 j) a).1]
        linarith [nn b]
      · rw [show p₀ (j + 1) = b * p₀ j by
          simp [p₀, Nat.succ_sub h, min_eq_right h, min_eq_right (Nat.le_succ_of_le h), pow_succ', mul_assoc],
          (cancel (h₀.1 j) b).1]
        linarith [nn a]
    · simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, ha, hb]
      linarith
  have hx (j) (hj : j < M + M) : ∃ Z ∈ 𝔤, Z ∈ U ∧ exp Z = p (j + 1) * (p j)ᵀ :=
    have m := mul_mem (hp (j + 1)) (transpose_mem compact orth (hp j))
    (hV (small _ m ((Finset.single_le_sum (f := fun j => sqDistOne (p (j + 1) * (p j)ᵀ))
      (fun _ _ => nn _) (Finset.mem_range.2 hj)).trans_lt hE)) m).imp fun _ h => ⟨h𝔤.ge h.1, h.2⟩
  have step (k) (hk : k + 1 < M + M) : p (k + 2) * (p (k + 1))ᵀ = p (k + 1) * (p k)ᵀ := by
    have mx (q) (hq : q ∈ G) : ⟪p k + p (k + 2), q⟫ ≤ ⟪p k + p (k + 2), p (k + 1)⟫ := by
      have h₁ : E p ≤ E _ := hmin (a := Function.update p (k + 1) q) ⟨fun j => by
        rcases eq_or_ne j (k + 1) with rfl | h
        · simpa
        · simpa [h] using hp j, by simpa using hp0, by simpa [hk.ne'] using hpN⟩
      rw [← sub_nonneg, ← Finset.sum_sub_distrib, Finset.sum_eq_add_of_mem k (k + 1) (by simp; omega) (by simpa)
        (by simp) (fun j _ hj => by
          rw [Function.update_of_ne hj.2, Function.update_of_ne (by simpa using hj.1), sub_self]),
        Function.update_self, Function.update_of_ne (by simp), Function.update_of_ne (by simp),
        sqDistOne_mul_transpose (orth (hp _)) (orth hq), sqDistOne_mul_transpose (orth hq) (orth (hp _)),
        sqDistOne_mul_transpose (orth (hp _)) (orth (hp _)), sqDistOne_mul_transpose (orth (hp _)) (orth (hp _)),
        traceInner_comm q, traceInner_comm (p (k + 1))] at h₁
      simp only [map_add, LinearMap.add_apply]
      linarith
    obtain ⟨Z, hZ, hZU, e⟩ := hx (k + 1) hk
    obtain ⟨Z', hZ', hZU', e'⟩ := hx k (by omega)
    rw [← e, ← e', inj Z hZ Z' hZ' hZU hZU' fun W hW => ?_]
    have := eq_zero_of_max fun s => mx _ (mul_mem (mem hW s) (hp (k + 1)))
    rw [traceInner_comm, traceInner_mul_right, add_mul, map_add, ← traceInner_transpose,
      transpose_eq_neg fun t => orth (mem hW t), Matrix.transpose_mul, Matrix.transpose_transpose, ← e, ← e', map_neg,
      LinearMap.neg_apply] at this
    linarith
  obtain ⟨Z, hZ, -, e⟩ := hx 0 (by omega)
  have all (j) (hj : j < M + M) : p (j + 1) * (p j)ᵀ = exp Z ∧ p (j + 1) = exp Z ^ (j + 1) := by
    induction j with
    | zero => exact ⟨e.symm, by simpa [hp0] using e.symm⟩
    | succ j ih =>
      have h := (step j hj).trans (ih (by omega)).1
      exact ⟨h, by rw [pow_succ', ← (ih (by omega)).2, ← h, (cancel (hp _) _).2]⟩
  refine ⟨(M + M) • Z, nsmul_mem hZ _, ?_⟩
  have := (all (M + M - 1) (by omega)).2
  rw [show M + M - 1 + 1 = M + M by omega, hpN] at this
  exact (Matrix.exp_nsmul ..).trans this.symm

theorem exists_exp_eq_of_isCompact {𝔤 : LieSubalgebra ℝ (Matrix n n ℝ)} (h𝔤 : ↑𝔤 = lieAlgebraOf G) {g : Matrix n n ℝ}
    (hg : g ∈ reachable (𝔤 : Set (Matrix n n ℝ))) : ∃ T ∈ 𝔤, exp T = g := by
  rw [reachable_eq_closure] at hg
  induction hg using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨0, zero_mem _, exp_zero⟩
  | mul _ _ _ _ a b =>
    obtain ⟨X, hX, rfl⟩ := a
    obtain ⟨Y, hY, rfl⟩ := b
    exact exists_exp_mul_exp_eq compact orth h𝔤 hX hY

end Science.CompactGroups
