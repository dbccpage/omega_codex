import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Density.Nonelementary

set_option autoImplicit false

open scoped MatrixGroups commutatorElement Topology
open Matrix Filter

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Density

theorem smul_eq_of_traces {F : Type} [CommRing F] (a b x : Matrix (Fin 2) (Fin 2) F) :
    (2 * commutatorParam a b) • x = (commutatorParam a b * x.trace) • 1 +
      (2 * (x * a).trace - x.trace * a.trace) • ⁅b, a * b⁆ +
      (2 * (x * b).trace - x.trace * b.trace) • ⁅a * b, a⁆ +
      (2 * (x * (a * b)).trace - x.trace * (a * b).trace) • ⁅a, b⁆ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutatorParam, det_fin_two, trace_fin_two, mul_apply, Ring.lie_def] <;> ring

variable {l q : ℕ} [Fact l.Prime] [Fact q.Prime] {G : Subgroup (SL(2, ℚ_[l]) × SL(2, ℂ_[q]))}

theorem tendsto_prime_pow : Tendsto (fun n : ℕ => (l : ℚ_[l]) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

theorem eq_zero_of_bounded {u v : ℚ_[l]} {C : ℝ} (h : ∀ n : ℕ, ‖u + ((l : ℚ_[l]) ^ n)⁻¹ * v‖ ≤ C) :
    v = 0 := by
  have h₁ := (tendsto_prime_pow (l := l)).zero_mul_isBoundedUnder_le
    (g := fun n : ℕ => u + ((l : ℚ_[l]) ^ n)⁻¹ * v) (isBoundedUnder_of ⟨C, h⟩)
  have h₂ := ((tendsto_prime_pow (l := l)).mul_const u).add_const v
  simpa using tendsto_nhds_unique h₂ (h₁.congr fun n => by simp [mul_add, NeZero.ne l])

theorem exists_upper (n : ℕ) : ∃ χ, IsIntegralAway l χ ∧ χ.1 = !![1, ((l : ℚ) ^ n)⁻¹; 0, 1] := by
  refine ⟨⟨_, by simp⟩, fun a b => ?_, rfl⟩
  fin_cases a <;> fin_cases b
  exacts [⟨0, 1, by simp⟩, ⟨n, 1, by simp [NeZero.ne l]⟩, ⟨0, 0, by simp⟩, ⟨0, 1, by simp⟩]

variable (hG : IsIharaLattice G)
include hG

theorem eq_one_of_trace_eq_two {x : SL(2, ℚ_[l]) × SL(2, ℂ_[q])} (hx : x ∈ G) (h : x.1.1.trace = 2) :
    x.1 = 1 := by
  have hpow (n : ℕ) : (x ^ n).1.1 = 1 + (n : ℚ_[l]) • (x.1.1 - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul, ih, add_mul, smul_mul_assoc,
        sub_mul, mul_self_eq, h, one_mul, Nat.cast_succ]
      module
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ a b, ‖(l : ℚ_[l]) ^ n * (x.1.1 - 1) a b‖ ≤ 1 := by
    simp only [eventually_all]
    exact fun a b => (tendsto_prime_pow.mul_const _).norm.eventually (ge_mem_nhds (by simp))
  obtain ⟨m, -, n, -, hmn, heq⟩ :=
    (Nat.frequently_atTop_iff_infinite.1 hsmall.frequently).exists_ne_map_eq_of_mapsTo
      (f := fun n => x ^ l ^ n) (t := {x ∈ G | ∀ a b, ‖x.1 a b‖ ≤ 1})
      (fun n hn => ⟨pow_mem hx _, fun a b => by
        rw [hpow, Nat.cast_pow, Matrix.add_apply]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hn a b))
        rw [Matrix.one_apply]
        split_ifs <;> simp⟩) hG.discrete
  have h' := congrArg (fun y => y.1.1) heq
  simp only [hpow, add_right_inj] at h'
  by_contra hne
  exact hmn (Nat.pow_right_injective (Fact.out : l.Prime).two_le (Nat.cast_injective
    (smul_left_injective ℚ_[l] (sub_ne_zero.2 fun h => hne (Subtype.ext h)) h')))

theorem eq_smul_one_of_conj_mem {a : Matrix (Fin 2) (Fin 2) ℚ_[l]}
    {S : Set (Matrix (Fin 2) (Fin 2) ℚ_[l])} (hS : IsCompact S)
    (h : ∀ x ∈ G, x.1.1 * a * (x.1⁻¹).1 ∈ S) : a = (a.trace / 2) • 1 := by
  have hbound (i j : Fin 2) : ∃ D : ℝ, ∀ χ, IsIntegralAway l χ →
      ‖((toPadic l χ).1 * a * (toPadic l χ).1.adjugate) i j‖ ≤ D := by
    obtain ⟨C, hC⟩ := hG.cocompact
    have hK : IsCompact ((Metric.closedBall (0 : ℚ_[l]) C).matrix : Set (Matrix (Fin 2) (Fin 2) _)) :=
      (isCompact_closedBall _ _).matrix
    obtain ⟨D, hD⟩ := (hK.prod hS).exists_bound_of_continuousOn
      (((continuous_fst.mul continuous_snd).mul continuous_fst.matrix_adjugate).matrix_elem
        i j).continuousOn
    refine ⟨D, fun χ hχ => ?_⟩
    obtain ⟨x, hx, hxC⟩ := hC χ hχ
    refine le_of_eq_of_le (congrArg (fun m : Matrix _ _ ℚ_[l] => ‖m i j‖) ?_) (hD ((toPadic l χ * x.1).1, _)
      ⟨fun i j => mem_closedBall_zero_iff.2 (hxC i j), h _ (inv_mem hx)⟩)
    have hc (m : Matrix (Fin 2) (Fin 2) ℚ_[l]) : x.1.1 * (x.1.1.adjugate * m) = m := by
      simp [← mul_assoc, mul_adjugate]
    simp only [Pi.mul_apply, Prod.fst_inv, inv_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, adjugate_mul_distrib, mul_assoc, hc]
  choose D hD using hbound
  choose χ hχ hχ' using exists_upper (l := l)
  have h₁ : a 1 0 = 0 := eq_zero_of_bounded (u := a 0 0) fun n => by
    simpa [hχ', mul_apply, adjugate_fin_two] using hD 0 0 _ (hχ n)
  have h₂ : a 0 1 = 0 := eq_zero_of_bounded (u := a 1 1) fun n => by
    simpa [hχ', mul_apply, adjugate_fin_two, add_comm] using hD 1 1 (χ n).transpose fun a b => hχ n b a
  have h₃ : a 1 1 - a 0 0 = 0 := eq_zero_of_bounded (u := 0) (C := D 0 1) fun n => by
    convert hD 0 1 _ (hχ n) using 2
    simp [hχ', mul_apply, adjugate_fin_two, h₁, h₂]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two, h₁, h₂, sub_eq_zero.1 h₃]

theorem not_forall_mem {S : Set (Matrix (Fin 2) (Fin 2) ℚ_[l])} (hS : IsCompact S) :
    ¬∀ x ∈ G, x.1.1 ∈ S := fun h => by
  simpa using congrFun₂ (eq_smul_one_of_conj_mem hG (a := !![0, 1; 0, 0])
    (hS.image (f := fun m => m * !![0, 1; 0, 0] * m.adjugate) (by fun_prop))
    fun x hx => ⟨_, h x hx, rfl⟩) 0 1

theorem exists_conj {a : SL(2, ℚ_[l]) × SL(2, ℂ_[q])} (haG : a ∈ G) (ha : a.1.1 ≠ (a.1.1.trace / 2) • 1) :
    ∃ x ∈ G, commutatorParam a.1.1 (x.1 * a.1 * x.1⁻¹).1 ≠ 0 := by
  by_contra! h
  refine ha (eq_smul_one_of_conj_mem hG (Set.toFinite {a.1.1, (a.1⁻¹).1}).isCompact fun x hx => ?_)
  have hb : x * a * x⁻¹ ∈ G := mul_mem (mul_mem hx haG) (inv_mem hx)
  rcases mul_eq_zero.1 ((commutatorParam_conj a.1 x.1).symm.trans (h x hx)) with h | h
  · have h' : x.1 * a.1 * x.1⁻¹ * a.1⁻¹ = 1 := eq_one_of_trace_eq_two hG (mul_mem hb (inv_mem haG))
      ((trace_commutator x.1 a.1).trans (by rw [commutatorParam_comm, h, zero_add]))
    exact .inl (congrArg (fun m : SL(2, ℚ_[l]) => m.1) (mul_inv_eq_one.1 h'))
  · have h' : a.1 * (x.1 * a.1 * x.1⁻¹) = 1 := eq_one_of_trace_eq_two hG (mul_mem haG hb)
      ((trace_mul_conj a.1 x.1).trans (by linear_combination -h))
    exact .inr (congrArg (fun m : SL(2, ℚ_[l]) => m.1) (eq_inv_of_mul_eq_one_right h'))

theorem exists_isHyperbolic : ∃ a ∈ G, IsHyperbolic a.1 := by
  by_contra! h
  replace h (x) (hx : x ∈ G) : x.1.1.trace ∈ Metric.closedBall (0 : ℚ_[l]) 1 :=
    mem_closedBall_zero_iff.2 (not_lt.1 (h x hx))
  have hB := isCompact_closedBall (0 : ℚ_[l]) 1
  refine not_forall_mem hG (hB.image (f := fun t => (t / 2) • 1) (by fun_prop))
    fun a haG => ⟨_, h a haG, ?_⟩
  by_contra ha
  obtain ⟨b, hbG, hb⟩ : ∃ b ∈ G, commutatorParam a.1.1 b.1.1 ≠ 0 := by
    obtain ⟨x, hx, hax⟩ := exists_conj hG haG (Ne.symm ha)
    exact ⟨_, mul_mem (mul_mem hx haG) (inv_mem hx), hax⟩
  set A := a.1.1
  set B := b.1.1
  refine not_forall_mem hG ((hB.prod (hB.prod (hB.prod hB))).image
    (f := fun t : ℚ_[l] × ℚ_[l] × ℚ_[l] × ℚ_[l] => (2 * commutatorParam A B)⁻¹ •
      ((commutatorParam A B * t.1) • 1 +
      (2 * t.2.1 - t.1 * A.trace) • ⁅B, A * B⁆ + (2 * t.2.2.1 - t.1 * B.trace) • ⁅A * B, A⁆ +
      (2 * t.2.2.2 - t.1 * (A * B).trace) • ⁅A, B⁆)) (by fun_prop)) fun x hx => ?_
  refine ⟨(x.1.1.trace, (x.1.1 * A).trace, (x.1.1 * B).trace, (x.1.1 * (A * B)).trace),
    ⟨h x hx, h (x * a) (mul_mem hx haG), h (x * b) (mul_mem hx hbG),
      h (x * (a * b)) (mul_mem hx (mul_mem haG hbG))⟩, ?_⟩
  dsimp only
  rw [← smul_eq_of_traces, inv_smul_smul₀ (mul_ne_zero two_ne_zero hb)]

theorem isNonelementary : IsNonelementary (MonoidHom.fst _ _) G := by
  obtain ⟨a, haG, ha⟩ := exists_isHyperbolic hG
  obtain ⟨x, hx, hax⟩ := exists_conj hG haG fun h => not_isHyperbolic (by
    have hdet : (a.1.1.trace / 2) ^ 2 = 1 := by simpa [-sq_eq_one_iff] using (congrArg det h).symm
    refine (sq_eq_one_iff.1 hdet).imp ?_ ?_ <;>
      exact fun h' => Subtype.ext (h.trans (by simp [h']))) ha
  exact ⟨a, haG, _, mul_mem (mul_mem hx haG) (inv_mem hx), ha, ha.conj x.1, hax⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Density
