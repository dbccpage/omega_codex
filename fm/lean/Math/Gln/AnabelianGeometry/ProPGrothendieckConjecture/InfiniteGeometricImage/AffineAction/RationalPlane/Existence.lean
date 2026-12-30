import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.RationalForms

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.SO.F (HasGeneralizedWeight continuous_log_and_tendsto_difference_quotient log_form_isForm log_zero_form formSubmodule iterate_lg_sub_smul_comm lm)
open ProPGrothendieck.SO.P (IsWeightPlane)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {s t : MulAut Y.Q}
theorem lw_single_one (k : MulAut Y.Q) (f : Y.Q → ℂ_[p]) : lw (.single k 1) f = lg k f := by
  rw [lw, Finsupp.sum_single_index (by simp)]
  simp
theorem exists_plane_of_generalised_weight (W : Submodule ℚ_[p] (Y.Q → ℂ_[p])) (T N : Module.End ℚ_[p] W) (hT : ∀ v : W, (T v).1 = lg s v.1) (hN : ∀ v : W, (N v).1 = lg t v.1)
    (hH : ∀ v ∈ W, IsZeroExtendedHom U v) (β γ : ℚ_[p]) (e : T * N + γ • N = N * T) (u : W) (m : ℕ) (z : ((T - β • 1) ^ m) u = 0) (n0 : N u ≠ 0) (n2 : N (N u) = 0)
    (n3 : T (N u) = (β - γ) • N u) :
    ∃ a, IsWeightPlane (p := p) (.single s 1) (.single t 1) (algebraMap ℚ_[p] ℂ_[p] (β - γ)) (algebraMap ℚ_[p] ℂ_[p] β) U (N u).1 a := by
  classical
  obtain ⟨ν, hν⟩ : ∃ ν, ν = T - β • 1 := ⟨_, rfl⟩
  rw [← hν] at z
  have nn : ∀ v, N (ν v) = T (N v) - (β - γ) • N v := fun v => by
    rw [hν, LinearMap.sub_apply, map_sub, ← Module.End.mul_apply, ← e]
    simp [sub_smul]
    abel
  have nj : ∀ j : ℕ, N ((ν ^ (j + 1)) u) = 0 := fun j =>
    j.rec ((congrArg (fun A : Module.End _ W => N (A u)) (pow_one ν)).trans (by rw [nn, n3, sub_self])) fun j q => by
      rw [pow_succ', Module.End.mul_apply, nn, q]
      simp
  let w := fun j : ℕ => (j.factorial : ℚ_[p])⁻¹ • (ν ^ j) u
  have co : ∀ y n, (∑ j ∈ Finset.range m, monomial j ((w j).1 y)).coeff n = (w n).1 y := fun y n => by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    exact ite_eq_left_iff.2 fun i => by simp [w, Module.End.pow_map_zero_of_le (not_lt.1 i) z]
  refine ⟨fun y => ∑ j ∈ Finset.range m, monomial j ((w j).1 y), hH _ (N u).2, fun i => n0 (Subtype.ext i), ?_, ?_,
    ⟨m, fun y => natDegree_sum_le_of_forall_le _ _ fun j i => (natDegree_monomial_le _).trans (Finset.mem_range.1 i).le⟩, fun n f i => ?_⟩
  · rw [lw_single_one, ← hT, n3, ← smul_eq_algebraMap_smul]
    rfl
  · rw [lw_single_one, ← hN, n2]
    rfl
  obtain rfl : f = (w n).1 := i.trans (funext fun y => co y n)
  refine ⟨hH _ (w n).2, ?_, ?_⟩
  · have h : N (w n) = if n = 0 then N u else 0 := by cases n <;> simp [w, nj]
    rw [lw_single_one, ← hN, h]
    split_ifs <;> rfl
  · have h : T (w n) = β • w n + ((n : ℚ_[p]) + 1) • w (n + 1) := by
      simp only [w, smul_smul ((n : ℚ_[p]) + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv,
        mul_inv_cancel_left₀ (Nat.cast_add_one_ne_zero (R := ℚ_[p]) n), pow_succ', Module.End.mul_apply, ← map_smul ν]
      simp [hν, smul_sub, smul_comm β]
    rw [lw_single_one, ← hT, h]
    funext y
    have e1 : ((β • w n + ((n : ℚ_[p]) + 1) • w (n + 1) : W) : Y.Q → ℂ_[p]) y =
        algebraMap ℚ_[p] ℂ_[p] β * (w n).1 y + ((n : ℂ_[p]) + 1) * (w (n + 1)).1 y := by
      simp [Algebra.smul_def]
    rw [e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_derivative, co, mul_comm ((w (n + 1)).1 y)]
theorem proSigmaSurfaceGroups_of_affineActionFrame (fr : AffineActionFrame) (_ : ExactWeightModInner) : RationalWeightPlane := by
  intro p _ Y τ s q u tp hs ht nq U cr l α hl n2 gw rt n0
  obtain ⟨-, -, -, F⟩ := fr p Y τ s q u tp hs ht nq
  have o := cr.1
  have cl : IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) := (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range
  have hz : zC p (q : ℤ_[p]) = algebraMap ℚ_[p] ℂ_[p] ((q : ℤ_[p]) : ℚ_[p]) := rfl
  obtain ⟨L₀, hL⟩ : ∃ L₀ : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] L₀ = lm p (zC p q) :=
    cl.mem_of_tendsto (tendsto_padic_log_difference_quotient nq) (Eventually.of_forall fun i => ⟨((p : ℚ_[p]) ^ i)⁻¹ * (((q : ℤ_[p]) : ℚ_[p]) ^ p ^ i - 1), by simp [hz]⟩)
  obtain ⟨W, T, N, hW, hT, hN⟩ := exists_rational_forms_submodule_log_stable hs ht o {y | IsRootDifference (.zpowers (τ (Multiplicative.ofAdd 1))) U y} (lm p (zC p q))
    (fun l h => (F U o l h).1) (fun l h y hy z => (F U o l h).2 y hy z)
  have := finiteDimensional_of_hasBaseFieldValues o W fun v hv => ⟨((hW v).1 hv).1, ((hW v).1 hv).2.1⟩
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 n0
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], φ (lg (τ (Multiplicative.ofAdd 1)) l y₀) ≠ 0 := by
    by_contra hc
    exact hy₀ ((Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => by_contra fun h => hc ⟨φ, h⟩)
  have hn := log_form_isForm ht o hl
  have P0 : functionalOnValues φ (0 : Y.Q → ℂ_[p]) = 0 := funext fun _ => by simp [functionalOnValues]
  have e1 := lg_functionalOnValues φ ht o hl
  have m0 : functionalOnValues φ l ∈ W := (hW _).2 ⟨Ho_functionalOnValues φ o hl, hasBaseFieldValues_functionalOnValues φ l, by rw [e1, lg_functionalOnValues φ ht o hn, n2, P0], fun y hy => by
    rw [e1]
    simp [functionalOnValues, rt y hy]⟩
  obtain ⟨β₀, hb⟩ : ∃ β₀ : ℚ_[p], β₀ = (α : ℚ_[p]) * L₀ := ⟨_, rfl⟩
  have hβ : algebraMap ℚ_[p] ℂ_[p] β₀ = α * lm p (zC p q) := by rw [hb, map_mul, hL, map_ratCast]
  obtain ⟨m, hm⟩ := gw
  have it : (fun f => lg s f - ((α : ℂ_[p]) * lm p (zC p q)) • f)^[m] (functionalOnValues φ (lg (τ (Multiplicative.ofAdd 1)) l)) = 0 := by
    rw [(iterate_lg_sub_smul_comm (P := IsZeroExtendedHom U) (T := functionalOnValues φ) (fun f h => (formSubmodule U).sub_mem (log_form_isForm hs o h) ((formSubmodule U).smul_mem _ h)) (fun f h => ?_) hn m).2, hm, P0]
    rw [lg_functionalOnValues φ hs o h, ← hβ]
    funext y
    show algebraMap ℚ_[p] ℂ_[p] (φ (lg s f y)) - algebraMap ℚ_[p] ℂ_[p] β₀ * algebraMap ℚ_[p] ℂ_[p] (φ (f y)) =
      algebraMap ℚ_[p] ℂ_[p] (φ (lg s f y - algebraMap ℚ_[p] ℂ_[p] β₀ * f y))
    rw [← Algebra.smul_def β₀ (f y), map_sub, map_smul, smul_eq_mul, map_sub, map_mul]
  have st : ∀ z : W, ((T - β₀ • 1) z).1 = lg s z.1 - ((α : ℂ_[p]) * lm p (zC p q)) • z.1 := fun z => by
    rw [← hβ, ← smul_eq_algebraMap_smul, ← hT]
    rfl
  have pw : ∀ n (w : W), (((T - β₀ • 1) ^ n) w).1 = (fun f => lg s f - ((α : ℂ_[p]) * lm p (zC p q)) • f)^[n] w.1 := fun n w => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Function.iterate_succ_apply', ← ih, Module.End.mul_apply, st]
  have e : T * N + L₀ • N = N * T := LinearMap.ext fun v => Subtype.ext (by
    show (T (N v)).1 + L₀ • (N v).1 = (N (T v)).1
    rw [hT, hN, hN, hT, smul_eq_algebraMap_smul, hL, ← (F U o v.1 ((hW _).1 v.2).1).1]
    abel)
  obtain ⟨u, i, z, a0, a2, a3⟩ := exists_exact_weight_bottom T N L₀ β₀ e ⟨_, m0⟩ m
    (fun h => hφ (by
      have := congrFun (congrArg Subtype.val h) y₀
      rw [hN, e1] at this
      exact (map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 this))
    (Subtype.ext (by rw [hN, hN]; exact ((hW _).1 m0).2.2.1))
    (Subtype.ext (by rw [pw, hN, e1]; exact it))
  obtain ⟨C, hC⟩ := (isCompact_range ((hW _).1 (N u).2).1.1).isBounded.exists_norm_le
  obtain ⟨e', he⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < p from by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have c0 : ((p : ℚ_[p]) ^ e') ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨a, ha⟩ := exists_plane_of_generalised_weight W T N hT hN (fun v hv => ((hW v).1 hv).1) (β₀ + L₀) L₀ e (((p : ℚ_[p]) ^ e') • u) i (by rw [map_smul, z, smul_zero])
    (by rw [map_smul]; exact smul_ne_zero c0 a0) (by rw [map_smul, map_smul, a2, smul_zero])
    (by rw [map_smul, map_smul, a3, add_sub_cancel_right, smul_comm])
  rw [add_sub_cancel_right, hβ, map_add, hβ, hL] at ha
  refine ⟨_, a, fun y => ?_, fun y hy => ?_, ha⟩
  · obtain ⟨r, hr⟩ := ((hW _).1 (N u).2).2.1 y
    have b1 : ‖r‖ ≤ C := by
      rw [← norm_algebraMap' ℂ_[p] r, hr]
      exact hC _ ⟨y, rfl⟩
    have b2 : ‖(p : ℚ_[p]) ^ e' * r‖ ≤ 1 := by
      have pp : (0 : ℝ) < (p : ℝ) ^ e' := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e'
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ pp, mul_one]
      exact b1.trans he.le
    refine ⟨⟨(p : ℚ_[p]) ^ e' * r, b2⟩, ?_⟩
    show algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ e' * r) = (N (((p : ℚ_[p]) ^ e') • u)).1 y
    rw [map_smul N, map_mul, hr]
    show _ = ((p : ℚ_[p]) ^ e') • (N u).1 y
    rw [Algebra.smul_def]
  · rw [hN]
    exact ((hW _).1 (((p : ℚ_[p]) ^ e') • u).2).2.2.2 y hy
end ProPGrothendieck.SO.A
