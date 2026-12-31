import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.BoundedSeriesOnDisc
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part09

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem coeff_smul_rescale_exp (a b : ℂ_[p]) (d : ℕ) : coeff d (a • rescale b (exp ℂ_[p])) = a * b ^ d / d.factorial := by simp [div_eq_mul_inv, mul_assoc]
theorem le_four {Γ : Type} [CommGroup Γ] [Finite Γ] (f : Γ → ℂ_[p]) : ∃ c : (Γ →* ℂ_[p]ˣ) →₀ ℂ_[p], ∀ t, (c.sum fun σ a => a * σ t) = f t := by
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite (Γ →* ℂ_[p]ˣ)
  have : NeZero ((Monoid.exponent Γ : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have := ((linearIndependent_monoidHom Γ ℂ_[p]).comp (fun σ : Γ →* ℂ_[p]ˣ => (Units.coeHom _).comp σ) fun a b e => MonoidHom.ext fun t => Units.ext (DFunLike.congr_fun e t)).span_eq_top_of_card_eq_finrank'
    (by simpa using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Γ ℂ_[p])
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (this.ge (trivial : f ∈ ⊤))
  exact ⟨c, fun t => by simpa [Finsupp.sum, Finset.sum_apply] using congrFun e t⟩
section
variable {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I] {z : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis z χ)
  {x : V → ℂ_[p]} (cx : Continuous x) (hx : ∀ a b, x (a * b) = x a + x b) {ψ s : V →* ℂ_[p]} (hψ : ψ ∈ FiniteOrderCharacters₂ p V)
include u hψ
omit [IsTopologicalGroup V] [Fintype I] in
theorem le_ord (hs : s ∈ FiniteOrderCharacters₂ p V) : ∃ n, ψ ^ p ^ n = 1 ∧ s ^ p ^ n = 1 := by
  obtain ⟨n, e⟩ := u.2.2.1 (ψ.ker ⊓ s.ker) ((hψ {1}).inter (hs {1})) inferInstance
  have := fun t => e ▸ (ψ.ker ⊓ s.ker).pow_index_mem t
  exact ⟨n, MonoidHom.ext fun t => (map_pow ..).symm.trans (this t).1, MonoidHom.ext fun t => (map_pow ..).symm.trans (this t).2⟩
include cx hx
omit [IsTopologicalGroup V] in
theorem le_ev : ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]⟦X⟧, Continuous ev ∧ ∀ t, ev (χ t) = ψ t • rescale (x t) (exp ℂ_[p]) := by
  obtain ⟨n, e, -⟩ := le_ord u hψ hψ
  have k t : ‖ψ t - 1‖ < 1 := norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (DFunLike.congr_fun e t)
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => ‖x (z i)‖).bddAbove
  obtain ⟨τ, l⟩ := NormedField.exists_lt_norm ℂ_[p] (max M 0)
  have t0 : 0 < ‖τ‖ := (le_max_right _ _).trans_lt l
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  obtain ⟨ev, c, q, -⟩ := exists_substitution_norm_coeff_le_one (J := Unit) (fun i => ψ (z i) • rescale (x (z i) / τ * p) (exp ℂ_[p]) - 1) (fun i d => by
    rw [← coeff_def rfl, map_sub, coeff_smul_rescale_exp, mul_pow, mul_div_assoc, mul_div_assoc, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [coeff_one]; split_ifs <;> simp))
    rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one (k _), one_mul, norm_mul, norm_pow, norm_div]
    exact mul_le_one₀ (pow_le_one₀ (by positivity) ((div_le_one t0).2 ((hM ⟨i, rfl⟩).trans ((le_max_left _ _).trans l.le)))) (norm_nonneg _) (SurfaceGroupOuterActions.K.norm_prime_pow_div_factorial_le_one₂ _)) fun i => by
    change ‖constantCoeff _‖ < 1
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_smul_rescale_exp]
    simpa using k _
  have x1 : x 1 = 0 := by simpa using hx 1 1
  let Ψ : V →* ℂ_[p]⟦X⟧ := ⟨⟨fun t => ψ t • rescale (x t) (exp ℂ_[p]), by simp [x1]⟩, fun a b => by simp only [hx, map_mul, ← exp_mul_exp_eq_exp_add, smul_mul_smul_comm]⟩
  have cΨ : Continuous Ψ := continuous_iff_continuousAt.2 fun y => powerSeries_tendsto_of_tendsto_coeff fun d => by
    simp only [Ψ, MonoidHom.coe_mk, OneHom.coe_mk, coeff_smul_rescale_exp]
    exact (((IsLocallyConstant.continuous hψ).mul (cx.pow d)).div_const _).continuousAt
  have c' : Continuous ((rescale (τ / p)).comp ev) := continuous_iff_continuousAt.2 fun y => powerSeries_tendsto_of_tendsto_coeff fun d => by
    simp only [RingHom.comp_apply, coeff_rescale]
    exact (((le_cc d).comp c).const_mul _).continuousAt
  refine ⟨_, c', mem_closed_subgroup_of_generators_mem₄ u ((((rescale (τ / p)).comp ev).toMonoidHom.comp χ).eqLocus Ψ) (isClosed_eq (c'.comp u.2.2.2.1) cΨ) fun i => ?_⟩
  change rescale _ (ev (χ _)) = ψ _ • rescale _ _
  rw [u.2.2.2.2.1, map_add, q, map_one, add_sub_cancel, smul_eq_C_mul, smul_eq_C_mul, map_mul, rescale_rescale]
  congr 1
  · ext d; simp +contextual [coeff_C]
  · rw [mul_assoc, mul_div_cancel₀ _ p0, div_mul_cancel₀ _ (norm_pos_iff.1 t0)]
theorem le_den {F} (h : ∀ s ∈ FiniteOrderCharacters₂ p V, (∀ t, x t = 0 → s t = 1) → ∀ e : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous e → e.toMonoidHom.comp χ = ψ * s → e F = 0)
    {ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]⟦X⟧} (c : Continuous ev) (q : ∀ t, ev (χ t) = ψ t • rescale (x t) (exp ℂ_[p])) : ev F = 0 := by
  have := u.1
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter u
  obtain ⟨n, e, -⟩ := le_ord u hψ hψ
  refine PowerSeries.ext fun d => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)
  obtain ⟨δ, δ0, w⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_range cx).uniformContinuousOn_of_continuous (f := fun a : ℂ_[p] => a ^ d / d.factorial) (by fun_prop)) ε ε0
  let B := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] δ0
  let π : V →* Multiplicative (ℂ_[p] ⧸ B.toAddSubgroup) := .mk' (fun t => .ofAdd (x t)) fun a b => by rw [hx]; rfl
  have := QuotientAddGroup.discreteTopology (N := B.toAddSubgroup) B.isOpen
  have lc : IsLocallyConstant π.rangeRestrict := .desc _ Subtype.val ((IsLocallyConstant.iff_continuous fun t => (x t : ℂ_[p] ⧸ B.toAddSubgroup)).2 (QuotientAddGroup.continuous_mk.comp cx)) Subtype.val_injective
  have : Finite π.range := Set.finite_univ_iff.1 (π.rangeRestrict_surjective.range_eq ▸ lc.range_finite)
  choose r hr using π.rangeRestrict_surjective
  obtain ⟨a, ha⟩ := le_four (p := p) fun γ : π.range => x (r γ) ^ d / d.factorial
  let S (σ : π.range →* ℂ_[p]ˣ) := ((Units.coeHom _).comp σ).comp π.rangeRestrict
  have s1 σ : S σ ∈ FiniteOrderCharacters₂ p V := lc.comp ((Units.coeHom _).comp σ)
  replace k := fun σ => k (ψ * S σ) (IsLocallyConstant.mul hψ (s1 σ)).continuous
  let Λ : MvPowerSeries I ℤ_[p] →+ ℂ_[p] := .mk' (fun f => coeff d (ev f) - ∑ σ ∈ a.support, a σ * E (ψ * S σ) f) fun f g => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
  have : Λ F ∈ (IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] ε0).toAddSubgroup := (denseRange_linearCombination_character u).induction_on (p := fun f => Λ f ∈ _) F
    (Metric.isClosed_closedBall.preimage (((le_cc d).comp c).sub (continuous_finsetSum _ fun σ _ => (k σ).1.const_mul _))) fun b => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun t _ => ?_
    rw [map_zsmul]
    refine AddSubgroup.zsmul_mem _ (mem_closedBall_zero_iff.2 ?_) _
    rw [show Λ (χ t) = ψ t * (x t ^ d / d.factorial - x (r (π.rangeRestrict t)) ^ d / d.factorial) by
      simp only [Λ, AddMonoidHom.mk'_apply, q, coeff_smul_rescale_exp, (k _).2, ← ha, Finsupp.sum, mul_sub, Finset.mul_sum, mul_div_assoc, mul_left_comm (ψ t)]; rfl,
      norm_mul, norm_eq_one_of_norm_sub_one_lt_one (norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (DFunLike.congr_fun e t)), one_mul, ← dist_eq_norm]
    refine w _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ ?_
    rw [dist_eq_norm, sub_eq_neg_add]
    exact (mem_ball_zero_iff.1 (QuotientAddGroup.eq.1 (congrArg Subtype.val (hr (π.rangeRestrict t))))).le
  have := mem_closedBall_zero_iff.1 this
  simp only [Λ, AddMonoidHom.mk'_apply] at this
  rwa [Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ (h _ (s1 σ) (fun t o => by
    rw [MonoidHom.comp_apply, show π.rangeRestrict t = 1 from Subtype.ext (by simp [π, o]), map_one]) _ (k σ).1 (MonoidHom.ext (k σ).2)), sub_zero, ← zero_add ε] at this
omit u hψ [IsTopologicalGroup V] in
theorem leaf_translation_ring_map [CompactSpace V] (hs : s ∈ FiniteOrderCharacters₂ p V) (h : ∀ t, x t = 0 → s t = 1) {Ψ Ψ' : V →* ℂ_[p]⟦X⟧} (q : ∀ t, Ψ t = ψ t • rescale (x t) (exp ℂ_[p])) (q' : ∀ t, Ψ' t = (ψ * s) t • rescale (x t) (exp ℂ_[p])) :
    ∃ (R : ℝ) (P : Subalgebra ℂ_[p] (ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧)), (∀ v, (0, v) ∈ P → v = 0) ∧ (X, X) ∈ P ∧ (∀ t, (Ψ t, Ψ' t) ∈ P) ∧ ∀ a : V →₀ ℂ_[p]⟦X⟧, (∀ t, ∃ M, kuB R M (a t)) → (a.sum fun t g => Ψ t * g, a.sum fun t g => Ψ' t * g) ∈ P := by
  obtain ⟨δ, d0, hd⟩ := ((show IsLocallyConstant s from hs).isClopen_fiber 1).compl.isClosed.isCompact.exists_forall_le' (a := 0) cx.norm.continuousOn fun t o => norm_pos_iff.2 (mt (h t) o)
  have R0 : 0 < 2 / δ + 1 := by positivity
  let N : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧ :=
    { carrier := {a | ∃ M, kuB (2 / δ + 1) M a}
      mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, boundedOnDisc_mul R0 a b⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, boundedOnDisc_add R0 a b⟩
      algebraMap_mem' := fun a => ⟨‖a‖, fun n => by rw [PowerSeries.algebraMap_apply, coeff_C]; split_ifs with e <;> simp [e]⟩ }
  have m t : (Ψ t, Ψ' t) ∈ Algebra.adjoin N (Set.range (Ψ.prod Ψ')) := Algebra.subset_adjoin ⟨t, rfl⟩
  refine ⟨2 / δ + 1, (Algebra.adjoin N (Set.range (Ψ.prod Ψ'))).restrictScalars _, fun v o => ?_, Subalgebra.algebraMap_mem _ (⟨X, 2 / δ + 1, fun n => by rw [coeff_X]; split_ifs with e <;> simp [e, R0.le]⟩ : N), m, fun a b => ?_⟩
  · rw [Subalgebra.mem_restrictScalars, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, MonoidHom.coe_mrange, Finsupp.mem_span_range_iff_exists_finsupp] at o
    obtain ⟨a, o⟩ := o
    simp only [Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at o
    refine o.2.symm.trans (.trans (Finset.sum_congr rfl fun t _ => ?_) (boundedSeries_main (by positivity) (lt_add_one _) x s Ψ (fun t => PowerSeries.ext fun n => ?_) (fun t u o => ?_) _ (a ·) (fun t => (a t).2)
      (.trans (Finset.sum_congr rfl fun t _ => mul_comm _ _) o.1)))
    · change (a t).1 * Ψ' t = _
      rw [q, q', MonoidHom.mul_apply, mul_comm (ψ t), mul_smul, mul_comm, smul_mul_assoc]
    · rw [coeff_derivative, map_smul, q, coeff_smul_rescale_exp, coeff_smul_rescale_exp, Nat.factorial_succ, smul_eq_mul]
      push_cast
      field_simp [Nat.cast_add_one_ne_zero]
      ring
    · have : s (t * u⁻¹) = 1 := by_contra fun n => by
        have := hd _ n
        rw [← eq_sub_of_add_eq ((hx (t * u⁻¹) u).symm.trans (by simp)), mul_div_assoc', div_le_one d0] at o
        linarith
      rw [← inv_mul_cancel_right t u, map_mul, this, one_mul]
  · rw [Finsupp.sum, Finsupp.sum, prod_mk_sum]
    refine sum_mem fun t _ => ?_
    rw [← Prod.mk_mul_mk, Subalgebra.mem_restrictScalars]
    exact mul_mem (m t) (Subalgebra.algebraMap_mem _ (⟨a t, b t⟩ : N))
end
end ProPGrothendieck.VirtuallySolubleAction
