import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia

namespace AbsoluteGrothendieck.TM.HolonomyTower.End
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.TM.HolonomyTower.Lat Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_act_sub_eq_pow_mul_hom (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (X : AbsoluteGrothendieck.TM.Ctx p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (e : ℕ) :
    ∀ᶠ τ : X.H0 in 𝓝 1, ∀ v ∈ V, X.ρ τ v ∈ V ∧ ∀ f : X.F → ℂ_[p], ContinuousOn f V →
      (∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y) → ∃ v' ∈ V, f (X.ρ τ v) - f v = (p : ℂ_[p]) ^ e * f v' := by
  obtain ⟨M, hM⟩ := (hE X).1 V hV
  have hab : ContinuousOn M.ab V := continuousOn_pi.mpr fun i => hM ▸ (M.pair.2.2.1 i).1
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(e : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hO : IsOpen ((V : Set X.F) ∩ M.ab ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(e : ℤ)))) :=
    hab.isOpen_inter_preimage hV Metric.isOpen_ball
  have hc : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 * q.2⁻¹ :=
    (show Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 from X.hyp.2.2.2.2.1).mul continuous_snd.inv
  have h1 : ∀ᶠ τ : X.H0 in 𝓝 1, ∀ v ∈ (Set.univ : Set X.F),
      X.ρ τ v * v⁻¹ ∈ (V : Set X.F) ∩ M.ab ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(e : ℤ))) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun v _ => (hO.preimage hc).mem_nhds ?_
    have h0 : M.ab 1 = 0 := funext fun i => by
      have := (M.pair.2.2.1 i).2 1 M.V.one_mem 1 M.V.one_mem
      simpa using this
    simp [h0, (Fact.out : p.Prime).pos]
  refine h1.mono fun τ hτ v hv => ?_
  obtain ⟨h2, h3⟩ := hτ v trivial
  refine ⟨by simpa using V.mul_mem h2 hv, fun f hf ha => ?_⟩
  obtain ⟨c, hc'⟩ := lt_ev_ex M hE hM f hf ha
  have h4 : ∀ i, ∃ a : ℤ_[p], M.ab (X.ρ τ v * v⁻¹) i = (p : ℤ_[p]) ^ e * a := fun i => by
    have h5 : ‖M.ab (X.ρ τ v * v⁻¹) i‖ ≤ (p : ℝ) ^ (-(e : ℤ)) :=
      (norm_le_pi_norm _ i).trans (mem_ball_zero_iff.mp h3).le
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp h5)
  choose a ha' using h4
  obtain ⟨v', hv', hva⟩ := M.pair.2.2.2.1 a
  rw [hM] at hv'
  refine ⟨v', hv', ?_⟩
  have h6 := ha _ h2 v hv
  rw [inv_mul_cancel_right] at h6
  rw [h6, add_sub_cancel_right, ← hc' _ h2, ← hc' _ hv', hva]
  simp only [form, ha', map_mul, map_pow, map_natCast, Finset.mul_sum, mul_assoc]

theorem notFiniteExponentAction_holds₂ : NotFiniteExponentAction p := by
  intro hE X T K hK hfix
  have hp := (Fact.out : p.Prime)
  have hV : IsOpen (T.V : Set X.F) := T.opn 0
  have hK0 : 0 < ‖(K : ℂ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
    have : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
    rw [this]; exact Padic.norm_p_lt_one
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hK0 hp1
  obtain ⟨H', h1, h2, h3⟩ := T.H_open
  obtain ⟨H, hH, hH0, hHs⟩ := lt_nhds X ((exists_act_sub_eq_pow_mul_hom hE X T.V hV e).and (lt_ev X h1))
  have hzc : ContinuousOn T.ζ T.V := continuousOn_iff_continuous_domRestrict.2 T.hom.1
  have hza : ∀ x ∈ T.V, ∀ y ∈ T.V, T.ζ (x * y) = T.ζ x + T.ζ y := fun x hx y hy => T.hom.2 ⟨x, hx⟩ ⟨y, hy⟩
  have key : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ T.V, T.ζ (X.ρ τ v) = T.ζ v := by
    intro τ hτ
    have hk : ∀ v ∈ T.V, X.ρ τ v ∈ T.V := fun v hv => ((hHs τ hτ).1 v hv).1
    let f : X.F → ℂ_[p] := fun v => T.ζ (X.ρ τ v) - T.ζ v
    have hf : ContinuousOn f T.V := (hzc.comp (lt_rho_cont X τ).continuousOn hk).sub hzc
    have hfa : ∀ x ∈ T.V, ∀ y ∈ T.V, f (x * y) = f x + f y := fun x hx y hy => by
      simp only [f, map_mul, hza _ (hk x hx) _ (hk y hy), hza x hx y hy]; ring
    obtain ⟨v0, hv0, hmax⟩ := (T.V.isClosed_of_isOpen hV).isCompact.exists_isMaxOn ⟨1, T.V.one_mem⟩ hf.norm
    have hs : ∀ j : ℕ, T.ζ (X.ρ (τ ^ j) v0) - T.ζ v0 = ∑ i ∈ Finset.range j, f (X.ρ (τ ^ i) v0) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ← ih, pow_succ', map_mul]; simp [f]
    have h4 := hs K
    rw [hfix τ ((h3 τ).mpr (hHs τ hτ).2) v0 hv0, sub_self] at h4
    have h5 : (K : ℂ_[p]) * f v0 = ∑ i ∈ Finset.range K, -(f (X.ρ (τ ^ i) v0) - f v0) := by
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← h4]
      simp
    have h6 : ‖(K : ℂ_[p]) * f v0‖ ≤ ‖(p : ℂ_[p])‖ ^ e * ‖f v0‖ := by
      rw [h5]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      obtain ⟨v', hv', h7⟩ := ((hHs (τ ^ i) (by simpa using H.pow_mem hτ i)).1 v0 hv0).2 f hf hfa
      rw [norm_neg, h7, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hmax hv') (by positivity)
    have h8 : ‖f v0‖ ≤ 0 := by
      rw [norm_mul] at h6
      by_contra h9
      exact absurd h6 (not_le.mpr (mul_lt_mul_of_pos_right he (not_le.mp h9)))
    intro v hv
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hmax hv).trans h8))
  obtain ⟨v, hv, hne⟩ := T.ne
  refine hne (SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds X.hyp.1 H (-(T.b : ℤ)) _ hH (by have := T.b_pos; omega) fun σ hσ => ?_)
  rw [W71.Ex.cyclotomicCharPow_eq_chi_zpow]
  exact (T.eig ⟨σ, hH0 hσ⟩ ((h3 _).mpr (hHs _ hσ).2) v hv).symm.trans (key ⟨σ, hH0 hσ⟩ hσ v hv)

end
end AbsoluteGrothendieck.TM.HolonomyTower.End
