import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.SplittingReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.VanishingOnSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement


namespace AbsoluteGrothendieck.W80.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Th

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

theorem mem_and_ab_eq_of_tendsto_of_cong_atEveryPrime {f : Filter ℕ} [f.NeBot] {g : ℕ → X.F} {G : X.F} {l : M.B} (hg : Tendsto g f (𝓝 G))
    (h1 : ∀ n, g n ∈ M.V) (h2 : ∀ j, ∀ᶠ n in f, Cong j (M.ab (g n)) l) : G ∈ M.V ∧ M.ab G = l := by
  have hG : G ∈ M.V := (Subgroup.isClosed_of_isOpen _ M.ex.1).mem_of_tendsto hg (Eventually.of_forall h1)
  refine ⟨hG, funext fun i => ?_⟩
  have h3 : Tendsto (fun n => (⟨g n, h1 n⟩ : M.V)) f (𝓝 ⟨G, hG⟩) := tendsto_subtype_rng.mpr hg
  have h4 := ((((continuous_apply i).comp (continuous_ab_on_level_atEveryPrime M)).sub (continuous_const (y := l i))).norm.tendsto _).comp h3
  refine PadicInt.ext_of_toZModPow.mp fun j => ?_
  rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.toZModPow_eq_iff_pow_dvd_sub₂, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  refine le_of_tendsto h4 ((h2 j).mono fun n hn => ?_)
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr (hn i))

theorem commutator_mem_and_ab_eq_zero₅_atEveryPrime {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    a * b * a⁻¹ * b⁻¹ ∈ M.V ∧ M.ab (a * b * a⁻¹ * b⁻¹) = 0 := by
  have h1 := M.V.mul_mem ha hb
  have h2 := M.V.mul_mem h1 (M.V.inv_mem ha)
  refine ⟨M.V.mul_mem h2 (M.V.inv_mem hb), ?_⟩
  rw [level_ab_mul_eq_add_atEveryPrime M h2 (M.V.inv_mem hb), level_ab_mul_eq_add_atEveryPrime M h1 (M.V.inv_mem ha), level_ab_mul_eq_add_atEveryPrime M ha hb, level_ab_inv_eq_neg_atEveryPrime M ha, level_ab_inv_eq_neg_atEveryPrime M hb]
  abel

theorem i_main_atEveryPrime (p : ℕ) [Fact p.Prime] : UnramifiedNormReduction₂AtEveryPrime p := by
  intro hEx hS X M z hF hL l1 l2 a hl ha
  by_contra hn
  push Not at hn
  choose k hk M' hF' hV g1 h1 g2 h2 v hv c1 c2 cv he using hn
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨⟨G1, G2, W⟩, -, hlim⟩ := (isCompact_univ (X := X.F × X.F × X.F)).ultrafilter_le_nhds
    (U.map fun n => (g1 n, g2 n, v n)) (by simp)
  have hlim' : Tendsto (fun n => (g1 n, g2 n, v n)) U (𝓝 (G1, G2, W)) := hlim
  have t1 : Tendsto g1 U (𝓝 G1) := (continuous_fst.tendsto _).comp hlim'
  have t2 : Tendsto g2 U (𝓝 G2) := (continuous_snd.fst.tendsto _).comp hlim'
  have t3 : Tendsto v U (𝓝 W) := (continuous_snd.snd.tendsto _).comp hlim'
  have hc : ∀ {u : ℕ → M.B} {l : M.B}, (∀ n, Cong (k n) (u n) l) → ∀ j, ∀ᶠ n in (U : Filter ℕ), Cong j (u n) l :=
    fun h j => hU ((eventually_ge_atTop j).mono fun n hn i => (pow_dvd_pow _ (hn.trans (hk n))).trans (h n i))
  obtain ⟨a1, b1⟩ := mem_and_ab_eq_of_tendsto_of_cong_atEveryPrime M t1 h1 (hc c1)
  obtain ⟨a2, b2⟩ := mem_and_ab_eq_of_tendsto_of_cong_atEveryPrime M t2 h2 (hc c2)
  obtain ⟨a3, b3⟩ := mem_and_ab_eq_of_tendsto_of_cong_atEveryPrime M t3 hv (hc cv)
  obtain ⟨a4, b4⟩ := commutator_mem_and_ab_eq_zero₅_atEveryPrime M a1 a2
  set C := G1 * G2 * G1⁻¹ * G2⁻¹ with hC
  obtain ⟨a5, b5⟩ := commutator_mem_and_ab_eq_zero₅_atEveryPrime M a3 a4
  have tc : Tendsto (fun n => g1 n * g2 n * (g1 n)⁻¹ * (g2 n)⁻¹) U (𝓝 C) := ((t1.mul t2).mul t1.inv).mul t2.inv
  have ty := ((t3.mul tc).mul t3.inv).mul tc.inv
  have key : ∀ (j : ℕ) (V' : Subgroup X.F), M.IsModPowerKernel j V' →
      ∃ hy : W * C * W⁻¹ * C⁻¹ ∈ V', ∀ φ ∈ HomsOfWeight₂ p X.ρ V' 1, φ ⟨_, hy⟩ = 0 := by
    intro j V' hV'
    refine ⟨(hV' _).mpr ⟨a5, fun i => by simp [b5]⟩, fun φ hφ => ?_⟩
    obtain ⟨H, -, -, hφc, -⟩ := id hφ
    have hcl : IsClosed (Subtype.val '' {x : V' | φ x = 0}) :=
      (Subgroup.isClosed_of_isOpen _ (isOpen_of_isModPowerKernel_atEveryPrime M hV')).isClosedMap_subtype_val _
        (isClosed_eq hφc.1 continuous_const)
    obtain ⟨u, hu, e⟩ := hcl.mem_of_tendsto ty (hU ((eventually_ge_atTop j).mono fun n hn => by
      have hle : (M' n).V ≤ V' := fun x hx => (hV' x).mpr
        ⟨((hV n x).mp hx).1, fun i => (pow_dvd_pow _ (hn.trans (hk n))).trans (((hV n x).mp hx).2 i)⟩
      obtain ⟨d1, d2⟩ := commutator_mem_and_ab_eq_zero₅_atEveryPrime M (h1 n) (h2 n)
      obtain ⟨d3, d4⟩ := commutator_mem_and_ab_eq_zero₅_atEveryPrime M (hv n) d1
      have m1 := (hV n _).mpr ⟨d1, fun i => by simp [d2]⟩
      have m3 := (hV n _).mpr ⟨d3, fun i => by rw [d4]; simp⟩
      have m2 := (M' n).V.mul_mem m3 m1
      rw [inv_mul_cancel_right] at m2
      refine ⟨⟨_, hle m3⟩, ?_, rfl⟩
      refine (hF' n ⟨_, m3⟩).mp ?_ _ (th_res_atEveryPrime hle hφ)
      show (M' n).ab _ = 0
      rw [level_ab_mul_eq_add_atEveryPrime _ m2 ((M' n).V.inv_mem m1), level_ab_inv_eq_neg_atEveryPrime _ m1, he n, add_neg_cancel]))
    rw [← hu]
    exact congrArg φ (Subtype.ext e.symm)
  have hD := D_eq_zero_of_homs_vanish_on_modPowerKernels_atEveryPrime M hEx fun j V' hV' => ⟨(key j V' hV').1, hS X M z hF hL _ key j V' hV'⟩
  refine D_commutator_ne_zero_of_linearIndependent_atEveryPrime M z a1 a2 (b1.symm ▸ b2.symm ▸ hl) (funext fun r => ?_)
  have e1 := twisted_cocycle_D_mul_atEveryPrime M a5 (M.V.mul_mem a4 a3) r
  rw [show W * C * W⁻¹ * C⁻¹ * (C * W) = W * C by group, hD, b5, binomialMonomial_zero, twisted_cocycle_D_mul_atEveryPrime M a3 a4, twisted_cocycle_D_mul_atEveryPrime M a4 a3, b4,
    binomialMonomial_zero, b3] at e1
  have e2 : (th p a - 1) * M.D C r = 0 := by
    simp only [Pi.zero_apply] at e1
    linear_combination e1
  exact (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr (th_ne_one_of_ne_zero_atEveryPrime M z ha))

end

end AbsoluteGrothendieck.W80.I
