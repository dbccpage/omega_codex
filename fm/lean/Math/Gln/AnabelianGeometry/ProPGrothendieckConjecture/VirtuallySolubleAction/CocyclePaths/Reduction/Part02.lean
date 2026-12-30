import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepCharacter

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology
theorem DO_of_TV (tv : TrivialStepCharacterConstant) : NoCommonConstituentGeneralPairs := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 _ _ _ a2
  classical
  obtain ⟨O, d, cr, H⟩ := ev_and₂ a2 (tv p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 U le_rfl h9.1)
  refine ⟨O ⊓ U, d, cr_inf₂ cr h9, fun O' l' d' o cr' => ?_⟩
  obtain ⟨t1, t2⟩ := H O' (l'.trans inf_le_left) d' o cr'
  obtain ⟨k1, -, k2⟩ := (deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 U le_rfl h9.1).2 O' (l'.trans inf_le_right) cr'
  obtain ⟨r, e, hr⟩ := k2 _ ((dr_le_self d').trans k1)
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h9.1
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U h9.1 h9.1
  obtain ⟨-, z1, z2⟩ := sectionsFoxVectorsFibres_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ U u f1 (uc p U) ⟨id, 1, continuous_id, IsLocallyConstant.const _, fun _ _ => (mul_one _).symm⟩
  have := f1.1
  choose α _ hα using z1
  obtain ⟨J, hJ⟩ : ∃ J : _ → Matrix _ _ (Br p U), ∀ Ψ : ContinuousCharacterPoint p U, ulH r x J (vl Ψ) Ψ.1 := ⟨fun k => .of fun i => α (r k (x i)), fun Ψ => ⟨Ψ.2, fun k => (hr k).2.2 _ Ψ.2, fun c m =>
    ⟨fun o => funext fun y => by simp [hα y Ψ c m, show ∀ i, c (x i) = 0 from congrFun o], fun k => ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (hr k).1, fun s t => by
      simp only [Function.comp_apply, map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, (hr k).2.2 _ Ψ.2]⟩, funext fun i => (hα _ Ψ c m).symm⟩⟩⟩⟩
  obtain ⟨Φ, ⟨ψ₀, -, a1⟩, a2, a3⟩ := exists_kills_and_hasFixedVectorOnSteps_family J (map_trivial_point_eq_one hJ fun w => ((z2 ⟨1, continuous_const⟩ 1 rfl).2.2 w).1 (by simp [SurfaceGroupOuterActions.mu])) .univ ⟨⟨1, continuous_const⟩, trivial⟩
  have c1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const _
  have o3 : pointMapCondition fun Ψ : Pt p (U × U) => Ψ.comp (.inl U U) := ⟨fun y => (y, 1), 1, c1, by fun_prop, by simp⟩
  have o4 : pointMapCondition fun Ψ : Pt p (U × U) => Ψ.comp (.inr U U) := ⟨fun y => (1, y), 1, c1, by fun_prop, by simp⟩
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f2
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f1
  obtain ⟨φ, m, ⟨ψ, -, c, n⟩, t⟩ := Th_and_of_isDomain t1 t2
  have t' : HoldsOffThinSet fun Ψ : Pt p (U × U) => φ (Ψ.comp (.inl U U)) ≠ 0 := ⟨_, (boundedRingNoetherianFactorial_holds p _ f2).2.2.2.2.2 U (fun y => (y, 1)) (·.comp (.inl U U)) 1 c1 (by fun_prop) (by simp) φ m,
    ⟨ψ.coprod 1, trivial, (c.comp continuous_fst).mul continuous_const, by simpa using n⟩, fun _ _ _ => id⟩
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (a2 _ _ _ (ψ₀.1.coprod 1) f2 o3 o4 ((ψ₀.2.comp continuous_fst).mul continuous_const) (by simpa using a1)) t') fun Ψ _ c ⟨s1, s2⟩ => ?_
  rintro _ _ rfl rfl
  have c2 : Continuous (Ψ.comp (.inl U U)) := c.comp (.prodMk_left 1)
  have c3 : Continuous (Ψ.comp (.inr U U)) := c.comp (.prodMk_right 1)
  obtain ⟨v1, v2⟩ := t _ trivial c2 s2
  exact ⟨e ▸ dj_range_of_exists_linearCombination (hJ ⟨_, c2⟩) (hJ ⟨_, c3⟩) (a3 ⟨_, c2⟩ trivial ⟨_, c3⟩ s1), fun S' S s y => not_r2_of_kw U (v2 S' S s y) (v1 S' S s.2.1.2.1 s)⟩
end ProPGrothendieck.VirtuallySolubleAction
