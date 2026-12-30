import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.TowerLevels₃
theorem hyperbolicCurveCriterion_of_levelsAreCurves (lv : K.LevelsAreCurves₂) (nb : FirstHyperbolicReductionStatement) : HyperbolicCurveCriterion := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 x kp rf
  refine ⟨fun g => Nat.infinite_setOfPred_prime.mono (nb l K κ P E 𝓘 j π l2 x kp g), fun s => ?_⟩
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let ι := (IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl l).toRingHom
  obtain ⟨L, _, m⟩ := exists_finiteDimensional_padic_field_containing (K := K) ι
  have sp : IsSubPadic l K := ⟨L, _, _, IntermediateField.fg_of_noetherian _, ⟨(ι.comp (algebraMap K κ)).codRestrict L m⟩⟩
  obtain ⟨c, hc, -⟩ := k_act x
  have V := lv l K κ P E 𝓘 j π l2 x kp rf s c hc
  have ex : IsGaloisExtensionBy j π c := ⟨x.1, x.2.1, x.2.2.1, by rw [MonoidHom.range_eq_top.2 x.2.2.2.1]; exact isOpen_univ, x.2.2.2.2, hc⟩
  obtain ⟨k, κ₀, _, _, _, _, ⟨i⟩, h⟩ := rf
  have := IsAlgClosure.isAlgClosed k (K := κ₀)
  have := i.charZero
  obtain ⟨-, k₁, _, _, _, T₀, i, ty, rfl⟩ := exists_tower_placeStabilizers_eq curveTower_F0 l2 (Set.mem_univ _) ⟨i⟩ h
  obtain ⟨T, Φ, a, b, u, d⟩ := levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM l κ P l2 ⟨ι⟩ K E j π c sp ex _ k₁ T₀ i ty
    (fun e y o => let ⟨_, a, b⟩ := kp e y o; x.2.1 (b.trans (hc e y).symm) ▸ a) fun v _ => V v
  exact b ▸ curveTower_FN curveTower_F0 l κ P l2 ⟨ι⟩ K E j π c sp ex x.2.2.2.1 _ T Φ a u d
theorem criterionForOneRelatorGroup_of_hyperbolicCriterion (ra : SecondHyperbolicReductionStatement) (cb : HyperbolicCurveCriterion) : CriterionForOneRelatorGroup := fun l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 x kp g n a b y h pre e => cb l K κ P E 𝓘 j π l2 x kp (e ▸ ra l K κ P E 𝓘 j π l2 x kp g n a b y h pre)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
