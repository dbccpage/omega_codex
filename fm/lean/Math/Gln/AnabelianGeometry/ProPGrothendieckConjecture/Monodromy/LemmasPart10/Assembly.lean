import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart10.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart08.Assembly

namespace ProPGrothendieck.MonodromyTensorLemmas.X
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.TowerLevels₃
theorem x_z {C V Γ : Type} [Field C] [AddCommGroup V] [Module C V] : ∃ ρ : Γ → Module.End C V, ∀ e, (0 : Γ → C) e = (ρ e).trace C V := ⟨0, by simp⟩
theorem monodromyClauseRelation_of_gm : K.ForallExtensionPreservingSubgroupUnion fun l _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π → ∀ (p : ℕ) [Fact p.Prime], MonodromyClauseRelation (fun v _ _ f _ => v ∧ f) p 𝓘 j π := by
  rintro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 x kp gm p _ U _ _ H η ϖ rfl rfl h3 h4 h5
  obtain ⟨N, Δ, _, H', ϖ', η', a1, a2, a3, a4, a5⟩ := exists_marked_layer_conj_representation (p := p) x kp (U.comap j x.1)
  obtain ⟨F, _, _, _, Y, ρ, ⟨σ, a, m1, m2⟩, t⟩ := MonodromyTensorLemmas.U.u_n0 l K κ P E 𝓘 j π l2 x kp gm p _ N Δ H' ϖ' η' a1 a2 a3 a4 a5
  obtain rfl : H = H' := SetLike.coe_injective (h3.trans a3.symm)
  obtain ⟨α, hα, -⟩ := k_act x
  have le : U.toSubgroup ≤ N := fun e m => (a1 e).2 fun y => ⟨⟨α e y, show j _ ∈ U from hα .. ▸ mul_mem (mul_mem m y.2) (inv_mem m)⟩, hα ..⟩
  have s := π.subgroupMap_surjective U.toSubgroup
  obtain ⟨φ, hφ⟩ : ∃ φ : _ →* N ⧸ Δ, ∀ e, φ (π.subgroupMap _ e) = (⟨e, le e.2⟩ : N) := ⟨(π.subgroupMap _).liftOfSurjective s ⟨(QuotientGroup.mk' Δ).comp (Subgroup.inclusion le), fun e o => (QuotientGroup.eq_one_iff _).2 ((a2 _).2
    ((x.2.2.2.2.le (congrArg Subtype.val o)).elim fun y w => ⟨⟨y, show j y ∈ U from w ▸ e.2⟩, w⟩))⟩, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have k : Continuous (π.subgroupMap U.toSubgroup) := (x.2.2.1.comp continuous_subtype_val).subtype_mk _
  have c : Continuous φ := (k.isClosedMap.isQuotientMap k s).continuous_iff.2 ((QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)).congr fun e => (hφ e).symm)
  refine ⟨fun e => (ρ (φ e)).trace _ _, .univ, s.forall.2 fun e _ => .trans (congrArg _ (LinearMap.ext fun l => Subtype.ext (funext fun y => ((a1 _).1 (le (inv_mem e.2)) y).elim fun z w => ?_))) (t _),
    ⟨1, one_ne_zero, 0, ⟨F, _, _, ‹_›, 0, Fin.elim0, x_z.imp fun _ o => ⟨⟨1, 1, (·.elim0), fun _ => (·.elim0)⟩, o⟩⟩, F, _, _, ‹_›, 1, _, ρ ∘ φ, ⟨σ.comp φ, a ∘ φ, fun i => ⟨(m1 i).1, fun z o => ⟨((m1 i).2 z o).1.preimage c, fun e e' =>
      (congrArg (a · i z) (map_mul φ e' e)).trans (((m1 i).2 z o).2 _ _)⟩⟩, s.forall.2 fun e => (show ϖ' (φ _) = ϖ _ from (congrArg ϖ' (hφ e)).trans ((a4 _).trans (h4 (π.subgroupMap _ e)).symm)) ▸ m2 _⟩, fun e => (add_zero _).trans (one_nsmul _)⟩, 1, one_ne_zero, fun _ _ _ _ _ _ _ => trivial⟩
  have : j y = e * j z * e.1⁻¹ := by rw [w]; group
  exact (h5 e e.2 _ l z y rfl this).trans (hφ e ▸ a5 ⟨e, le e.2⟩ l z y this).symm
theorem allHyperbolicTypesCuspUnion_of_levelsAreCurves {S} (hS : MonotoneInFirstFourClauses S) (lv : X.LevelsAreCurvesNearOneFiveClauses S) (ra : K.SecondHyperbolicReductionStatement) : AllHyperbolicTypesCuspUnion S := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 x kp g n a₀ b₀ y hg pre e₀
  have rf : IsHyperbolicCurveGroup₂ l 𝓘 := e₀ ▸ ra l K κ P E 𝓘 j π l2 x kp g n a₀ b₀ y hg pre
  clear e₀
  refine ⟨fun g => Nat.infinite_setOfPred_prime.mono fun p o => have : Fact p.Prime := ⟨o⟩; ⟨this, fun U O Γ H η ϖ a b c d e => let ⟨f, T, u, v⟩ := monodromyClauseRelation_of_gm l K κ P E 𝓘 j π l2 x kp g p U O Γ H η ϖ a b c d e; ⟨f, T, u, hS.1 _ _ _ _ _ v.1 v.2⟩⟩, fun s => ?_⟩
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
theorem x_m1 : MonotoneInFirstFourClauses fun v _ _ f _ => v ∧ f := ⟨fun _ _ _ _ _ a b => ⟨a, b⟩, fun _ _ _ _ _ _ _ _ _ _ a _ _ b => And.imp a b⟩
theorem x_m2 : MonotoneInFirstFourClauses fun v c d f _ => (v ∨ c) ∧ (d ∨ f) := ⟨fun _ _ _ _ _ a b => ⟨.inl a, .inr b⟩, fun _ _ _ _ _ _ _ _ _ _ a b c d => And.imp (Or.imp a b) (Or.imp c d)⟩
theorem eulerProductWidestForm_of_generalTraceTheorem (lv : ∀ S, MonotoneInFirstFourClauses S → ForallGeneralSurfaceExtensions S → X.LevelsAreCurvesNearOneFiveClauses S) (ra : K.SecondHyperbolicReductionStatement) (zv : LayerEulerProductIdentity) (zb : GeneralTraceTheorem) : EulerProductWidestForm := ⟨allHyperbolicTypesCuspUnion_of_levelsAreCurves x_m1 (lv _ x_m1 zv) ra, allHyperbolicTypesCuspUnion_of_levelsAreCurves x_m2 (lv _ x_m2 zb) ra⟩
end ProPGrothendieck.MonodromyTensorLemmas.X
