import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.PuncturedCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.FullTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.MarkedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.UnramifiedSection

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F hyp)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.PuncturedCurveTower (exists_marked_group_punctured_curve₂_atEveryPrime exists_fullTower_in_algebraicClosure_atEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem puncturedCurveFullTower_of_galoisTheory₂_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) : PuncturedCurveFullTowerAtEveryPrime p := by
  intro X A T V _ n0 hV
  obtain ⟨ι, π0, hE⟩ := exists_towerEmbeddingOverFixedField_atEveryPrime T.toPre0AtEveryPrime hG V hV
  obtain ⟨B0, G2, hG2, hsec⟩ := exists_tower_lift_of_section_atEveryPrime T.toPre0AtEveryPrime hV hE
  obtain ⟨Y, B, c0, b, S, π, ε, s, k1, k2, k3, k4, hπ, hε, hC, hs, hj, hle, hB⟩ :=
    exists_marked_group_punctured_curve₂_atEveryPrime X.hyp.1.1 (T.M V) n0 B0 G2 hG2
  obtain ⟨T', κ, hF, t1, t2, t3, t4, t5⟩ := exists_fullTower_in_algebraicClosure_atEveryPrime Y B (T.M V) b S π ε s k3.ge hπ hε hC hs hj
  have : CharZero (T.M V) := algebraRat.charZero _
  have : IsGalois (T.M V) (AlgebraicClosure (T.M V)) := inferInstance
  have hk : ∀ γ : GaM (T.M V), π γ = 1 → π0 γ = 1 := fun γ h => map_eq_one_of_mem_inertia_generated_atEveryPrime T hE S γ ((hπ.2.2 γ).1 h)
  obtain ⟨pr, hpr, hq⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π π0 hπ.1 hπ.2.1 hE.cont hk
  obtain ⟨j0, hj0⟩ := exists_ringHom_factor_of_range_le ι κ fun z => t2 _ fun γ h => by rw [hE.act, hk γ h, towerAction_one₂_atEveryPrime]
  let j : T.KK →ₐ[RatFunc (Qb p)] T'.KK := { j0 with
    commutes' := fun r => κ.injective ((hj0 _).trans ((hE.alg (algebraMap (RatFunc (Qb p)) (T.M V) r)).trans
      (t1 r).symm)) }
  have hjj : ∀ z, κ (j z) = ι z := hj0
  have hm : ∀ d : Y.F, pr d ∈ T.D ⊓ V := fun d => by
    obtain ⟨γ, rfl⟩ := hπ.2.1 d
    rw [hq]
    exact hE.mem γ
  have ha : ∀ (d : Y.F) (z : T.KK), j (T.a (pr d) z) = T'.a d (j z) := fun d z => by
    obtain ⟨γ, rfl⟩ := hπ.2.1 d
    exact κ.injective (by rw [hjj, t3, hjj, hq, hE.act])
  refine ⟨Y, B, T', pr, j, c0, hF, k1, k2, k3, k4, hpr, ?_, fun c => ?_, ha, fun z => ?_, fun e' => ?_⟩
  · ext d
    constructor
    · rintro ⟨d, rfl⟩
      exact hm d
    · intro hd
      obtain ⟨γ, rfl⟩ := hE.onto d hd
      exact ⟨π γ, hq γ⟩
  · obtain ⟨γ, ⟨O, hO⟩, h2⟩ := hC.2.2 c
    have := pr.map_isConj h2
    rw [hq, map_inertia_eq_one_of_towerEmbedding_atEveryPrime T hE (b c) O γ hO.1] at this
    exact isConj_one_left.1 this.symm
  · rw [t5]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, m.2, κ.injective (by rw [hjj, hE.alg, hm])⟩
    · rintro ⟨a, h1, rfl⟩
      exact ⟨⟨a, h1⟩, by rw [hjj, ← hE.alg]⟩
  · obtain ⟨e0, a1, a2, a3⟩ := hsec B.G1 s hs hle hB (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).right
    obtain ⟨γ, hγ⟩ := hπ.2.1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).left
    let e : T.E := ⟨SemidirectProduct.inl (π0 γ), (hE.mem γ).1⟩ * e0
    have he : ∀ z : T.KK, j (T.act e z) = T'.act e' (j z) := fun z => κ.injective (by
      rw [t4 e' γ _ hγ, hjj, hjj, a3, hE.act, towerAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (hE.mem γ).1, map_mul]
      rfl)
    refine ⟨e, ?_, ?_, he, fun d => ?_⟩
    · simpa [e] using V.mul_mem (hE.mem γ).2 a1
    · simpa [e] using a2
    · clear_value e
      generalize hd' : (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).left * B.ρ1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).right d * (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).left⁻¹ = d'
      have hT : ∀ f : Y.F, SemidirectProduct.inl f ∈ T'.E := fun f => hF.1 ▸ Subgroup.mem_top _
      have h1 : (⟨_, hT d'⟩ : T'.E) * e' = e' * ⟨_, hT d⟩ := Subtype.ext (SemidirectProduct.ext
        (by simp [← hd']) (by simp))
      have h2 : (⟨_, (hm d').1⟩ : T.E) * e = e * ⟨_, (hm d).1⟩ := T.faith (RingEquiv.ext fun z => j.toRingHom.injective (by
        show j _ = j _
        rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ← towerAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (hm d').1,
          ← towerAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (hm d).1, ha, he, he, ha, AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly.tower_action_eq_act_inl_atEveryPrime T'.toPre0AtEveryPrime (hT d'),
          AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly.tower_action_eq_act_inl_atEveryPrime T'.toPre0AtEveryPrime (hT d), ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, h1]))
      exact eq_mul_inv_of_mul_eq (congrArg Subtype.val h2)

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
