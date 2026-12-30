import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.TowerFromActions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.GroupIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerRigidity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerUniqueness

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers (BaseAtEveryPrime ArithAtEveryPrime)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsOpenOuterEquivariant Semi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'}

theorem z0_op_atEveryPrime (T : PreAtEveryPrime A) (h : T.E = ⊤) : T.HasOpenGroup := by
  have e : T.D = ⊤ := by rw [Pre0AtEveryPrime.D, h, Subgroup.comap_top]
  show IsOpen (T.D : Set X.F)
  rw [e]
  exact isOpen_univ

theorem z0_N2_atEveryPrime (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (T : PreAtEveryPrime A) (T' : PreAtEveryPrime A') (h82 : OpenTowersSameCurvesAtEveryPrime A') (hE : T.E = ⊤)
    (hT : T.Tower) (hE' : T'.E = ⊤) (hT' : T'.Tower) (hφ : Continuous φ) (hG : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) :
    ∃ g : T.KK ≃+* T'.KK, (Semi p σ g ∧ ∀ (d : X.F) (z : T.KK), g (T.a d z) = T'.a (φ d) (g z)) ∧
      ∀ g' : T.KK ≃+* T'.KK, Semi p σ g' → (∀ (d : X.F) (z : T.KK), g' (T.a d z) = T'.a (φ d) (g' z)) → g' = g := by
  have hD := towerTransportData_of_galoisMorphism_atEveryPrime (AbsoluteGrothendieck.CurveSurfaceGroup.w86_Inn) hφ hG
  obtain ⟨θ, hθ⟩ := z0_uniq_atEveryPrime (transportPretowerAtEveryPrime hD T) T' h82
    (tower_transportPretower_atEveryPrime hD T (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (AbsoluteGrothendieck.W71.etaEmbeddingNaturality_holds p) hT) (op_transportPretower_atEveryPrime hD T (z0_op_atEveryPrime T hE)) hT' (z0_op_atEveryPrime T' hE')
  have m : ∀ e : ArithSemidirectProductAtEveryPrime A, e ∈ T.E := fun e => hE ▸ Subgroup.mem_top e
  have m' : ∀ e : ArithSemidirectProductAtEveryPrime A', e ∈ T'.E := fun e => hE' ▸ Subgroup.mem_top e
  let ψ : T.KK ≃+* (transportPretowerAtEveryPrime hD T).KK := RingEquiv.refl T.KK
  let g : T.KK ≃+* T'.KK := ψ.trans θ.toRingEquiv
  have hs : Semi p σ g := fun s => by
    have k : ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) (transportPretowerAtEveryPrime hD T).KK (σ s) := transport_algebraMap_atEveryPrime hD T s
    show θ (ψ (algebraMap (Qb p) T.KK s)) = _
    rw [k, θ.commutes]
  have ha : ∀ (d : X.F) (z : T.KK), g (T.a d z) = T'.a (φ d) (g z) := fun d z => by
    have h1 : (SemidirectProduct.inl (φ d) : ArithSemidirectProductAtEveryPrime A') ∈ (transportPretowerAtEveryPrime hD T).E := ⟨_, m _, partnerRel_inl_atEveryPrime d⟩
    have k : ψ (T.a d z) = (transportPretowerAtEveryPrime hD T).a (φ d) (ψ z) := (transport_act_apply_atEveryPrime hD T d z).symm
    show θ (ψ (T.a d z)) = T'.a (φ d) (θ (ψ z))
    rw [k, ClosedSurfaceTowers.CurveTowerFromActions.tower_a_eq_act_atEveryPrime (transportPretowerAtEveryPrime hD T).toPre0AtEveryPrime h1, ClosedSurfaceTowers.CurveTowerFromActions.tower_a_eq_act_atEveryPrime T'.toPre0AtEveryPrime (m' _)]
    exact hθ ⟨_, h1⟩ ⟨_, m' _⟩ rfl _
  refine ⟨g, ⟨hs, ha⟩, fun g' hs' ha' => ?_⟩
  let η : T'.KK ≃ₐ[Qb p] T'.KK := AlgEquiv.ofRingEquiv (f := g.symm.trans g') fun s => by
    obtain ⟨s, rfl⟩ := σ.surjective s
    show g' (g.symm _) = _
    rw [← hs s, g.symm_apply_apply, hs', hs]
  have hη := z0_rig_atEveryPrime T' η hT' fun d _ z => by
    obtain ⟨d, rfl⟩ := φ.surjective d
    obtain ⟨z, rfl⟩ := g.surjective z
    show g' (g.symm _) = T'.a _ (g' (g.symm _))
    rw [← ha, g.symm_apply_apply, g.symm_apply_apply, ha']
  ext z
  have := hη (g z)
  change g' (g.symm (g z)) = _ at this
  rwa [g.symm_apply_apply] at this

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
