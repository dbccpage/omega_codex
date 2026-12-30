import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.FamilyTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem fam_of (hK : KeyPointsOfMetabelianJets p) (hF : FormsSpanStatement p) (hC : FormDimensionCount p) (hN : FormMapNatural p) (hT : TOW p) : formFamilyNatural p Q a b := by
  intro h G1 H0 ρ1 ρ ha h1 h2 h3 h4 T r hs
  let X := fam_base h h1 h2 h4
  let A := fam_arith h h1 h2 h4 ha
  obtain ⟨P, e, hD, he⟩ := hT X A T r hs
  refine ⟨_, fam_tr _ Q T (fun d z => P.a d z) e he P.SplitFormRatioField fun V o n => ⟨hF X A P V hD o n, hC X A P V (hK X A h3) hD o n⟩,
    fun T1 r1 θ hs1 hθ => ?_⟩
  obtain ⟨P1, e1, hD1, he1⟩ := hT X A T1 r1 hs1
  refine ⟨_, fam_tr _ Q T1 (fun d z => P1.a d z) e1 he1 P1.SplitFormRatioField
    fun V o n => ⟨hF X A P1 V hD1 o n, hC X A P1 V (hK X A h3) hD1 o n⟩, fun V => ?_⟩
  let j : P1.KK →ₐ[Qb p] P.KK := (e.symm : T.KK →ₐ[Qb p] P.KK).comp (θ.comp (e1 : P1.KK →ₐ[Qb p] T1.KK))
  have hj : ∀ z, e (j z) = θ (e1 z) := fun z => e.apply_symm_apply _
  have := hN X A P1 P j V.toSubgroup hD1 hD (fun d z => e.injective (by rw [hj, he, hj, he1, hθ])) V.isOpen'
  beta_reduce
  rw [← this, IntermediateField.map_map, IntermediateField.map_map]
  exact congrArg (fun f => IntermediateField.map f _) (AlgHom.ext fun z => (hj z).symm)
end ProPGrothendieck
