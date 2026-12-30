import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F}

def galoisSubgroupInclusion (hA : CurveSurfaceGroup.Act p ρ1 ρ) (τ : H0) : G1 :=
  ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (hA.2.2.1 _).1 τ.2⟩

theorem galoisSubgroupInclusion_cont (hA : CurveSurfaceGroup.Act p ρ1 ρ) : Continuous (galoisSubgroupInclusion hA) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem arithmeticAction_of_act (hA : CurveSurfaceGroup.Act p ρ1 ρ) : isJointlyContinuousAction p H0 F ρ := by
  have e : (fun q : H0 × F => ρ q.1 q.2) =
      (fun q : G1 × F => ρ1 q.1 q.2) ∘ (fun q : H0 × F => (galoisSubgroupInclusion hA q.1, q.2)) := by
    funext q
    simp only [Function.comp]
    rw [← hA.2.2.2 q.1 (galoisSubgroupInclusion hA q.1) rfl]
  unfold isJointlyContinuousAction
  rw [e]
  exact hA.2.1.comp (((galoisSubgroupInclusion_cont hA).comp continuous_fst).prodMk continuous_snd)

theorem isOpen_inertia_subgroup_of_curveSurfaceGroup_act (hA : CurveSurfaceGroup.Act p ρ1 ρ) : IsOpen (H0 : Set (padicInertiaSubgroup p)) := by
  have : (H0 : Set (padicInertiaSubgroup p)) = (fun τ : padicInertiaSubgroup p => (τ : padicAbsGaloisGroup p)) ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := by
    ext τ
    exact hA.2.2.1 τ
  rw [this]
  exact hA.1.preimage continuous_subtype_val

def actionContext (hp : p ≠ 2) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) : R.Ctx p where
  H0 := H0
  F := F
  ρ := ρ
  p2 := hp
  H0_open := isOpen_inertia_subgroup_of_curveSurfaceGroup_act hA
  proP := hF
  act := arithmeticAction_of_act hA

def contextArithAction (hp : p ≠ 2) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) : R.Arith (actionContext hp hF hA) where
  G1 := G1
  G1_open := hA.1
  ρ1 := ρ1
  cont := hA.2.1
  mem := hA.2.2.1
  res := hA.2.2.2

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
