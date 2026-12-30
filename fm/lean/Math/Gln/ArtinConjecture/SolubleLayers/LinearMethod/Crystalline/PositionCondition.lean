import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.Main
namespace ArtinSoluble.L.Crys.Geo
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {X : Geo S} {F : S.Frames} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A}

theorem Kur.exists_comp (D : X.Kur F.blocks) (h : X.Has ρ) : ∃ M : S.Comp ρ, D.IsSelmerProportional M ∧ F.blocks.IsTest X.W.ι M := by
  choose! m l t using fun χ (g : χ ∈ S.gen) => PositionCondition.exists_isLift_forall_isProportionalOn D g
  have lc := fun χ g w => (PositionCondition.atA X χ).lc.1 (l χ g w).1
  refine ⟨⟨fun χ => PositionCondition.flat.symm.toLinearMap ∘ₗ m χ, fun χ g w k b => funext fun a => congrFun ((l χ g w).2 k) ⟨b, a⟩, fun χ g w _ i => ?_⟩,
    ⟨fun χ g w _ u => (lc χ g w u).1, fun Q hQ χ g x k u => (PositionCondition.atA X χ).tied.2 (t χ g Q hQ x k u)⟩, PositionCondition.isTest D _ l t⟩
  obtain ⟨⟨c, mul⟩, z⟩ := lc χ g w S.v
  refine ⟨continuous_pi_iff.1 c i, congrFun z i, fun a b => (congrFun (mul a b) i).trans ?_⟩
  rw [Function.comp_apply, Geo.tw, X.tor_dec, ← h a, Matrix.smul_mulVec]; rfl

end ArtinSoluble.L.Crys.Geo
