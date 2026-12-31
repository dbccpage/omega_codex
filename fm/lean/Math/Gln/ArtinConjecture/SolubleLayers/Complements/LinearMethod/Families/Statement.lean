import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Statement
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.PrimitivityAscent
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.UniformBoundaryCondition
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [IsIso D.B]

theorem primOne {V : Values D.B .one} (hV : V.Laws) (std : V.IsStd) : PrimOne D V := fun S 𝓛 hS hL dj => by
  obtain ⟨_, -⟩ := Coef.exists_mix (B := D.B) (𝒞 := ⊥)
  obtain ⟨T, i, le, dj, gd, h⟩ := FamilyPrimitivity.atLarge (I := Bool × Bool) Prod.fst (fun i T _ => V.Θ₁ D.K ⊥ (br D i.1) T i.2)
    (fun S _ i => exists_isXi hV std ⊥ i.1 i.2 S) hS hL dj
  exact ⟨T, i, le, dj, gd, through_down_theta_rotationKernelField hV fun b t => h (b, t)⟩

theorem Source.input (𝔰 : Source D.B) : Input D (𝔰.values D.basic) (𝔰.values .one) :=
  ⟨𝔰.laws D.κ_pos, 𝔰.laws Nat.one_pos, rfl, rfl, primOne (𝔰.laws Nat.one_pos) 𝔰.isStd⟩

end ArtinSoluble.L.Fam
