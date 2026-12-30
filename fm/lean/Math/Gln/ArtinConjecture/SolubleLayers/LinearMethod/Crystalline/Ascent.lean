import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Collision
namespace ArtinSoluble.L.Crys.Geo
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {S' : Site p C A ν}
  {X : Geo S} {X' : Geo S'} {F : S.Frames} {F' : S'.Frames} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A}

theorem Step.descends (E : X.Step X') {D : X.Kur F.blocks} {D' : X'.Kur F'.blocks} (a : E.Artin D D') (h : X.Has ρ) {M : S.Comp ρ}
    {M' : S'.Comp ρ} (t : D.IsSelmerProportional M) (t' : D'.IsSelmerProportional M') {χ : S.X} (c : χ ∈ S.clean) (c' : χ.comp E.φ ∈ S'.clean) {i} (hi : i ∈ S.up)
    (sp : ∃ N ≠ 0, ∀ g, ((χ (S.π S.v g) : C) * S.ψ₀ (S.v, i) g) ^ N = (S.eps (S.π S.v g) : C) ^ N) :
    Layer.Descends ⟨S, F, M⟩ ⟨S', F', M'⟩ i χ (χ.comp E.φ) := (CrystallineAscent.ascends a F.laws F'.laws t t').descends h c c' hi sp

end ArtinSoluble.L.Crys.Geo
