import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Forms
namespace ArtinSoluble.L.Crys.Root
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p}

theorem Zeta.exists_isKuriharaForms (Z : R.Zeta D) (L : R.Level D) (s : Z.Seed) : ∃ K, Z.IsKurihara₂ L K := Z.exists_isKur L s

end ArtinSoluble.L.Crys.Root
