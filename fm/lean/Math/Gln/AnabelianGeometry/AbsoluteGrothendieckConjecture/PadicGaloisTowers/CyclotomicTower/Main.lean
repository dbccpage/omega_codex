import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective

namespace AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

theorem onto_all (p : ℕ) [Fact p.Prime] : cyclotomicCharacterSurjectiveMod p :=
  cyclotomicCharacterSurjectiveMod_of_galoisAut p (AbsoluteGrothendieck.PadicGaloisTowers.Gal.galoisAutInducedByInertia_holds p)

theorem cyclotomicTowerProperties_holds (p : ℕ) [Fact p.Prime] : cyclotomicTowerProperties p :=
  ⟨normRootOfUnitySubOne_holds p, cyclotomicLayerDegree_holds p, cyclotomicLayerCoefficients_holds p, cyclotomicTowerOfCompatibleRoots_holds p, cyclotomicCharacterSurjectiveMod_of_galoisAut p⟩

end AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂
