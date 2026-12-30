import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.GaloisHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicReduction.IrreducibleReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms

namespace AbsoluteGrothendieck.PadicGaloisTowers.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem unramified_galois_inputs_hold (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top.inertiaGaloisHypotheses p :=
  ⟨AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p, AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂.finite_extension_totally_ramified p (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p),
    AbsoluteGrothendieck.PadicGaloisTowers.Gal.galoisAutInducedByInertia_holds p⟩

theorem unramifiedDiscreteProps_holds (p : ℕ) [Fact p.Prime] : unramifiedDiscreteProps p := (unramified_galois_inputs_hold p).toTail2

end AbsoluteGrothendieck.PadicGaloisTowers.Top
