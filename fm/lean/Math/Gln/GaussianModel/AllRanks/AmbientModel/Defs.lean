import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame
import Gln.GaussianModel.MaassForms.HardSubspace.Separating
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.Foundations.Statement.Codes
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Motives.Readings.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

noncomputable section
namespace Grand
open GaussianFoundations Maass Filter

abbrev primeDivisorsOfAllFields {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) : PrimeDivisors L Nat.Primes := W.splitting.toPrimeDivisors

class Arith (L : Lin) [World L] where
  τ : Scale
  W : AllFields τ L
  Θ : Integers.Theta L
  primes_eq : Θ.primes = primeDivisorsOfAllFields W
  [large : Integers.Large L]
  [readings : Motives.HasReadings L]
  separating : HardSubspace₂.Separating (Neutral : Class L)
  dvd (n : ℕ+) : ∀ᶠ i in τ.𝒰, (n : ℕ) ∣ τ.N i

attribute [instance] Arith.large Arith.readings

variable (L : Lin) [World L] [Arith L]

abbrev matrices : AllFields (Arith.τ L) L := Arith.W
abbrev thetaCode : Integers.Theta L := Arith.Θ
abbrev intField : Galois.SubField L := (thetaCode L).field

end Grand
