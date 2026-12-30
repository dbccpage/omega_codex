import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.VanishingOrderDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
namespace ArtinAllFields.EF.ParallelLoci
open RankInduction₂ LocalAtP
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K}

structure Choice (V : An.Block D 𝔫) where
  W : Type
  [ring : CommRing W] [scal : IsScal p W] [zp : Algebra ℤ_[p] W] [witt : Algebra (ArtinSoluble.L.Op.Witt p) W] [ints : MC.Ints p W] [fits : MC.Fits p W]
  [fin : Module.Finite (ArtinSoluble.L.Op.Witt p) W] [big : Companions₂.Big D W]
  𝔱 : ComplexChoices W D
  Φ_eq : 𝔱.V.Φ = V.Φ
  j : ∀ u a, MC.Ints.e (p := p) (𝔱.j u a) = (a : PadicAlgCl p)
  𝔷 : Purity₃.ZetaOperatorFamily 𝔱
  κ : Bool → 𝔷.J
  side : ∀ s, (𝔷.𝔨 (κ s)).s = s
  C : Companions₂.CompleteFieldOverPadicComplex p
  [char : CharZero C] [alg : Algebra (OO W) C]
  le : ∀ a : OO W, ‖algebraMap _ C a‖ ≤ 1
  const : ∀ a : W, MC.const W C a = algebraMap ℂ_[p] C (MC.Ints.e a)
  gauss : ∀ N : LocalAtP.Num (OO W) C, ∃ ι : MC.𝕆 N.Λ →+* C, ArtinSoluble.L.IsPoint ι ∧ ∀ a : N.Λ, ι (algebraMap _ _ a) = a
attribute [instance] Choice.ring Choice.scal Choice.zp Choice.witt Choice.ints Choice.fits Choice.fin Choice.big Choice.char Choice.alg

end ArtinAllFields.EF.ParallelLoci
