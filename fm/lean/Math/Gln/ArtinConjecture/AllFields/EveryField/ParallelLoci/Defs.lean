import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Statement
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.Growth
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci
open RankInduction₂ LocalAtP Filter
open Pat (OO)
open ArtinSoluble.L.Op (Witt)
variable {p : ℕ} [Fact p.Prime] (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {D : Setting p} (A : D.Cls)

structure ParallelLociChoices where
  ord : Ordinary
  fin : ∃ f : Witt p →+* W, f.Finite
  𝔱 : ComplexChoices W D
  𝔷 : Purity₃.ZetaOperatorFamily 𝔱
  B : Bases (OO W) A
  𝔜 : Chain (OO W) A
  under : B.Under 𝔜
  wit : ∀ a n, MC.HasWitness (B.pt a n) ∧ MC.HasSum A (B.pt a n)
  m0 : ∀ a, D.N ∣ a → ∀ᶠ S in high A, ∃ 𝔮, RankInduction₂.Nice ((RankInduction₂.blk D 0).locus (𝔜.pt a _) S) 𝔮 (𝔜.pt a _) ∧ LocalAtP.Lifts 𝔮 (B.P a (2 * D.b) 0 S) ∧
    𝔱.NotBad _ 0 S (𝔷.free _ S) (𝔜.pt a _) 𝔮
  m0_any : ∀ a, ∀ᶠ S in high A, ∀ 𝔭 : Ideal _, 𝔭.IsPrime → (RankInduction₂.blk D 0).locus (𝔜.pt a _) S ≤ 𝔭 → LocalAtP.Lifts 𝔭 (B.P a (2 * D.b) 0 S) →
    𝔱.NotBad (2 * D.b) 0 S (𝔷.free _ S) (𝔜.pt a _) 𝔭
  m0_all : ∀ a, D.N ∣ a → ∀ᶠ S in high A, ∀ 𝔮, RankInduction₂.Nice ((RankInduction₂.blk D 0).locus (𝔜.pt a _) S) 𝔮 (𝔜.pt a _) → LocalAtP.Lifts 𝔮 (B.P a (2 * D.b) 0 S) →
    𝔱.NotBad _ 0 S (𝔷.free _ S) (𝔜.pt a _) 𝔮

variable {W A} in
def ParallelLociChoices.ctx (X : ParallelLociChoices W A) (V : ℕ → Ideal (𝔹 (OO W) D)) : Rat.Ctx W A :=
  ⟨X.𝔱, fun n S => (X.𝔷.zetaAlphabet true S).set n, X.B, X.𝔜, V⟩

end ArtinAllFields.EF.ParallelLoci
