import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

structure GaussField (K : Type) [NontriviallyNormedField K] (d : ℕ) where
  H : Type
  instNF : NontriviallyNormedField H
  instUltrametric : IsUltrametricDist H
  instCS : CompleteSpace H
  charZeroInstance : CharZero H
  iK : K →+* H
  baseEmbedding_norm : ∀ x, ‖iK x‖ = ‖x‖
  ta : Fin d → H
  mono : ∀ P : MvPolynomial (Fin d) K, ‖MvPolynomial.eval₂ iK ta P‖ = ⨆ I, ‖P.coeff I‖
  dense : ∀ x : H, ∀ ε : ℝ, 0 < ε → ∃ P Q : MvPolynomial (Fin d) K,
    MvPolynomial.eval₂ iK ta Q ≠ 0 ∧
      ‖x - MvPolynomial.eval₂ iK ta P / MvPolynomial.eval₂ iK ta Q‖ < ε
  val : ∀ x : H, x ≠ 0 → ∃ y : K, ‖x‖ = ‖y‖

attribute [instance] GaussField.instNF GaussField.instUltrametric GaussField.instCS GaussField.charZeroInstance

structure CompletedAlgClosure (p : ℕ) [Fact p.Prime] (H : Type) [NontriviallyNormedField H] where
  F : completeAlgClosedFieldWithAction p
  iH : H →+* F.Cp
  iH_norm : ∀ x, ‖iH x‖ = ‖x‖
  compact : CompactSpace F.G
  isom : ∀ (σ : F.G) (x : F.Cp), ‖σ • x‖ = ‖x‖
  orbit_cont : ∀ x : F.Cp, Continuous fun σ : F.G => σ • x
  fixH : ∀ (σ : F.G) (x : H), σ • iH x = iH x
  dense_alg : ∀ x : F.Cp, ∀ ε : ℝ, 0 < ε → ∃ y : F.Cp, IsAlgebraic iH.fieldRange y ∧ ‖x - y‖ < ε
  open_fix : ∀ y : F.Cp, IsAlgebraic iH.fieldRange y → IsOpen {σ : F.G | σ • y = y}
  galM : ∀ (M : Subfield F.Cp), iH.fieldRange ≤ M → (∀ x ∈ M, IsAlgebraic iH.fieldRange x) →
    ∀ (F' : Subfield F.Cp), (F' : Set F.Cp) = closure (M : Set F.Cp) →
    ∀ (L : IntermediateField F' F.Cp), FiniteDimensional F' L → IsGalois F' L →
    ∀ e : L ≃ₐ[F'] L, ∃ σ : F.G, (∀ x ∈ M, σ • x = x) ∧ ∀ y : L, σ • (y : F.Cp) = (e y : F.Cp)

variable {p : ℕ} [Fact p.Prime] {H : Type} [NontriviallyNormedField H]

structure EquivariantPadicComplexEmbedding (Cl : CompletedAlgClosure p H) (iK : completedMaxUnramified p →+* H) where
  io : ℂ_[p] →+* Cl.F.Cp
  io_norm : ∀ x, ‖io x‖ = ‖x‖
  embeddingCompletedMaxUnramified : ∀ x : completedMaxUnramified p, io (x : ℂ_[p]) = Cl.iH (iK x)
  res : Cl.F.G →* padicInertiaSubgroup p
  res_cont : Continuous res
  res_onto : Function.Surjective res
  padicComplexEmbeddingEquivariant : ∀ (σ : Cl.F.G) (x : ℂ_[p]), σ • io x = io (res σ • x)

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
