import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.ClassicalPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.Polydisc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.DensePoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BaseField
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory SliceTheory.Can Filter Function
open G (rk deg)
open G.Can (BundledLayer)
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [NormedAlgebra (Ultra ℂ_[p]) C]
  [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {Q : Finset D.Probe} {𝒯 : Fam.Tower D X.Λ}

theorem exists_big (A : Type) [CommRing A] [IsDomain A] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Uncountable Ω) (j : A →+* Ω), Injective j := by
  let B := MvPolynomial ℝ A
  have i := (algebraMap _ (AlgebraicClosure (FractionRing B))).injective.comp (IsFractionRing.injective B (FractionRing B))
  exact ⟨AlgebraicClosure (FractionRing B), _, inferInstance, (i.comp MvPolynomial.X_injective).uncountable,
    ((algebraMap _ _).comp (algebraMap B (FractionRing B))).comp MvPolynomial.C, i.comp (MvPolynomial.C_injective _ _)⟩

theorem above_trans {ι κ σ : Type} {L M N : LimitField p} {U : ι → PlaceAboveAuxiliaryPrime D} {V : κ → PlaceAboveAuxiliaryPrime D} {W : σ → PlaceAboveAuxiliaryPrime D} {π ρ} (le : M ≤ L) (o : Above L M U V π)
    (o' : Above M N V W ρ) : Above L N U W (π ∘ ρ) :=
  ⟨⟨o.lower, o'.upper, fun a => by
    obtain ⟨g, x, e⟩ := o.mem (ρ a); obtain ⟨h, y, e'⟩ := o'.mem a
    exact ⟨h * g, mul_mem (le y) x, (mul_smul ..).trans ((congrArg _ e).trans e')⟩, fun i v m => (o.surj i v m).elim fun a => o'.surj a v⟩,
    fun a => (o'.fst a).trans (o.fst _)⟩

end ArtinSoluble.L.Purity₂.Tr
