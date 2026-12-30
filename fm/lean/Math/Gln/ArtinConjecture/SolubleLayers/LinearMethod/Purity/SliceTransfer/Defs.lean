import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe}

def mk (z : PlaceAboveAuxiliaryPrime D) : Marked p := (z.2 : 𝔾 p) • z.1.toMarked

structure Gives (T : SliceModulus D) (Q : Finset D.Probe) (N : LimitField p) : Prop where
  unram : UnramOutside D.K N T.S
  onto : ∀ L : LimitField p, N ≤ L → L ≤ D.K → ArtinSoluble.Aux.Onto L.toSubgroup ℤ_[p] (pPlaces p ∪ R.Setting.primesUnderProbes Q) T.S

def IsNonzeroOverAllFields {S : Set (Place p)} (χ : Chars (Cl D.K.toSubgroup S) C) : Prop := ∀ (L : LimitField p) (le : L.toSubgroup ≤ D.K.toSubgroup) U (sub : S ⊆ U) v,
  D.basic.P p ((χ.comp (Cl.map le sub)).comp (Multivectors.localToClassGroup D.B L U v)) ≠ 0

structure IsMax {S : Set (Place p)} {n : ℕ} (Q : Finset D.Probe) (γ : Cl D.K.toSubgroup S →ₜ* Multiplicative (Fin n → ℤ_[p])) : Prop where
  one : ∀ q ∈ Q, γ (cl D.K S q.φ) = 1
  max : ∀ y : Cl D.K.toSubgroup S →ₜ* Multiplicative ℤ_[p], (∀ q ∈ Q, y (cl D.K S q.φ) = 1) → ∃ l, ContinuousMonoidHom.comp l γ = y

end ArtinSoluble.L.Purity₂.Tr
