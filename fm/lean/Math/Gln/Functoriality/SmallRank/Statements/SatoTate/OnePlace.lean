import Gln.Functoriality.SmallRank.Statements.SatoTate.Statement
open NumberField Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ)
def RootOfUnityRelationPositiveDensity : Prop := ∃ β : Fin n → ℤ, β ≠ 0 ∧ ∑ i, β i = 0 ∧ 0 < upperDens
  {v | v ∉ S ∧ ∃ s : Equiv.Perm (Fin n), IsOfFinOrder (mon (t v ∘ s) β) ∧ mon (t v ∘ s) β ≠ 1}
def SatoTateWith (Q : Dominant n → Form F → Prop) : Prop := (∀ v ∉ S, ∀ i, ‖t v i‖ = 1) ∧
  ∃ (P : Dominant n → Form F) (a : Dominant n → Pl F → Multiset ℂ), (∀ l, Q l (P l)) ∧
  (∀ l, (P l).n = (gelfandTsetlinWeights n l.1).card ∧ ∀ v ∉ S, Sat v (P l).φ (a l v)) ∧
  (∀ l : Dominant n, (l.1 = fun i => if i.val = 0 then 1 else 0) → ∀ v ∉ S, a l v = Finset.univ.val.map (t v)) ∧
  (∀ l k, ∃ N, LR l k N ∧ ∀ v ∉ S, ((a l v).bind fun y => (a k v).map (y * ·)) = N.bind (a · v)) ∧
  (∀ v ∉ S, (∀ i j, IsOfFinOrder (t v i / t v j) → t v i / t v j = 1) → ∀ l, a l v = eig l (t v)) ∧
  (∀ v ∉ S, v ∉ ExceptionalPlaces S t → ∀ l, a l v = eig l (t v)) ∧ NatNull (ExceptionalPlaces S t) ∧ HaarEquidistributed S t
end
def OnePlaceCriterionFinite : Prop := AllForms fun _ _ _ f S t => (∀ v ∉ S, ∀ i, ‖t v i‖ = 1) → ∀ v₀ ∉ S,
  (∀ β : Fin f.n → ℤ, β ≠ 0 → ∑ i, β i = 0 → mon (t v₀) β ≠ 1) →
  RootOfUnityRelationPositiveDensity S t ∨ SatoTateWith S t fun l P => Sat v₀ P.φ (eig l (t v₀))
def OnePlaceCriterionReal : Prop := AllForms fun F _ _ f S t => (∀ v ∉ S, ∀ i, ‖t v i‖ = 1) →
  ∀ (τ : F →+* ℂ) (a : Fin f.n → ℂ), HasInfinitesimalCharacter τ f.φ (Finset.univ.val.map a) →
  (∀ β : Fin f.n → ℤ, β ≠ 0 → ∑ i, β i = 0 → ∑ i, β i * a i ≠ 0) →
  f.Tempered ∧ (RootOfUnityRelationPositiveDensity S t ∨
    SatoTateWith S t fun l P => P.Tempered ∧ HasInfinitesimalCharacter τ P.φ ((gelfandTsetlinWeights f.n l.1).map fun w => ∑ i, w i * a i))
def OnePlaceCriterion₂ : Prop := AllForms fun F _ _ f S t =>
  (∀ v₀ ∉ S, (∀ i, ‖t v₀ i‖ = 1) → f.Tempered ∧
    ((∀ β : Fin f.n → ℤ, β ≠ 0 → ∑ i, β i = 0 → mon (t v₀) β ≠ 1) →
      RootOfUnityRelationPositiveDensity S t ∨ SatoTateWith S t fun l P => Sat v₀ P.φ (eig l (t v₀)))) ∧
  ∀ (τ : F →+* ℂ) (a : Fin f.n → ℂ), HasInfinitesimalCharacter τ f.φ (Finset.univ.val.map a) →
    (∀ v ∉ S, ∀ i, ‖t v i‖ = 1) ∨ (∀ i, (a i).re = 0) → f.Tempered ∧
    ((∀ β : Fin f.n → ℤ, β ≠ 0 → ∑ i, β i = 0 → ∑ i, β i * a i ≠ 0) →
      RootOfUnityRelationPositiveDensity S t ∨ SatoTateWith S t fun l P => P.Tempered ∧ HasInfinitesimalCharacter τ P.φ ((gelfandTsetlinWeights f.n l.1).map fun w => ∑ i, w i * a i))
theorem satoTateWith_true_iff {F : Type} [Field F] [NumberField F] {n : ℕ} (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ) :
    SatoTateWith S t (fun _ _ => True) ↔ ST S t := by simp [SatoTateWith, ST]
end SchurFunctorLifts
