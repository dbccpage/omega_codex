import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PoleFunctions
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
structure Cu (k : Type) [Field k] (n : ℕ) where
  L : Type
  A : Type
  [fL : Field L] [fA : Field A] [akL : Algebra k L] [aLA : Algebra L A]
  S : Fin n → HPlace k L
attribute [instance] Cu.fL Cu.fA Cu.akL Cu.aLA
variable {k : Type} [Field k] {n l : ℕ} (X : Cu k n)
abbrev Cu.G : Type := X.A ≃ₐ[X.L] X.A
def Cu.c (a : k) : X.A := algebraMap X.L X.A (algebraMap k X.L a)
def Cu.CarriesPlaceTo₂ (φ : X.A ≃+* X.A) (V V' : HPlace k X.L) : Prop :=
  ∀ x y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y → (x ∈ V.1 ↔ y ∈ V'.1)
def Cu.FixesLabelledPlacesOver (φ : X.A ≃+* X.A) (z : k → k) : Prop :=
  (∀ x : X.L, ∃ y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y) ∧
  (∀ y : X.L, ∃ x : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y) ∧ (∀ a, φ (X.c a) = X.c (z a)) ∧ ∀ i, X.CarriesPlaceTo₂ φ (X.S i) (X.S i)
def Cu.IsFrobeniusOfExponent₂ (Q : ℕ) (φ : X.A ≃+* X.A) : Prop :=
  X.FixesLabelledPlacesOver φ (· ^ Q) ∧ ∀ x : X.L, {y | ∃ m : ℕ, (⇑φ)^[m] (algebraMap X.L X.A x) = y}.Finite
def Cu.Can (m : ℕ) (ζ : k) (V : HPlace k X.L) : Set X.G :=
  {σ | (∃ W : ValuationSubring X.A, W.comap (algebraMap X.L X.A) = V.1 ∧ ∀ a, σ a ∈ W ↔ a ∈ W) ∧
    ∀ t, IsUnif V t → ∀ y : X.A, y ^ m = algebraMap _ _ t → σ y = X.c ζ * y}
structure TestDatum (l n : ℕ) where
  b : ℕ
  r : ℕ
  Γ : Type
  [gp : Group Γ] [fin : Finite Γ]
  pg : IsPGroup l Γ
  C : Fin n ⊕ Fin r → Set Γ
  H : Subgroup (MulAut Γ × Equiv.Perm (Fin r))
  keep : ∀ h ∈ H, ∀ i, h.1 '' C i = C (Sum.map id h.2 i)
  inn : ∀ γ, (MulAut.conj γ, 1) ∈ H
  ch : H →* Multiplicative (ZMod (l ^ b))
  chI : ∀ γ, ch ⟨_, inn γ⟩ = 1
attribute [instance] TestDatum.gp TestDatum.fin
variable (τ : TestDatum l n)
abbrev MarkedCoverData₂ : Type := (Fin τ.r → HPlace k X.L) × (X.G →* τ.Γ)
def HurwitzSet (ζ : k) : Set (MarkedCoverData₂ X τ) :=
  {m | Function.Injective (Sum.elim X.S m.1) ∧ Function.Surjective m.2 ∧ IsOpen (m.2.ker : Set X.G) ∧
    (∀ V, V ∉ Set.range (Sum.elim X.S m.1) → ∀ σ ∈ X.Can 1 1 V, m.2 σ = 1) ∧
    ∀ i, m.2 '' X.Can (l ^ τ.b) ζ (Sum.elim X.S m.1 i) = τ.C i}
def hs (h : τ.H) (m : MarkedCoverData₂ X τ) : MarkedCoverData₂ X τ := (m.1 ∘ h.1.2.symm, h.1.1.toMonoidHom.comp m.2)
def IsMarkedCoverTransport (φ : X.A ≃+* X.A) (m m' : MarkedCoverData₂ X τ) : Prop :=
  (∀ j, X.CarriesPlaceTo₂ φ (m.1 j) (m'.1 j)) ∧ ∀ σ σ' : X.G, (∀ a, σ' (φ a) = φ (σ a)) → m'.2 σ' = m.2 σ
def cnt (ζ : k) (φ : X.A ≃+* X.A) : ℕ :=
  {O : Set (MarkedCoverData₂ X τ) | ∃ m ∈ HurwitzSet X τ ζ, O = Set.range (fun h => hs X τ h m) ∧ ∃ h, IsMarkedCoverTransport X τ φ m (hs X τ h m)}.ncard
def IsHurwitzOrbitEulerProduct (ζ ω : k) (φ : X.A ≃+* X.A) (z : PowerSeries k) : Prop :=
  ∃ (Y : Type) (m : Y → MarkedCoverData₂ X τ) (fr : Equiv.Perm Y) (w : Y → τ.H), (∀ y, m y ∈ HurwitzSet X τ ζ) ∧
    (∀ x ∈ HurwitzSet X τ ζ, ∃! y, ∃ h, x = hs X τ h (m y)) ∧ (∀ y, IsMarkedCoverTransport X τ φ (m y) (hs X τ (w y) (m (fr y)))) ∧
    z = weightedOrbitZeta fr fun y => ω ^ (Multiplicative.toAdd (τ.ch (w y))).val

end
end LabelledCurveModuli
end G
end PadicSections
