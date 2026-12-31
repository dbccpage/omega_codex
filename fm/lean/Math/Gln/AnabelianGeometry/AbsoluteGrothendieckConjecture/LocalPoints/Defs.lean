import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BirationalSections.IntermediateStatements
namespace AbsoluteGrothendieck.LocalPointsOfSections
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.BirationalSectionLocalPoints Pointwise
noncomputable section
variable (k : Type) [Field k] [NumberField k]

abbrev RatFuncAlgebraicClosure : Type := AlgebraicClosure (RatFunc k)
abbrev ConstantFieldClosure : Type := Kb k (RatFunc k)
abbrev GG : Type := ConstantFieldClosure k ≃ₐ[k] ConstantFieldClosure k
abbrev PP : Type := RatFuncAlgebraicClosure k ≃ₐ[RatFunc k] RatFuncAlgebraicClosure k
def tt : RatFuncAlgebraicClosure k := algebraMap (RatFunc k) (RatFuncAlgebraicClosure k) RatFunc.X
variable {k}
def IsRes (res : PP k →* GG k) : Prop :=
  Continuous res ∧ Function.Surjective res ∧ ∀ d (x : ConstantFieldClosure k), d (x : RatFuncAlgebraicClosure k) = (res d x : ConstantFieldClosure k)

structure IsVirtualSection₂ (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)) : Prop where
  cls : ∀ H : Subgroup (GG k), IsClosed (H : Set (GG k)) → ∀ h ∈ H, ∃ d0, res d0 = h ∧
    C H h = {d | ∃ e, res e ∈ H ∧ d = e * d0 * e⁻¹}
  lc : ∀ H : Subgroup (GG k), IsClosed (H : Set (GG k)) → ∀ U : Subgroup (PP k), U.Normal →
    IsOpen (U : Set (PP k)) → IsLocallyConstant fun h : H => C H h * (U : Set (PP k))
  v1 : ∀ H : Subgroup (GG k), IsClosed (H : Set (GG k)) → ∀ χ : H.comap res → ℂ, IsOpenKernelCharacter χ →
    ∃ θ : H → ℂ, VCh θ ∧ ∀ (h : H) (d : H.comap res), (d : PP k) ∈ C H h → χ d = θ h
  v2 : ∀ H : Subgroup (GG k), IsClosed (H : Set (GG k)) → ∀ h ∈ H, ∀ d ∈ C H h, ∀ j : ℕ, 0 < j →
    d ^ j ∈ C H (h ^ j)
  v4 : ∀ H' H : Subgroup (GG k), IsClosed (H' : Set (GG k)) → IsClosed (H : Set (GG k)) → H' ≤ H →
    ∀ h ∈ H', C H' h ⊆ C H h
  v5 : ∀ H : Subgroup (GG k), IsClosed (H : Set (GG k)) → ∀ h ∈ H, ∀ d ∈ C H h, ∀ e : PP k,
    e * d * e⁻¹ ∈ C (H.map (MulAut.conj (res e)).toMonoidHom) (res e * h * (res e)⁻¹)

def VirtualSectionInducedBySection : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) C,
  IsRes res → IsVirtualSection₂ res C → ∃ s : GG k →* PP k, Continuous s ∧ ∀ g, res (s g) = g ∧ s g ∈ C ⊤ g
def ExistsCompleteCurveInstance : Prop := ∀ (k : Type) [Field k] [NumberField k], (∃ res : PP k →* GG k, IsRes res) ∧
  ∀ (res : PP k →* GG k) (s : GG k →* PP k), IsRes res → Continuous s → (∀ g, res (s g) = g) →
    IsVirtualSection₂ res fun H h => {d | ∃ e, res e ∈ H ∧ d = e * s h * e⁻¹}

section data
variable (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)) (l : ℕ) [Fact l.Prime]
def Dec (ι : ConstantFieldClosure k →+* PadicAlgCl l) (E : IntermediateField ℚ_[l] (PadicAlgCl l)) : Subgroup (GG k) :=
  Subgroup.closure {g | ∃ τ ∈ E.fixingSubgroup, Over ι τ g}
def Lev (U : Subgroup (PP k)) (N0 : Subgroup (GG k)) : Prop :=
  U.Normal ∧ IsOpen (U : Set (PP k)) ∧ N0.Normal ∧ IsOpen (N0 : Set (GG k)) ∧ N0 ≤ U.map res ∧
  ∀ H : Subgroup (GG k), IsClosed (H : Set (GG k)) → ∀ h ∈ H, ∀ n ∈ H, n ∈ N0 →
    C H (h * n) * (U : Set (PP k)) = C H h * (U : Set (PP k))
def Syl (P H : Subgroup (GG k)) : Prop := IsClosed (P : Set (GG k)) ∧ P ≤ H ∧ Pro l P ∧
  ∀ W : Subgroup (GG k), IsOpen (W : Set (GG k)) → P ≤ W → ¬ l ∣ W.relIndex H
def GLv (H0 N0 : Subgroup (GG k)) : Subgroup (GG k) :=
  H0 ⊓ N0 ⊓ Subgroup.closure {g | ∀ x : ConstantFieldClosure k, x ^ (l ^ 2) = 1 → g x = x}
def LocalSectionSetting (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k)) : Prop :=
  IsRes res ∧ IsVirtualSection₂ res C ∧ Lev res C U N0 ∧ IsPrimitiveRoot ζ l ∧ 2 < l ∧ U.index ^ 4 < l ∧
  U.index.factorial ^ 2 < l ∧ 2 * U.index ^ 2 < l ∧ N0.index < l ∧ (H0 = ⊤ ∨ H0 = Dec l ι ⊥) ∧
  Syl l P (GLv l H0 N0) ∧ Syl l (P ⊓ Dec l ι ⊥) (GLv l H0 N0 ⊓ Dec l ι ⊥)
def FixedFieldOverSubgroup (U : Subgroup (PP k)) (H : Subgroup (GG k)) : Set (RatFuncAlgebraicClosure k) := {x | ∀ d ∈ U, res d ∈ H → d x = x}
def km (ζ : ConstantFieldClosure k) (d : PP k) (f : RatFuncAlgebraicClosure k) (a : ZMod l) : Prop :=
  ∃ α, α ^ l = f ∧ d α = (ζ : RatFuncAlgebraicClosure k) ^ a.val * α
def kmL (ξ : PadicAlgCl l) (τ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (z : PadicAlgCl l) (a : ZMod l) : Prop :=
  ∃ β, β ^ l = z ∧ τ β = ξ ^ a.val * β
def Kap (ζ : ConstantFieldClosure k) (U : Subgroup (PP k)) (P : Subgroup (GG k)) (κ : GG k → RatFuncAlgebraicClosure k → ZMod l) : Prop :=
  (∀ f ∈ FixedFieldOverSubgroup res U P, f ≠ 0 → IsLocallyConstantHomToAdd fun p : P => κ p f) ∧
    ∀ p ∈ P, ∃ d ∈ C P p, ∀ f ∈ FixedFieldOverSubgroup res U P, f ≠ 0 → km l ζ d f (κ p f)
def Dif (U : Subgroup (PP k)) (P : Subgroup (GG k)) (κ : GG k → RatFuncAlgebraicClosure k → ZMod l) (γ : PP k) :
    Set (P → ZMod l) := {φ | ∃ f ∈ FixedFieldOverSubgroup res U P, f ≠ 0 ∧ φ = fun p : P => κ p (γ f) - κ p f}
def Sig (U : Subgroup (PP k)) (P : Subgroup (GG k)) (κ : GG k → RatFuncAlgebraicClosure k → ZMod l) (γ : PP k) : Prop :=
  res γ = 1 ∧ (Dif res l U P κ γ).Finite
def DifferenceClosureSubgroup (U : Subgroup (PP k)) (P : Subgroup (GG k)) (κ : GG k → RatFuncAlgebraicClosure k → ZMod l) : AddSubgroup (P → ZMod l) :=
  AddSubgroup.closure {φ | ∃ γ, Sig res l U P κ γ ∧ φ ∈ Dif res l U P κ γ}
def HasFiniteValue {A : Type} [Field A] (O : ValuationSubring (RatFuncAlgebraicClosure k)) (y : O →+* A) (f : RatFuncAlgebraicClosure k) (z : A) : Prop :=
  ∃ h : f ∈ O, y ⟨f, h⟩ = z
def Keep {A : Type} [Field A] (S : Set (RatFuncAlgebraicClosure k)) (O : ValuationSubring (RatFuncAlgebraicClosure k)) (y : O →+* A) (γ : PP k) : Prop :=
  ∀ f ∈ S, ∀ z, HasFiniteValue O y (γ f) z ↔ HasFiniteValue O y f z
def IsAssociatedPlace (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (P : Subgroup (GG k))
    (κ : GG k → RatFuncAlgebraicClosure k → ZMod l) (O : ValuationSubring (RatFuncAlgebraicClosure k)) (y : O →+* PadicAlgCl l) : Prop :=
  (∀ x : O, ¬ IsUnit x → y x = 0) ∧ (∀ x : ConstantFieldClosure k, (∀ p ∈ P, p x = x) → HasFiniteValue O y x (ι x)) ∧
  ∀ f ∈ FixedFieldOverSubgroup res U P, ∀ z, HasFiniteValue O y f z → (∀ τ, ∀ p ∈ P, Over ι τ p → τ z = z) ∧
    (z ≠ 0 → ∃ i ∈ DifferenceClosureSubgroup res l U P κ, ∀ τ (p : P), Over ι τ p → kmL l (ι ζ) τ z (κ p f - i p))
def InD (ζ : ConstantFieldClosure k) (U : Subgroup (PP k)) (H0 P : Subgroup (GG k)) (κ : GG k → RatFuncAlgebraicClosure k → ZMod l) (e : PP k) : Prop :=
  res e ∈ H0 ∧ res e ∈ Subgroup.normalizer (P : Set (GG k)) ∧ ∀ c : ZMod l, res e ζ = ζ ^ c.val →
    ∀ p ∈ P, ∀ f ∈ FixedFieldOverSubgroup res U P, f ≠ 0 → κ (res e * p * (res e)⁻¹) (e f) = c * κ p f
def HasOrderPrimeTo (g : GG k) : Prop := ∀ (N : Subgroup (GG k)) [N.Normal], IsOpen (N : Set (GG k)) →
  ¬ l ∣ orderOf (QuotientGroup.mk g : GG k ⧸ N)
def IsLocalPoint (ι : ConstantFieldClosure k →+* PadicAlgCl l) (x : Option (PadicAlgCl l)) : Prop :=
  (∀ z, x = some z → ∀ τ g, Over ι τ g → τ z = z) ∧
  ∀ (ζ : ConstantFieldClosure k) (E : IntermediateField ℚ_[l] (PadicAlgCl l)), IsPrimitiveRoot ζ l → FiniteDimensional ℚ_[l] E →
    Dec l ι E ≤ GLv l (Dec l ι ⊥) ⊤ → ¬ l ∣ (Dec l ι E).relIndex (GLv l (Dec l ι ⊥) ⊤) →
    ι ζ ∈ E → (∀ c : k, ι (algebraMap k _ c) ∈ E) → ∀ τ ∈ E.fixingSubgroup, ∀ g, Over ι τ g →
    ∀ d ∈ C (Dec l ι E) g, ∀ β β' : ConstantFieldClosure k, ι β ∈ E → ι β' ∈ E → ∀ a a', km l ζ d (tt k - β) a →
      km l ζ d (tt k - β') a' → (x = none → a = a') ∧
        ∀ z, x = some z → z ≠ ι β → kmL l (ι ζ) τ (z - ι β) a
end data
def HasLocalPointsOffFiniteSets (C : Subgroup (GG k) → GG k → Set (PP k)) : Prop := ∀ (Δ : Polynomial k) (B : ℕ), Δ ≠ 0 →
  ∃ (l : ℕ) (_ : Fact l.Prime) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (z : PadicAlgCl l), B < l ∧
    IsLocalPoint C l ι (some z) ∧ Polynomial.eval₂ (ι.comp (algebraMap k _)) z Δ ≠ 0
end
end AbsoluteGrothendieck.LocalPointsOfSections
