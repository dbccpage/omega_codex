import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Reduction

noncomputable section

namespace PadicSections
namespace G

def CompatibleConstantMapExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∃ j₀ : HE.Cl (RatFunc (ZMod p)) → HE.Cl K', HE.ConstIso p j₀ ∧
      ∀ g, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, j₀ (th g x) = g (j₀ x)

def ConstantExtensionIsFunctionField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (E₁ : Type) [Field E₁] [Finite E₁] (ι : E₁ →+* HE.Cl K'),
    (∀ x, ι x ∈ HE.kSet (K := K') p) →
    ∃ (K'' : Type) (_ : Field K'') (_ : Algebra E₁ K'') (ka : Type) (_ : Field ka) (_ : Finite ka)
      (_ : Algebra ka K''), B.IsFunField ka K'' ∧
    ∃ (M : IntermediateField K' (HE.Cl K')) (e : K'' ≃+* M) (ψ : HE.Cl K'' ≃+* HE.Cl K'),
      (∀ x : K'', ψ (algebraMap K'' (HE.Cl K'') x) = (e x : HE.Cl K')) ∧
      (∀ a : E₁, (e (algebraMap E₁ K'' a) : HE.Cl K') = ι a) ∧
      M ≤ IntermediateField.adjoin K' (HE.kSet (K := K') p) ∧ FiniteDimensional K' M ∧
      ∃ Ψ : HE.GK K'' ≃* M.fixingSubgroup, Continuous Ψ ∧
        ∀ (σ : HE.GK K'') (x : HE.Cl K''), ψ (σ x) = (Ψ σ : HE.GK K') (ψ x)

def ValuationRingsAboveFinsetFinite : Prop :=
  ∀ (K' : Type) [Field K'] (M : IntermediateField K' (HE.Cl K')), FiniteDimensional K' M →
    ∀ S : Set (ValuationSubring K'), S.Finite →
      {u : ValuationSubring M | u.comap (algebraMap K' M) ∈ S}.Finite

def MobiusCoordinateExtensionNormal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F₁ : Subfield (HE.Cl (RatFunc (ZMod p)))), Finite F₁ →
    (∀ x ∈ F₁, x ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∀ c₁ : F₁, (∀ i, 1 ≤ i → i < p → c₁ ^ (p ^ i) ≠ c₁) →
    ∀ φ : HE.Cl (RatFunc F₁) ≃+* HE.Cl (RatFunc (ZMod p)),
      (∀ x : F₁, φ (algebraMap F₁ (HE.Cl (RatFunc F₁)) x) = x) →
    ∀ a₀ b₀ c₀ d₀ : F₁, a₀ * d₀ ≠ b₀ * c₀ →
      φ (HE.ratFuncVariableInClosure (F := F₁)) = ((a₀ : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) +
        (b₀ : HE.Cl (RatFunc (ZMod p)))) /
        ((c₀ : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + (d₀ : HE.Cl (RatFunc (ZMod p)))) →
    Normal (RatFunc F₁) (HE.MaximalSolvablePrimeToPExtension₂ p c₁) ∧
    (∃ T : Finset (HE.Cl (RatFunc (ZMod p))), (∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p) ∧
      ∀ y, y ∈ HE.MaximalSolvablePrimeToPExtension₂ p c₁ ↔ φ y ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _)) ∧
    ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ y : HE.Cl (RatFunc F₁), y ^ n = HE.ratFuncVariableInClosure → y ∈ HE.MaximalSolvablePrimeToPExtension₂ p c₁

def KummerMatchFunctionNonconstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))),
    HasOpenImageInTameExtension p th → ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p,
    ∀ (j' : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (N : ℕ) (f : HE.Cl K'), HE.ConstIso p j' → 1 ≤ N →
    (∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ w : HE.Cl (RatFunc (ZMod p)), w ^ n = HE.ratFuncVariableInClosure (F := ZMod p) - c →
      ∀ w' : HE.Cl K', w' ^ n = f → ∀ g ∈ HE.barPart (K := K') p ⊤,
        j' (th g w / w) ^ N = g w' / w') →
    f ∉ HE.kSet (K := K') p

end G
end PadicSections
