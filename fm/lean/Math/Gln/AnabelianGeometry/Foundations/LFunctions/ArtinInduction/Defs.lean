import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.ReductionStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

abbrev preimageSubgroupGalois {K : Type} [Field K] (N : Subgroup (HE.GK K)) [N.Normal] (C : Subgroup (HE.GK K ⧸ N)) :
    Subgroup (HE.GK K) :=
  C.comap (QuotientGroup.mk' N)

def extendCharByOneGalois {K : Type} [Field K] {l : ℕ} [Fact l.Prime] (N : Subgroup (HE.GK K)) [N.Normal] (C : Subgroup (HE.GK K ⧸ N))
    (η : C →* (PadicAlgCl l)ˣ) (g : HE.GK K) : PadicAlgCl l :=
  if h : (QuotientGroup.mk g : HE.GK K ⧸ N) ∈ C then ((η ⟨_, h⟩ : (PadicAlgCl l)ˣ) : PadicAlgCl l) else 1

def placeLiesOver₃ {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H : Subgroup (HE.GK K)}
    {ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)} (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) : Prop :=
  y.1.comap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) = x.1

def IsTwistedNormPullback {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    {H : Subgroup (HE.GK K)} (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (r : ℕ)
    (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K) (pi : B.HPlace ka K → Kˣ)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)ˣ) (M : Finset (B.HPlace ka K))
    (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →* (PadicAlgCl l)ˣ) (et : HE.GK K → PadicAlgCl l) : Prop :=
  IsHecke M' ch' ∧
    (∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)), placeLiesOver₃ x y → (y ∈ M' ↔ x ∈ M)) ∧
    (∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)), placeLiesOver₃ x y →
      (y ∈ HeckeConductorPlaces M' ch' ↔ x ∈ HeckeConductorPlaces M ch)) ∧
    ∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)), placeLiesOver₃ x y → x ∉ HeckeConductorPlaces M ch →
      (ch' (piE pi' (Finsupp.single y 1)) : PadicAlgCl l) =
        et (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) * (ch (piE pi (Finsupp.single x 1)) : PadicAlgCl l) ^ (r * y.deg / x.deg)

def FixedFieldIsFunctionField₂ : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) → ∀ C : Subgroup (HE.GK K ⧸ N),
    ∃ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (_ : Finite ka') (_ : CharP ka' p) (i : ℕ),
      B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ∧ Nat.card ka' = Nat.card ka ^ (l ^ i) ∧
      Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index

def ArtEnv : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    B.IsFunField ka K →
    ∃ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
      (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi

def ExistsTwistedNormPullback : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
    ∃ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ)
      (a : ℕ), IsTwistedNormPullback ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) ∧
        ∀ x, ch' x ^ (orderOf ch * l ^ a) = 1

def ArtinInductionPowerSumFormula : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
  ∀ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ),
    IsTwistedNormPullback ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) →
    ∀ m : ℕ, 1 ≤ m →
      tS pi (HeckeConductorPlaces M ch) (fun g => indFun C η (QuotientGroup.mk g)) ch m =
        (if r ∣ m then (r : PadicAlgCl l) *
          tS pi' (HeckeConductorPlaces M' ch') (fun _ => (1 : PadicAlgCl l)) ch' (m / r) else 0) ∧
      tS pi (HeckeConductorPlaces M ch) (fun g => indFun C η (QuotientGroup.mk g⁻¹)) ch⁻¹ m =
        (if r ∣ m then (r : PadicAlgCl l) *
          tS pi' (HeckeConductorPlaces M' ch') (fun _ => (1 : PadicAlgCl l)) ch'⁻¹ (m / r) else 0)

def UnramifiedHurwitzFormula : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
  ∀ (g' : ℤ) (K0' : B.HDiv ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))
    (om' : (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →ₗ[ka'] ka')
    (ψ' : AddChar ka' (PadicAlgCl l)), FunctionalEquationEnv g' K0' om' ψ' pi' →
  ∀ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ),
    IsTwistedNormPullback ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) →
    (r : ℤ) * cC g' M' ch' = (C.index : ℤ) * cC g M ch

def EpsilonRatioRootOfUnity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
  ∀ (g' : ℤ) (K0' : B.HDiv ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))
    (om' : (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →ₗ[ka'] ka')
    (ψ' : AddChar ka' (PadicAlgCl l)), FunctionalEquationEnv g' K0' om' ψ' pi' →
  ∀ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ),
    IsTwistedNormPullback ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) →
    ∃ k : ℕ, 0 < k ∧ (epC g' K0' om' ψ' pi' M' ch' / epC g K0 om ψ pi M ch ^ C.index) ^ k = 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
