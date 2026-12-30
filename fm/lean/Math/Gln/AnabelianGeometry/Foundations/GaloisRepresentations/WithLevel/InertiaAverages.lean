import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement02

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def frobeniusValuationSubringOver {ka K : Type} [Field ka] [Field K] [Algebra ka K] (x : B.HPlace ka K) :
    ValuationSubring (HE.Cl K) :=
  Classical.epsilon fun w => HE.below w = x.1 ∧ HE.FrobAt (frX x) w

def inQ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (N' : Subgroup (HE.GK K)) [N'.Normal]
    (x : B.HPlace ka K) : Subgroup (HE.GK K ⧸ N') :=
  (inG (frobeniusValuationSubringOver x)).map (QuotientGroup.mk' N')

def avQ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (N' : Subgroup (HE.GK K)) [N'.Normal]
    (fi : HE.GK K ⧸ N' → EllAdicAlgClosure l) (x : B.HPlace ka K) (m : ℕ) : EllAdicAlgClosure l :=
  (Nat.card (inQ N' x) : EllAdicAlgClosure l)⁻¹ *
    ∑ᶠ (ga : HE.GK K ⧸ N') (_ : ga ∈ inQ N' x), fi (ga * QuotientGroup.mk' N' (frX x) ^ m)

def traceWithInertiaAverages {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (pi : B.HPlace ka K → Kˣ)
    (F : Finset (B.HPlace ka K)) (N' : Subgroup (HE.GK K)) [N'.Normal]
    (fi : HE.GK K ⧸ N' → EllAdicAlgClosure l) (m : ℕ) : EllAdicAlgClosure l :=
  tS pi F (fun g => fi (QuotientGroup.mk' N' g)) 1 m +
    ∑ x ∈ F.filter (fun x => x.deg ∣ m), (x.deg : EllAdicAlgClosure l) * avQ N' fi x (m / x.deg)

def inC {ka K : Type} [Field ka] [Field K] [Algebra ka K] (N : Subgroup (HE.GK K)) [N.Normal]
    (C : Subgroup (HE.GK K ⧸ N)) (x : B.HPlace ka K) (g : HE.GK K ⧸ N) :
    Subgroup (HE.GK K ⧸ N) :=
  C ⊓ (inQ N x).map (MulAut.conj g).toMonoidHom

def IsTameGaloisCharacter {l : ℕ} [Fact l.Prime] (p : ℕ) {K : Type} [Field K] (et : HE.GK K →* (PadicAlgCl l)ˣ) :
    Prop :=
  ∃ et' etp : HE.GK K →* (PadicAlgCl l)ˣ, et = et' * etp ∧
    IsOpen ((et'.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, et' g ^ n = 1) ∧
    IsOpen ((etp.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → etp i = 1

def TameCharacterConductor : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (xi : HE.GK K →* (PadicAlgCl l)ˣ), IsTameGaloisCharacter p xi →
  ∀ M' : Finset (B.HPlace ka K),
    (∀ x : B.HPlace ka K, x ∈ M' ↔ ∃ w : ValuationSubring (HE.Cl K), HE.below w = x.1 ∧
      ∃ i, HE.InertAt i w ∧ xi i ≠ 1) →
    ∃ ch : Ide ka K →* (PadicAlgCl l)ˣ, IsHecke M' ch ∧ GalOf pi M' ch xi ∧ HeckeConductorPlaces M' ch = M'

def EtRamT : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    IsHecke M ch → GalOf pi M ch et → IsTameGaloisCharacter p et →
  ∀ x ∈ HeckeConductorPlaces M ch, ∃ w : ValuationSubring (HE.Cl K), HE.below w = x.1 ∧
    ∃ i, HE.InertAt i w ∧ et i ≠ 1

def ArtinLevelTraceFormula : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (S : Finset (B.HPlace ka K)) (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ S, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ et : HE.GK K →* (PadicAlgCl l)ˣ, GalOf pi (HeckeConductorPlaces M ch) ch et → IsTameGaloisCharacter p et →
  ∀ (N' : Subgroup (HE.GK K)) [N'.Normal], N' = N ⊓ et.ker → ∀ [Fintype (HE.GK K ⧸ N')],
  ∀ F : Finset (B.HPlace ka K), S ⊆ F → HeckeConductorPlaces M ch ⊆ F → x0 ∉ F →
  ∃ (c0 : ℤ) (u0 : PadicAlgCl l) (R : B.HPlace ka K → Finset (HE.GK K ⧸ N))
    (n : B.HPlace ka K → (HE.GK K ⧸ N) → (C →* (PadicAlgCl l)ˣ) → ℤ)
    (Sw : B.HPlace ka K → (HE.GK K ⧸ N) → (C →* (PadicAlgCl l)ˣ) → PadicAlgCl l),
    (∀ x a (η η' : C →* (PadicAlgCl l)ˣ), (∀ c : C, (c : HE.GK K ⧸ N) ∈ inC N C x a → η c = η' c) →
      n x a η = n x a η' ∧ Sw x a η = Sw x a η') ∧
    (∀ x a η, ‖Sw x a η‖ = 1) ∧
    ∀ (η : C →* (PadicAlgCl l)ˣ) (fi fi' : HE.GK K ⧸ N' → PadicAlgCl l),
      (∀ t : HE.GK K, fi (QuotientGroup.mk' N' t) =
        indFun C η (QuotientGroup.mk' N t) * (et t : PadicAlgCl l)) →
      (∀ t : HE.GK K, fi' (QuotientGroup.mk' N' t) =
        indFun C η (QuotientGroup.mk' N t⁻¹) * (et t⁻¹ : PadicAlgCl l)) →
    ∃ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m → traceWithInertiaAverages pi F N' fi m = ps Bm m - ps Bp m ∧
        traceWithInertiaAverages pi F N' fi' m = ps (Bm.map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
          ps (Bp.map fun b => (Nat.card ka : PadicAlgCl l) / b) m) ∧
      (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧
      (Bp.card : ℤ) - Bm.card = c0 + ∑ x ∈ F, ∑ a ∈ R x, n x a η ∧
      (∃ k : ℕ, 0 < k ∧
        (Bp.prod / (Bm.prod * u0 * ∏ x ∈ F, ∏ a ∈ R x, Sw x a η)) ^ k = 1) ∧
      ∃ a : ℕ, ∀ b ∈ Bm, b ^ (orderOf ch * l ^ a) = 1 ∨
        b ^ (orderOf ch * l ^ a) = (Nat.card ka : PadicAlgCl l) ^ (orderOf ch * l ^ a)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
