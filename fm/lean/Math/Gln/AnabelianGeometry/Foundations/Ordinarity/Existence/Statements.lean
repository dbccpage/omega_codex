import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements

universe u v

namespace PadicSections
namespace O
open PadicSections.B

def PrimaryTorsionFixedPointsPow : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (φ : AddMonoid.End A) (m b n : ℕ),
    (∀ x : A, m • x = 0 → φ x = x) → Nat.Coprime b m →
    ∀ x : A, (m ^ n) • x = 0 → ((φ ^ b) x = x ↔ φ x = x)

def PrimaryTorsionQuotientCoprime : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [Finite G] (m : ℕ) (T : AddSubgroup G),
    (∀ x : G, x ∈ T ↔ ∃ n : ℕ, (m ^ n) • x = 0) → Nat.Coprime (Nat.card (G ⧸ T)) m

def CoprimePeriodPlacesExist : Prop :=
  ∀ (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharP k q],
    q.Prime → (∀ c : k, ∃ n : ℕ, 0 < n ∧ c ^ (q ^ n) = c) → IsFunField k F →
    ∀ (pi : ConstantPreservingAut₃ k F) (s : ℕ), 0 < s →
    (∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))) →
    IntermediateField.adjoin k {x : F | pi.σ x = x} = ⊤ →
    ∀ P0 : HPlace k F, HPlace.push pi P0 = P0 →
    ∀ g : ℤ, IsGenus k F g → 2 * g + 1 < q →
    ∀ Z : Set (HPlace k F), Z.Finite →
      ∃ V : HPlace k F, V ∉ Z ∧
        ∃ b : ℕ, 0 < b ∧ Nat.Coprime b (2 * q) ∧ (HPlace.push pi)^[b] V = V

def NonprincipalSpecialityIndex : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ D : HDiv k F, D.deg = 0 → D ∉ Prin k F →
      (Module.finrank k (BoundedPoleForms k F (-D)) : ℤ) = g - 1

def DifferentialBasePointsFinite : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], IsFunField k F →
    ∀ D : HDiv k F, BoundedPoleForms k F D ≠ ⊥ →
      {V : HPlace k F | BoundedPoleForms k F (D - Finsupp.single V 1) = BoundedPoleForms k F D}.Finite

def RiemannRochGenusSubOne : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ A : HDiv k F, A.deg = g - 1 →
      Module.finrank k (LSp A) = Module.finrank k (BoundedPoleForms k F (-A))

def EffectiveDivisorPointRemoval : Prop :=
  ∀ (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharP k q],
    q.Prime → (∀ c : k, ∃ n : ℕ, 0 < n ∧ c ^ (q ^ n) = c) → IsFunField k F →
    ∀ (pi : ConstantPreservingAut₃ k F) (s : ℕ), 0 < s →
    (∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))) →
    IntermediateField.adjoin k {x : F | pi.σ x = x} = ⊤ →
    ∀ P0 : HPlace k F, HPlace.push pi P0 = P0 →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → 2 * g + 1 < q →
    ∀ C : Set (HDiv k F), C.Finite → (∀ D ∈ C, D.deg = 0 ∧ D ∉ Prin k F) →
      ∃ (E : HDiv k F) (b : ℕ), 0 < b ∧ Nat.Coprime b (2 * q) ∧ (∀ V, 0 ≤ E V) ∧
        E.deg = g - 1 ∧ (HDiv.push pi)^[b] E = E ∧ ∀ D ∈ C, LSp (E + D) = ⊥

def DifferenceClassFibresFinite : Prop :=
  ∀ (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharP k q],
    q.Prime → IsFunField k F → ∀ g : ℤ, IsGenus k F g → 2 ≤ g →
    NoFunctionDegreeLeTwo k F →
    ∀ (β : ConstantPreservingAut₃ k F) (κ : ℕ), (∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ))) →
      (∃ x : F, β.σ x ≠ x) → ∀ C : HDiv k F,
        {V : HPlace k F |
          Finsupp.single (HPlace.push β V) 1 - Finsupp.single V 1 - C ∈ Prin k F}.Finite

def CharacterOrthogonalitySum : Prop :=
  ∀ (P : Type u) (k : Type v) [AddCommGroup P] [Field k] (p m : ℕ), p.Prime → CharP k p →
    p ∣ m → 0 < m →
    ∀ (A G : AddSubgroup P) (T W : Set P) (N : ℕ) (ch : P → P → k),
      (A : Set P).Finite → (G : Set P).Finite →
      (∀ c, c ∈ T ↔ c ∈ G ∧ ∃ n : ℕ, (m ^ n) • c = 0) → N = Nat.card G / Nat.card T →
      (∀ M ∈ A, N • M = 0) → W ⊆ G →
      (∀ M ∈ A, ∀ M' ∈ A, ∀ c ∈ G, ch (M + M') c = ch M c * ch M' c) →
      (∀ M ∈ A, ∀ c ∈ G, ∀ c' ∈ G, ch M (c + c') = ch M c * ch M c') →
      (∀ c ∈ G, ch 0 c = 1) → (∀ M ∈ A, ch M 0 = 1) →
      (∀ c ∈ G, (∀ M ∈ A, ch M c = 1) → c ∈ T) →
      ∀ (E : P) (r : ℕ) (a : Fin r → P), E ∈ G → (∀ i, a i ∈ G) →
        (∀ t ∈ T, E + t ∈ W ↔ t = 0) →
        (∀ I : Finset (Fin r), I.Nonempty → ∀ t ∈ T, E + ∑ i ∈ I, a i + t ∉ W) →
        ∃ M ∈ A, (∑ᶠ w ∈ W, ch M w) ≠ 0 ∧ ∀ i, ch M (a i) ≠ 1

end O
end PadicSections
