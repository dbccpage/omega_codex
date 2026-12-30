import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

abbrev M2 (P : Type) [Field P] : Type := Matrix (Fin 2) (Fin 2) (WittFractionField p P)

def FrobeniusPowerMatrix (f : ℕ) (A : ℕ → M2 p P) : M2 p P :=
  ((List.range f).map fun i => (A i * !![1, 0; 0, (p : WittFractionField p P)]).map (⇑(fb p))^[i]).prod

def IsGenericallyOrdinaryChain (f m : ℕ) (t : P) (A : ℕ → M2 p P) (u : WittFractionField p P) : Prop :=
  ι t = HahnSeries.single 1 1 ∧ 2 * m < f ∧
  (∀ i, (∀ j k, A i j k ∈ CohenRingOfLaurentField p ι t ∩ RadiusValuationAtLeast p ι 0 0) ∧ vv ι (dg p (A i).det 0) = 0 ∧
    dg p (A i 0 0) 0 ≠ 0) ∧
  u ∈ WittDigitsVanishBelow p 0 ∧ dg p u 0 ≠ 0 ∧ ∃ F₀ : M2 p P, F₀.map (⇑(fb p))^[f] = F₀ ∧
    (∀ j k, FrobeniusPowerMatrix p f A j k - F₀ j k ∈ RadiusValuationAtLeast p ι 0 1) ∧ F₀.charpoly.IsRoot ((p : WittFractionField p P) ^ m * u)

def IsUnitRootLine (f : ℕ) (t : P) (A : ℕ → M2 p P) (s b₀ : WittFractionField p P) : Prop :=
  s ∈ CohenRingOfLaurentField p ι t ∩ PP p ι ∧ b₀ ∈ CohenRingOfLaurentField p ι t ∩ PP p ι ∧ dg p b₀ 0 ≠ 0 ∧
  (FrobeniusPowerMatrix p f A).mulVec ![1, (⇑(fb p))^[f] s] = b₀ • ![1, s]

def CrystalFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ f m t A u, IsGenericallyOrdinaryChain p ι f m t A u → ∃ s b₀, IsUnitRootLine p ι f t A s b₀)

def CrystalSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ f m θ c t A u s b₀ b y, IsGenericallyOrdinaryChain p ι f m t A u → IsUnitRootLine p ι f t A s b₀ → IsBoundedMultiplier p ι f m θ c b →
    y ∈ WittDigitsVanishBelow p 0 → dg p y 0 ≠ 0 → b₀ * (⇑(fb p))^[f] y = b * u * y → HasSlopeSeparatedCrystal p ι f b ∧ HasSlopeSeparatedCrystal p ι f (b ^ 2))

def CrystalThirdProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ f m θ c t A u s b₀ b y (ρ : ℚ), IsGenericallyOrdinaryChain p ι f m t A u → IsUnitRootLine p ι f t A s b₀ →
    IsBoundedMultiplier p ι f m θ c b → y ∈ WittDigitsVanishBelow p 0 → dg p y 0 ≠ 0 → b₀ * (⇑(fb p))^[f] y = b * u * y → 1 < ρ →
    ∃ a C, IsEigenSequence p ι f m b ρ 0 a ∧ ¬ IsNullSequence₂ p ι a ∧ ∀ N, HasFiniteLevelUpTo p ι θ C a N)

def FiniteLevelProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ f m θ c (ρ : ℚ), 1 < ρ → ∃ C₀ : ℕ, ∀ b s C, IsBoundedMultiplier p ι f m θ c b →
    IsEigenSequence p ι f m b ρ 0 s → (∀ N, HasFiniteLevelUpTo p ι θ C s N) → ∀ N, HasFiniteLevelUpTo p ι θ C₀ s N)

def MultiplierConstantExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ f m θ c c' j b b' y (ρ : ℚ) a' C, 1 ≤ j → Nat.card κ = p ^ (f * j) →
    IsBoundedMultiplier p ι f m θ c b → IsBoundedMultiplier p ι (f * j) (m * j) θ c' b' → y ∈ WittDigitsVanishBelow p 0 → dg p y 0 = 1 → 1 < ρ →
    ((List.range j).map fun i => (⇑(fb p))^[f * i] b).prod * (⇑(fb p))^[f * j] y = b' * y →
    IsEigenSequence p ι (f * j) (m * j) b' ρ 0 a' → ¬ IsNullSequence₂ p ι a' → (∀ N, HasFiniteLevelUpTo p ι θ C a' N) →
    FiniteLevelEigenSequenceProperty p ι (f * j) (m * j) θ b' ρ a' →
    ∃ a C', IsEigenSequence p ι f m b ρ 0 a ∧ ¬ IsNullSequence₂ p ι a ∧ (∀ N, HasFiniteLevelUpTo p ι θ C' a N) ∧ FiniteLevelEigenSequenceProperty p ι f m θ b ρ a)

def Z3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ f m θ c b (ρ : ℚ) s, IsBoundedMultiplier p ι f m θ c b → 1 < ρ → IsEigenSequence p ι f m b ρ 0 s →
    ∃ s', IsNullSequence₂ p ι (s - s') ∧ IsEigenSequence p ι f m b ρ 0 s' ∧ ∀ I, s' I ∈ RadiusValuationAtLeast p ι 1 0)

def Desc : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (e : κ →+* κ') (g : P →+* P') (W : WittFractionField p P →+* WittFractionField p P') f m θ c j b (ρ : ℚ) a' C,
    p ≠ 2 → (∀ x r, (ι' (g x)).coeff r = e ((ι x).coeff r)) → (∀ x r, dg p (W x) r = g (dg p x r)) →
    Nat.card κ = p ^ (f * j * (p ^ f - 1)) →
    (∀ r s, (ι (dg p b r)).coeff s ^ p ^ (f * j) = (ι (dg p b r)).coeff s) → IsBoundedMultiplier p ι f m θ c b →
    1 < ρ → IsEigenSequence p ι' f m (W b) ρ 0 a' → ¬ IsNullSequence₂ p ι' a' → (∀ N, HasFiniteLevelUpTo p ι' θ C a' N) →
    FiniteLevelEigenSequenceProperty p ι' f m θ (W b) ρ a' → ∃ a, IsEigenSequence p ι f m b ρ 0 a ∧ IsNullSequence₂ p ι' (fun I => W (a I) - a' I) ∧
      (∀ N, HasFiniteLevelUpTo p ι θ C a N) ∧ FiniteLevelEigenSequenceProperty p ι f m θ b ρ a)

end Loc
end G
end PadicSections
