import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Characters
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def WildEigenlines (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ 1 ≤ m0 ∧ m0 ≤ m ∧ ((p : ZMod q) = -1) ∧
  Dt ^ (q ^ m) = 1 ∧ (∀ γ, Dt * ρ γ = ρ γ * Dt) ∧ IsPrimitiveRoot ζ (q ^ m) ∧
  (∀ (j : ZMod (q ^ m)) (i : Fin d), W_high q m m0 j →
    PadicAlgClMatrix Dt *ᵥ w j i = ζ ^ j.val • w j i) ∧
  (∀ (j : ZMod (q ^ m)) (i : Fin d), W_high q m m0 j → ∀ σ : P,
    PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i) ∧
  LinearIndependent (PadicAlgCl p)
    (fun x : {j : ZMod (q ^ m) // W_high q m m0 j} × Fin d => w x.1.1 x.2) ∧
  LinearIndependent (PadicAlgCl p)
    (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2) ∧
  (∀ j : ZMod (q ^ m), W_high q m m0 j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
    v ∈ Submodule.span (PadicAlgCl p) (Set.range (w j))) ∧
  (∀ j : ZMod (q ^ m), ¬ W_high q m m0 j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
    ∀ σ : P, PadicAlgClMatrix (ρ σ) *ᵥ v = v) ∧
  (∀ i σ, (κ i σ) ^ (q ^ m) = 1) ∧
  (ρ '' (P : Set (AbsGaloisGroup k))).Finite ∧ Nat.Coprime (Nat.card (ρ '' (P : Set (AbsGaloisGroup k)))) p ∧
  (∀ σ : P, χ σ = 1) ∧
  ∃ (h₀ : AbsGaloisGroup k) (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₀ A₀ ∧
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u, L9_ext u ∈ PrimitiveSubmodule q m d w → A₀ *ᵥ u = c • u

def WildDataFromFourIndependence : Prop :=
  ∀ (p q d : ℕ) [Fact p.Prime] [Fact q.Prime] (x : Fin d → ℂ_[q]) (c₁ : ℤ), 4 ≤ d →
    (∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) → q ≠ p →
    ∃ M₁ : ℕ, ∀ m, M₁ ≤ m → ∀ (g : ℕ) (k : Type) [Field k]
      (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
      (m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
      (P : Subgroup (AbsGaloisGroup k)) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
      (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
      WildEigenlines p g k ρ χ q m m0 Dt ζ P d κ w → CharacterKummerBound q κ x ((m : ℤ) - c₁) →
      WildOut p g k ρ χ q m m0 Dt ζ P d κ w

theorem wildDataFromFourIndependence_of_characterConditions (hC : PrimitiveCombinationLowerBound) (hS : IndependentAtMostFourOfFour) (hOK : KummerCharacterOrderLowerBound) (hW2 : SecondCharacterConditionOfNontrivial)
    (hOC : CharacterValueOrderCondition) (hPO : OrderModPrimePowerGeThree) : WildDataFromFourIndependence := by
  intro p q d _ _ x c₁ hd hx hqp
  have hq : q.Prime := Fact.out
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc⟩ := hC q d x (hS q d x hd hx)
  have hndvd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  obtain ⟨k₀, hk₀⟩ := hPO p q hq hp.two_le hndvd
  refine ⟨(max (c + c₁) 0).toNat + 1 + k₀, fun m hm g k _ ρ χ m0 Dt ζ P κ w hL hK => ?_⟩
  obtain ⟨hq', hq2, hqp', hm0, hm0m, hpq, hDt1, hDt2, hζ, hl1, hl2, hli, hli', hsp, hlow, hκn,
    hfin, hcop, hχP, hSS⟩ := hL
  have hK0 : (0 : ℤ) ≤ max (c + c₁) 0 := le_max_right _ _
  have hK1 : c + c₁ ≤ max (c + c₁) 0 := le_max_left _ _
  have hKt : (((max (c + c₁) 0).toNat : ℕ) : ℤ) = max (c + c₁) 0 := Int.toNat_of_nonneg hK0
  set s := m - ((max (c + c₁) 0).toNat + 1) with hs
  have hsm : s < m := by omega
  have hsB : (s : ℤ) + c ≤ (m : ℤ) - c₁ := by
    have : ((max (c + c₁) 0).toNat + 1 + s : ℕ) = m := by omega
    have h' : (((max (c + c₁) 0).toNat + 1 + s : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast this
    push_cast at h'
    omega
  have hcB : c ≤ (m : ℤ) - c₁ := by
    have : (0 : ℤ) ≤ s := Int.natCast_nonneg s
    omega
  have hLW : FourCharacterProductNontrivial q κ := fourCharacterProductNontrivial_of_kummerBound hc hK hcB
  have hOrd : CharacterOrderGtPrimePow q s κ := hOK P (PadicAlgCl p)ˣ q d κ x ((m : ℤ) - c₁) c s hc hK hsB
  have hm1 : 1 ≤ m := le_trans hm0 hm0m
  have hW2' : CharacterUnitPowersDistinct q m κ := hW2 P (PadicAlgCl p)ˣ d q m κ hq hm1 hLW
  have hpo : 3 ≤ orderOf (p : ZMod (q ^ (s + 1))) := hk₀ (s + 1) (by omega)
  have hOC' := hOC P (PadicAlgCl p) d q m s p κ hq hsm hκn hOrd hpo
  exact ⟨hq', hq2, hqp', hm0, hm0m, hpq, hDt1, hDt2, hζ, hl1, hl2, hli, hli', hsp, hlow,
    fun n hn hn' => hLW n hn hn', hW2', hκn, hOC', hfin, hcop, hχP, hSS⟩

end Y
end PadicSections
