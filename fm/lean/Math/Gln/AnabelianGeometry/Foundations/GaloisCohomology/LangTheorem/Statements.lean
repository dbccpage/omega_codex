import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidueRestricted
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DegreeExistence

noncomputable section

namespace PadicSections
namespace G

def FrobeniusPowerExtends₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (S : Finset (HE.Cl K')) (h : HE.GK K') (e : ℕ),
    (∀ y ∈ HE.kSet (K := K') p, y ∈ IntermediateField.adjoin K' (S : Set (HE.Cl K')) →
      h y = y ^ (p ^ e)) →
    ∃ g : HE.GK K', (∀ x ∈ S, g x = h x) ∧ ∀ y ∈ HE.kSet (K := K') p, g y = y ^ (p ^ e)

def AdjoinConstantsFiniteField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (S : Finset (HE.Cl K')), ∃ d : ℕ, 1 ≤ d ∧
      (∀ y ∈ HE.kSet (K := K') p, y ∈ IntermediateField.adjoin K' (S : Set (HE.Cl K')) →
        y ^ (p ^ d) = y) ∧
      (∀ g : HE.GK K', (∀ x ∈ S, g x = x) → ∀ y : HE.Cl K', y ^ (p ^ d) = y → g y = y)

def StabilizerContainsFiniteFixer : Prop :=
  ∀ (K' E : Type) [Field K'] [Field E] (th : HE.GK K' →* HE.GK E), Continuous th →
    ∀ w : HE.Cl E, ∃ S : Finset (HE.Cl K'), ∀ g : HE.GK K', (∀ x ∈ S, g x = x) → th g w = w

def DvdOfFiniteSubfieldLe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (d i : ℕ), 1 ≤ d →
    (∀ y : HE.Cl K, y ^ (p ^ d) = y → y ^ (p ^ i) = y) → d ∣ i

namespace LangConstantLemmas

variable {K : Type} [Field K] {p : ℕ}

theorem kzero (hp : p.Prime) : (0 : HE.Cl K) ∈ HE.kSet (K := K) p :=
  ⟨1, le_rfl, zero_pow (pow_ne_zero _ hp.ne_zero)⟩

theorem one_mem_constants₂ : (1 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, one_pow _⟩

theorem mul_mem_constants₂ {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, ScalingByConstants.iter hxa b, mul_comm a b, ScalingByConstants.iter hyb a]

theorem inv_mem_constants {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : x⁻¹ ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  exact ⟨a, ha, by rw [inv_pow, hxa]⟩

theorem div_mem_constants {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x / y ∈ HE.kSet (K := K) p := by
  rw [div_eq_mul_inv]; exact mul_mem_constants₂ hx (inv_mem_constants hy)

theorem pow_mem_constants₂ {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (n : ℕ) : x ^ n ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  exact ⟨a, ha, by rw [← pow_mul, mul_comm, pow_mul, hxa]⟩

theorem map_mem_constants₄ (g : HE.GK K) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) :
    g x ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  exact ⟨a, ha, by rw [← map_pow, hxa]⟩

theorem pow_eq_pow_mod_of_pow_eq_one₃ {L : Type} [Monoid L] {z : L} {n : ℕ} (hz : z ^ n = 1) (a : ℕ) : z ^ a = z ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hz, one_pow, one_mul]

theorem root_of_unity_mem_constants (hp : p.Prime) {z : HE.Cl K} {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) (hz : z ^ n = 1) :
    z ∈ HE.kSet (K := K) p := by
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  have ht : 1 ≤ Nat.totient n := Nat.totient_pos.2 hn
  refine ⟨Nat.totient n, ht, ?_⟩
  have hmod : p ^ Nat.totient n % n = 1 % n := Nat.ModEq.pow_totient hcop
  rw [pow_eq_pow_mod_of_pow_eq_one₃ hz, hmod, ← pow_eq_pow_mod_of_pow_eq_one₃ hz, pow_one]

end LangConstantLemmas
end G
end PadicSections
