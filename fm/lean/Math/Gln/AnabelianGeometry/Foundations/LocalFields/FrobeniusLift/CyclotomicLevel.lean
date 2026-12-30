import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.RootOfUnityConjugate
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel
open Polynomial IntermediateField PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def PrimeToFactorial (l n : ℕ) : ℕ := ∏ N ∈ (Finset.range (n + 1)).filter (fun N => 0 < N ∧ ¬ l ∣ N), N

theorem cyclotomicLevel_pos (n : ℕ) : 0 < PrimeToFactorial l n := Finset.prod_pos fun N hN => (Finset.mem_filter.mp hN).2.1

theorem not_dvd_cyclotomicLevel (n : ℕ) : ¬ l ∣ PrimeToFactorial l n := by
  intro h
  obtain ⟨N, hN, hd⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.mp (Fact.out : l.Prime)) _).mp h
  exact (Finset.mem_filter.mp hN).2.2 hd

theorem dvd_primeToFactorial {N : ℕ} (h0 : 0 < N) (hl : ¬ l ∣ N) : N ∣ PrimeToFactorial l N :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), h0, hl⟩)

theorem cyclotomicLevel_dvd_of_le {a b : ℕ} (h : a ≤ b) : PrimeToFactorial l a ∣ PrimeToFactorial l b := by
  apply Finset.prod_dvd_prod_of_subset
  intro N hN
  rw [Finset.mem_filter] at hN ⊢
  exact ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hN.1) (by omega)), hN.2⟩

instance (n : ℕ) : NeZero ((PrimeToFactorial l n : ℕ) : ℂ_[l]) := ⟨by exact_mod_cast (cyclotomicLevel_pos (l := l) n).ne'⟩

def θ (l : ℕ) [Fact l.Prime] (n : ℕ) : ℂ_[l] := Classical.choose (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] (PrimeToFactorial l n))

theorem hθ (n : ℕ) : IsPrimitiveRoot (θ l n) (PrimeToFactorial l n) :=
  Classical.choose_spec (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] (PrimeToFactorial l n))

abbrev E (l : ℕ) [Fact l.Prime] (n : ℕ) : IntermediateField ℚ_[l] ℂ_[l] := ℚ_[l]⟮θ l n⟯

theorem root_mem {n : ℕ} {x : ℂ_[l]} (hx : x ^ PrimeToFactorial l n = 1) : x ∈ E l n := by
  haveI : NeZero (PrimeToFactorial l n) := ⟨(cyclotomicLevel_pos n).ne'⟩
  obtain ⟨a, -, ha⟩ := (hθ n).eq_pow_of_pow_eq_one hx
  rw [← ha]; exact pow_mem (mem_adjoin_simple_self _ _) a

theorem pow_primeToFactorial_eq_one_of_le {a b : ℕ} (h : a ≤ b) {x : ℂ_[l]} (hx : x ^ PrimeToFactorial l a = 1) : x ^ PrimeToFactorial l b = 1 := by
  obtain ⟨c, hc⟩ := cyclotomicLevel_dvd_of_le (l := l) h
  rw [hc, pow_mul, hx, one_pow]

theorem mono : Monotone (E l) := fun a b h =>
  adjoin_simple_le_iff.mpr (root_mem (pow_primeToFactorial_eq_one_of_le h (hθ a).pow_eq_one))

theorem hint (n : ℕ) : IsIntegral ℚ_[l] (θ l n) := by
  refine ⟨X ^ PrimeToFactorial l n - 1, ?_, ?_⟩
  · simpa using monic_X_pow_sub_C (1 : ℚ_[l]) (cyclotomicLevel_pos (l := l) n).ne'
  · simp [(hθ n).pow_eq_one]

theorem haroots (n : ℕ) : θ l n ^ l ∈ (minpoly ℚ_[l] (θ l n)).aroots ℂ_[l] :=
  mem_aroots.mpr ⟨minpoly.ne_zero (hint n),
    RootOfUnityConjugate.conj (PrimeToFactorial l n) (cyclotomicLevel_pos n) (not_dvd_cyclotomicLevel n) _ (hθ n).pow_eq_one⟩

def fE (n : ℕ) : E l n →ₐ[ℚ_[l]] ℂ_[l] := (algHomAdjoinIntegralEquiv ℚ_[l] (hint n)).symm ⟨_, haroots n⟩

theorem fE_eq_pow_of_pow_eq_one (n : ℕ) (x : E l n) (hx : (x : ℂ_[l]) ^ PrimeToFactorial l n = 1) : fE n x = (x : ℂ_[l]) ^ l := by
  haveI : NeZero (PrimeToFactorial l n) := ⟨(cyclotomicLevel_pos n).ne'⟩
  obtain ⟨a, -, ha⟩ := (hθ n).eq_pow_of_pow_eq_one hx
  have hx' : x = (AdjoinSimple.gen ℚ_[l] (θ l n)) ^ a := Subtype.ext (by rw [← ha]; rfl)
  rw [hx', map_pow, fE, algHomAdjoinIntegralEquiv_symm_apply_gen]
  show (θ l n ^ l) ^ a = ((AdjoinSimple.gen ℚ_[l] (θ l n) ^ a : E l n) : ℂ_[l]) ^ l
  rw [SubmonoidClass.coe_pow, AdjoinSimple.coe_gen, ← pow_mul, ← pow_mul, mul_comm]

end PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel
