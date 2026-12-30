import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.FrobeniusFixedPlace
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.GeometricFieldData
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Iteration
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Main

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

def P1Set2 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  (∃ x0 : B.HPlace ka K, x0.deg = 1) →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    IsAlgClosed (ClosureConstantField (K := K) p) ∧ CharP (ClosureConstantField (K := K) p) p ∧
    (∀ x : ClosureConstantField (K := K) p, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) ∧
    IsFunField (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) ∧
    ∃ (g d : ℕ) (s : ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
      IsGenus (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) g ∧ 1 ≤ d ∧
      (∀ c : ClosureConstantField (K := K) p, s.σ (algebraMap _ (constantExtensionSubfield p K) c) = algebraMap _ (constantExtensionSubfield p K) (c ^ (p ^ d))) ∧
      ∀ x : constantExtensionSubfield p K, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite

theorem kpow_algebraMap_eq_pow {k N : Type} [Field k] [Field N] [Algebra k N] (p d : ℕ) (s : ConstantPreservingAut₃ k N)
    (hs : ∀ c : k, s.σ (algebraMap k N c) = algebraMap k N (c ^ (p ^ d))) (j : ℕ) (c : k) :
    (FixedPlaceAsymptotics.constantAutPow s j).σ (algebraMap k N c) = algebraMap k N (c ^ (p ^ (d * j))) := by
  rw [FixedPlaceAsymptotics.constantAutPow_apply]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hs, ← pow_mul, ← pow_add, Nat.mul_succ]

theorem finite_orbit_kpow {k N : Type} [Field k] [Field N] [Algebra k N] (s : ConstantPreservingAut₃ k N)
    (horb : ∀ x : N, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) (j : ℕ) (x : N) :
    {y | ∃ m : ℕ, (⇑(FixedPlaceAsymptotics.constantAutPow s j).σ)^[m] x = y}.Finite := by
  refine (horb x).subset ?_
  rintro y ⟨m, rfl⟩
  refine ⟨j * m, ?_⟩
  have : (⇑(FixedPlaceAsymptotics.constantAutPow s j).σ) = (⇑s.σ)^[j] := funext (FixedPlaceAsymptotics.constantAutPow_apply s j)
  rw [this, ← Function.iterate_mul]

theorem algebraMap_mem_valuationSubring_of_pow_char_pow {k N : Type} [Field k] [Field N] [Algebra k N] (p : ℕ)
    (halg : ∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) (hp : p.Prime)
    (V : ValuationSubring N) (c : k) : algebraMap k N c ∈ V := by
  obtain ⟨n, hn, hc⟩ := halg c
  rw [← V.valuation_le_one_iff]
  by_contra h
  push Not at h
  have h2 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have h3 : V.valuation (algebraMap k N c) ^ (p ^ n) = V.valuation (algebraMap k N c) := by
    rw [← map_pow, ← map_pow, hc]
  have h4 : V.valuation (algebraMap k N c) ^ 1 < V.valuation (algebraMap k N c) ^ (p ^ n) :=
    pow_lt_pow_right₀ h h2
  rw [pow_one, h3] at h4
  exact lt_irrefl _ h4

theorem constantExtensionFrobeniusData_of_without_place (hS : P1Set2) : ConstantExtensionFrobeniusData := by
  intro p hp ka K _ _ _ _ _ hK hx
  let := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hac, hch, halg, hF, g, d, s, hg, hd, hs, horb⟩ := hS p hp ka K hK hx
  have := hac; have := hch
  obtain ⟨j, hj, x0, hx0⟩ := exists_place_fixed_by_frobenius_iterate PadicSections.w1_holds p hp _ _ halg hF g hg d hd s hs horb
  refine ⟨hac, hch, halg, hF, g, d * j, FixedPlaceAsymptotics.constantAutPow s j, x0, hg, Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega)), kpow_algebraMap_eq_pow p d s hs j, finite_orbit_kpow s horb j, ?_, ?_⟩
  · rw [FixedPlaceAsymptotics.push_constantAutPow]; exact hx0
  · exact tGen_deg_one _ _ hac hF (algebraMap_mem_valuationSubring_of_pow_char_pow p halg hp) x0

end FunctionFieldLFunctionRoots
end G
end PadicSections
