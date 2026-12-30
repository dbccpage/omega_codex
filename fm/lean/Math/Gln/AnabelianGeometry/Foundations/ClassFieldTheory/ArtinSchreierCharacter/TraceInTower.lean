import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.IntegralFunctionsConstant

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem sum_range_mul_eq_sum_range_sum_range {M : Type} [AddCommMonoid M] (g : ℕ → M) (f d : ℕ) :
    ∑ k ∈ Finset.range (f * d), g k = ∑ i ∈ Finset.range f, ∑ j ∈ Finset.range d, g (f * j + i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]

theorem absoluteTraceTower_holds : AbsoluteTraceTower := by
  intro p hp ka K _ _ _ _ _ hK x f hf n hn
  have : Fact p.Prime := ⟨hp⟩
  let := PlaceResidueAlgebra x
  obtain ⟨-, -, -, -, -, -, hdeg, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hka0 : Nat.card ka ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  have hLc : Nat.card (IsLocalRing.ResidueField x.1) = Nat.card ka ^ x.deg := (hdeg x).2
  have : Finite (IsLocalRing.ResidueField x.1) :=
    Nat.finite_of_card_ne_zero (by rw [hLc]; exact pow_ne_zero _ hka0)
  have : Module.Finite ka (IsLocalRing.ResidueField x.1) := Module.Finite.of_finite
  have hcard : Nat.card (IsLocalRing.ResidueField x.1) =
      Nat.card ka ^ Module.finrank ka (IsLocalRing.ResidueField x.1) := Module.natCard_eq_pow_finrank
  have := Fintype.ofFinite ka
  obtain ⟨fq, -, hq⟩ := FiniteField.card ka p
  have hq' : Nat.card ka = p ^ (fq : ℕ) := by rw [Nat.card_eq_fintype_card, hq]
  have : CharP (IsLocalRing.ResidueField x.1) p :=
    charP_of_injective_algebraMap (algebraMap ka (IsLocalRing.ResidueField x.1)).injective p
  apply (algebraMap ka (IsLocalRing.ResidueField x.1)).injective
  rw [map_natCast, hn, map_sum]
  simp only [map_pow]
  unfold residueTraceAtPlace asTr
  rw [dif_pos hf, dif_pos hf, FiniteField.algebraMap_trace_eq_sum_pow, hcard, hq', ← pow_mul,
    Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt, sum_range_mul_eq_sum_range_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
