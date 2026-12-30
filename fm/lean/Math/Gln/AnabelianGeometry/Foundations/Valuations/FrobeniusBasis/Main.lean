import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.InverseFrobeniusLinearMaps

noncomputable section

namespace PadicSections
namespace G
namespace LocalInverseFrobeniusLinear

open FrobeniusVectorSpace PowerBasisCoordinates

theorem single_sum {K : Type} [Field K] {p : ℕ} [NeZero p] (y : K) (j : Fin p) (c : K) :
    ∑ i, (Pi.single j c : Fin p → K) i ^ p * y ^ (i : ℕ) = c ^ p * y ^ (j : ℕ) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_pow (NeZero.ne p), zero_mul]
  · simp

theorem gen_ne_zero {p : ℕ} [Fact p.Prime] [NeZero p] {K : Type} [Field K] [CharP K p] (Dq : PsiSemilinearData.Dat K p)
    (hsi : ∀ x, Dq.si x = x ^ p) (v : ValuationSubring K) {t : K} (ht : InverseFrobeniusLinearOrders.OrdOne v t)
    (hres : Finite (IsLocalRing.ResidueField v)) : t ≠ 0 := by
  intro ht0
  have hmax : ∀ a : K, v.valuation a < 1 → a = 0 := by
    intro a ha
    have := ht.2 a ha
    rw [ht0, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_antisymm this zero_le')
  have hall : ∀ x : K, x ∈ v := by
    intro x
    by_cases hx : v.valuation x ≤ 1
    · exact v.mem_of_valuation_le_one x hx
    · push Not at hx
      have : v.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
      have h2 := hmax _ this
      rw [inv_eq_zero] at h2
      rw [h2]; exact v.zero_mem
  let f : K → IsLocalRing.ResidueField v := fun x => IsLocalRing.residue v ⟨x, hall x⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : IsLocalRing.residue v (⟨a, hall a⟩ - ⟨b, hall b⟩) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 hab
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
    exact sub_eq_zero.1 (hmax _ h1)
  have : Finite K := Finite.of_injective f hf
  obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.1 (frobenius_inj K p)) Dq.y
  rw [frobenius_def] at hr
  have hp1 := (Fact.out : p.Prime).one_lt
  let i1 : Fin p := ⟨1, hp1⟩
  have hne : (0 : Fin p) ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
  have heq := Dq.dec.1 (a₁ := Pi.single 0 r) (a₂ := Pi.single i1 1) (by
    simp only [hsi]
    rw [single_sum, single_sum, hr, one_pow, one_mul]
    simp [i1])
  have := congrFun heq i1
  rw [Pi.single_eq_of_ne hne.symm, Pi.single_eq_same] at this
  exact zero_ne_one this

end LocalInverseFrobeniusLinear

namespace InverseFrobeniusLinearOrders

theorem loc_holds : Loc := by
  intro p _ _ K _ _ Dq hsi v t ht hdisc hres ps' hps hne
  have ht0 := LocalInverseFrobeniusLinear.gen_ne_zero Dq hsi v ht hres
  have hb : Function.Bijective (PowerBasisCoordinates.FrobeniusPowerBasisMap p t) := by
    apply FrobeniusSpaceDimension.bij_of_inj Dq hsi
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h := congrArg FrobeniusVectorSpace.un ha
    rw [FrobeniusVectorSpace.unwrap_zero] at h
    exact FrobeniusBasisNoCancellation.inj v ht ht0 hdisc a h
  exact InverseFrobeniusLinearMap.core v ht ht0 hdisc Dq hsi hb ps' hps hne

end InverseFrobeniusLinearOrders
end G
end PadicSections
