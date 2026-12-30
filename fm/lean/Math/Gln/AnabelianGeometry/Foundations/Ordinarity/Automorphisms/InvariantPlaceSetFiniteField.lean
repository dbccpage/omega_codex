import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.InvariantPlaceSet
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.TorsionPlacesFiniteCharZero
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField

namespace PadicSections
namespace O
open PadicSections.B

theorem autInvariantPlaceSet_of_finiteTorsionPlacesAlgebraic (q : ℕ) (hB : PadicSections.V.CurveBasicProperties.{0}) (hC : AutInvariantCanonicalClass.{0})
    (hT : DegreeZeroDivisorTorsion.{0} q) (hTF : FiniteTorsionPlacesAlgebraic) : AutInvariantPlaceSet.{0} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2
  obtain ⟨-, -, -, -, hinf, hdeg, -⟩ := hB k F hF
  obtain ⟨K, hKd, hKβ⟩ := hC k F hF g hg
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, (m : ℤ) = 2 * g - 2 := ⟨(2 * g - 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hm0 : 0 < m := by omega
  have hE : ∀ P : HPlace k F, ∃ N : ℕ, 0 < N ∧ P ∈ CanonicalTorsionPlaces K m N := by
    intro P
    apply hT k F hq hk hF
    have e : HDiv.deg (m • Finsupp.single P (1 : ℤ) - K) =
        degHom k F (m • Finsupp.single P (1 : ℤ) - K) := rfl
    rw [e, map_sub, map_nsmul]
    change m • HDiv.deg (Finsupp.single P (1 : ℤ)) - HDiv.deg K = 0
    rw [divisor_deg_single_eq_mul, hdeg P, hKd, nsmul_eq_mul, hm']
    simp
  choose Nf hNf0 hNf using hE
  have : Infinite (HPlace k F) := hinf
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (HPlace k F) (2 * g + 3).toNat
  have hSc : (S.card : ℤ) = 2 * g + 3 := by rw [hS]; exact Int.toNat_of_nonneg (by omega)
  have hN0 : 0 < ∏ P ∈ S, Nf P := Finset.prod_pos fun P _ => hNf0 P
  have hSin : ∀ P ∈ S, P ∈ CanonicalTorsionPlaces K m (∏ P ∈ S, Nf P) := by
    intro P hP
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Nf hP
    have h := nsmul_mem (show Nf P • (m • Finsupp.single P (1 : ℤ) - K) ∈ Prin k F from hNf P) c
    change (∏ P ∈ S, Nf P) • (m • Finsupp.single P (1 : ℤ) - K) ∈ Prin k F
    rw [hc, mul_comm, mul_smul]
    exact h
  obtain ⟨P0, hP0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hfin := finite_canonicalTorsionPlaces K m _ P0
    (hTF k F (isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hk) hF g hg (by omega) P0 _ (Nat.mul_pos hN0 hm0)) (hSin P0 hP0)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · have hsub : S ⊆ hfin.toFinset := fun P hP => hfin.mem_toFinset.2 (hSin P hP)
    have := Finset.card_le_card hsub
    omega
  · intro β _ V hV
    rw [Set.Finite.mem_toFinset] at hV ⊢
    exact push_mem_canonicalTorsionPlaces K m _ β (hKβ β ‹_›) V hV

end O
end PadicSections
