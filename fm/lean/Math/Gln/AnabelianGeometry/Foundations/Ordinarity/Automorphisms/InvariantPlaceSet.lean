import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.InvariantPlaceSetStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_single_eq_mul (P : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single P n) = n * P.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_single_index (zero_mul _)

theorem divisor_push_single_eq (β : ConstantPreservingAut₃ k F) (P : HPlace k F) (n : ℤ) :
    HDiv.push β (Finsupp.single P n) = Finsupp.single (HPlace.push β P) n := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_single

def CanonicalTorsionPlaces (K : HDiv k F) (m N : ℕ) : Set (HPlace k F) :=
  {P | N • (m • Finsupp.single P (1 : ℤ) - K) ∈ Prin k F}

theorem finite_canonicalTorsionPlaces (K : HDiv k F) (m N : ℕ) (P0 : HPlace k F)
    (hTF : {P : HPlace k F |
      (N * m) • (Finsupp.single P (1 : ℤ) - Finsupp.single P0 1) ∈ Prin k F}.Finite)
    (hP0 : P0 ∈ CanonicalTorsionPlaces K m N) : (CanonicalTorsionPlaces K m N).Finite := by
  refine hTF.subset fun P hP => ?_
  simp only [CanonicalTorsionPlaces, Set.mem_ofPred_eq] at hP hP0
  have h := sub_mem hP hP0
  have e : (N * m) • (Finsupp.single P (1 : ℤ) - Finsupp.single P0 1) =
      N • (m • Finsupp.single P (1 : ℤ) - K) - N • (m • Finsupp.single P0 (1 : ℤ) - K) := by
    rw [← smul_sub, sub_sub_sub_cancel_right, ← smul_sub, mul_smul]
  rw [Set.mem_ofPred_eq, e]
  exact h

theorem push_mem_canonicalTorsionPlaces (K : HDiv k F) (m N : ℕ) (β : ConstantPreservingAut₃ k F)
    (hK : HDiv.push β K - K ∈ Prin k F) (P : HPlace k F) (hP : P ∈ CanonicalTorsionPlaces K m N) :
    HPlace.push β P ∈ CanonicalTorsionPlaces K m N := by
  have h1 := push_mem_Prin β hP
  rw [map_nsmul, map_sub, map_nsmul, divisor_push_single_eq] at h1
  have e : N • (m • Finsupp.single (HPlace.push β P) (1 : ℤ) - K) =
      N • (m • Finsupp.single (HPlace.push β P) (1 : ℤ) - HDiv.push β K) +
        N • (HDiv.push β K - K) := by
    rw [← smul_add]
    congr 1
    abel
  change N • (m • Finsupp.single (HPlace.push β P) (1 : ℤ) - K) ∈ Prin k F
  rw [e]
  exact add_mem h1 (nsmul_mem hK N)

end

theorem autInvariantPlaceSet_of_finiteTorsionPlaces (q : ℕ) (hB : PadicSections.V.CurveBasicProperties.{u}) (hC : AutInvariantCanonicalClass.{u})
    (hT : DegreeZeroDivisorTorsion.{u} q) (hTF : FiniteTorsionPlaces.{u}) : AutInvariantPlaceSet.{u} q := by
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
    (hTF k F hF g hg (by omega) P0 _ (Nat.mul_pos hN0 hm0)) (hSin P0 hP0)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · have hsub : S ⊆ hfin.toFinset := fun P hP => hfin.mem_toFinset.2 (hSin P hP)
    have := Finset.card_le_card hsub
    omega
  · intro β _ V hV
    rw [Set.Finite.mem_toFinset] at hV ⊢
    exact push_mem_canonicalTorsionPlaces K m _ β (hKβ β ‹_›) V hV

end O
end PadicSections
