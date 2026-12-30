import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.InvariantDivisorZeta.EffectiveDivisors

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem finite_grdEff (h1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F)
    (hfix : ∀ r : ℕ, 1 ≤ r → {P : HPlace k F | (HPlace.push s)^[r] P = P}.Finite)
    (S : HDiv k F) (N : ℕ) : (grdEff s S N).Finite := by
  classical
  have hT : {P : HPlace k F | ∃ r, 1 ≤ r ∧ r ≤ N ∧ (HPlace.push s)^[r] P = P}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.Icc 1 N).finite_toSet
      fun r hr => hfix r (Finset.mem_Icc.1 hr).1) ?_
    rintro P ⟨r, h1, h2, h3⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩)) h3
  refine Set.Finite.subset (hT.toFinset.finsupp fun _ => Finset.Icc (0 : ℤ) N).finite_toSet ?_
  intro E hE
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  refine ⟨fun P hP => ?_, fun P _ => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact exists_push_iterate_eq_self_of_ne_zero h1 s S N E hE P (Finsupp.mem_support_iff.1 hP)
  · obtain ⟨hnn, _, _, hdeg⟩ := hE
    rw [Finset.mem_Icc]
    refine ⟨hnn P, ?_⟩
    by_cases hP : E P = 0
    · rw [hP]; exact_mod_cast Nat.zero_le N
    · have hmem : P ∈ E.support := Finsupp.mem_support_iff.2 hP
      have := Finset.single_le_sum (f := fun V => E V) (fun V _ => hnn V) hmem
      rw [← deg_eq_sum_support_of_deg_one h1, hdeg] at this
      exact this

theorem grdEff_zero (h1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (S : HDiv k F) :
    grdEff s S 0 = {0} := by
  ext E
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnn, _, _, hdeg⟩
    exact divisor_eq_zero_of_nonneg_of_deg_zero h1 E hnn (by exact_mod_cast hdeg)
  · rintro rfl
    refine ⟨fun _ => le_rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
    simp [HDiv.deg]

theorem coeff_zero_grdZeta (h1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (H : F) : PowerSeries.coeff 0 (grdZeta s S H) = 1 := by
  unfold grdZeta
  rw [PowerSeries.coeff_mk, grdEff_zero h1, finsum_mem_singleton]
  simp

theorem grdEff_eq_empty (h1 : ∀ V : HPlace k F, V.deg = 1) (s : ConstantPreservingAut₃ k F) (S : HDiv k F) (M : ℕ)
    (hE : ∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P)
    (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M) : grdEff s S m = ∅ := by
  ext E
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hne : E ≠ 0 := by
    rintro rfl
    have := hmem.2.2.2
    simp [HDiv.deg] at this
    omega
  obtain ⟨P, hP⟩ := Finsupp.ne_iff.1 hne
  rw [Finsupp.coe_zero, Pi.zero_apply] at hP
  obtain ⟨r, hr1, hrm, hr⟩ := exists_push_iterate_eq_self_of_ne_zero h1 s S m E hmem P hP
  have hSP : S P = 0 := by
    by_contra h
    exact hP (hmem.2.2.1 P h)
  exact hE P hSP r hr1 (by omega) hr

theorem zetaTrivial_holds : ZetaTrivialOfNoFixedPlace := by
  intro k F _ _ _ _ p a s C hset S D H hadm M hE
  obtain ⟨-, -, -, -, -, h1, -⟩ := V.CBaseT_base k F hset.2.2.2.1
  ext m
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_one]
  by_cases hm0 : m = 0
  · subst hm0; simp [coeff_zero_grdZeta h1]
  · rw [if_neg hm0]
    split_ifs with hmM
    · unfold grdZeta
      rw [PowerSeries.coeff_mk, grdEff_eq_empty h1 s S M hE m (by omega) (by omega),
        finsum_mem_empty]
    · rfl

end G
end PadicSections
