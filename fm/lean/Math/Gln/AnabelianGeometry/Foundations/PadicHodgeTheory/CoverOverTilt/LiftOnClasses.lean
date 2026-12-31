import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.CompatibleSystems
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.Existence
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_algebraMap_eq_one_of_pow_sq_eq_self {l : ℕ} [Fact l.Prime] {κ B : Type} [Field κ] [NormedField B] [Algebra κ B]
    (x : κ) (hx : x ≠ 0) (hq : x ^ l ^ 2 = x) : ‖algebraMap κ B x‖ = 1 := by
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  set y := algebraMap κ B x
  have hy : y ≠ 0 := fun h => hx ((map_eq_zero_iff _ (algebraMap κ B).injective).1 h)
  have hyq : y ^ l ^ 2 = y := by rw [← map_pow, hq]
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hl4 : 4 ≤ l ^ 2 := by nlinarith
  have e : l ^ 2 = (l ^ 2 - 1) + 1 := by omega
  have h1 : ‖y‖ ^ (l ^ 2 - 1) * ‖y‖ = 1 * ‖y‖ := by
    rw [← pow_succ, ← e, ← norm_pow, hyq, one_mul]
  have h2 : ‖y‖ ^ (l ^ 2 - 1) = 1 := mul_right_cancel₀ hpos.ne' h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h2

theorem norm_two_eq_one_of_charP {l : ℕ} [Fact l.Prime] {B : Type} [NormedField B] [IsUltrametricDist B] [CharP B l]
    (hl : l ≠ 2) : ‖(2 : B)‖ = 1 := by
  obtain ⟨k, hk⟩ := (Fact.out : l.Prime).odd_of_ne_two hl
  have e : (2 : B) * ((k + 1 : ℕ) : B) = 1 := by
    have : ((l : ℕ) : B) = 0 := CharP.cast_eq_zero B l
    rw [hk] at this; push_cast at this ⊢; linear_combination this
  have h1 := IsUltrametricDist.norm_natCast_le_one B 2
  have h2 := IsUltrametricDist.norm_natCast_le_one B (k + 1)
  have h3 : ‖(2 : B)‖ * ‖((k + 1 : ℕ) : B)‖ = 1 := by rw [← norm_mul, e, norm_one]
  push_cast at h1
  nlinarith [norm_nonneg (2 : B), norm_nonneg ((k + 1 : ℕ) : B)]

section D
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O}

theorem exists_eq_class_pt_of_mem_filtration (hN1 : N1) (C : PolarGapLaurentChart D S K) (hΓ : D.Γ = {(0, 0)}) {ρ : ℝ} (hρ : 0 ≤ ρ) {g : C.toCe.Q}
    (hg : g ∈ C.toCe.G ρ) : ∃ w : S, ‖w‖ < 1 ∧ ‖w‖ ≤ ρ ∧ g = C.toCe.cl (C.pt 0 w) := by
  obtain ⟨z, hz, hz1, hzr, rfl⟩ := (((hN1 K C.toCe).2.2 ρ hρ).1 g).mp hg
  obtain ⟨hpos, polarization_condition⟩ := ((C.ft z).2.2.2).mp hz
  refine ⟨-(C.co z 0 (-1)), ?_, ?_, ?_⟩
  · rw [norm_neg]; exact lt_of_le_of_lt (singleDisc_norm_coeff_le C.toLr z 0 (-1)) hz1
  · rw [norm_neg]; exact (singleDisc_norm_coeff_le C.toLr z 0 (-1)).trans hzr
  · congr 1
    rw [pt_eq_one_sub_const_mul_monomial C.toLr]
    apply singleDisc_ext C.toLr
    intro i
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, singleDisc_coeff_one, coeff_const_mul_single_disc, coeff_discMonomial₂]
    rcases lt_trichotomy i (-1) with h | rfl | h
    · have hm : (((-i - 1).toNat : ℕ) : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      have hp := polarization_condition (0, (-i - 1).toNat) (by
        rw [hΓ, Finset.mem_singleton, Prod.mk.injEq, not_and]
        intro _ h0; rw [h0] at hm; simp at hm; omega)
      simp only [po] at hp
      have hi : (-(((-i - 1).toNat : ℤ) + 1)) = i := by omega
      rw [hi] at hp
      simp [hp, show i ≠ 0 by omega, show i ≠ -1 by omega]
    · simp
    · have := hpos 0 i (by omega)
      simp [this, show i ≠ -1 by omega]

theorem co_pt_zero (C : PolarGapLaurentChart D S K) (w : S) (i : ℤ) :
    C.co (C.pt 0 w) 0 i = (if i = -1 then -w else 0) + (if i = 0 then 1 else 0) := by
  have e : C.pt 0 w = (C.pt 0 w - 1) + 1 := by ring
  rw [e, map_add, Pi.add_apply, Pi.add_apply, coeff_pt_sub_one, singleDisc_coeff_one C.toLr]

theorem lift_sub_class_pt_mem_filtration {S' K' : Type} [NormedField S'] [NormedCommRing K'] [IsUltrametricDist S'] {l : ℕ}
    (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') {ρ : ℝ} (hs : IsApproximateHom s ρ) (ψ : C.toCe.Z l →+ C'.toCe.Z l)
    (hL : C.LiftsCoefficientMap C' s ρ ψ) (x : C.toCe.Z l) (n : ℕ) {w : S} (hw : ‖w‖ < 1)
    (hx : C.toCe.at x n = C.toCe.cl (C.pt 0 w)) :
    C'.toCe.at (ψ x) n - C'.toCe.cl (C'.pt 0 (s w)) ∈ C'.toCe.G ρ := by
  refine hL x n _ _ (lt_of_le_of_lt (norm_pt_sub_one_le₂ C.toLr 0 w) hw) hx fun j i => ?_
  rw [fin_zero_add_one_eq_zero₂ j, co_pt_zero, co_pt_zero]
  have hw1 : ‖w‖ ≤ 1 := hw.le
  have h0 : ‖s 0‖ ≤ ρ := by
    have := (hs.2 0 0 (by simp) (by simp)).2.1
    simpa using this
  by_cases h1 : i = -1
  · subst h1
    simp only [if_true, show (-1 : ℤ) ≠ 0 by omega, if_false, add_zero]
    have := (hs.2 w (-w) hw1 (by rwa [norm_neg])).2.1
    rw [add_neg_cancel] at this
    have e : -s w - s (-w) = (s 0 - s w - s (-w)) - s 0 := by ring
    rw [e]
    exact (norm_sub_le_max_of_ultrametric₂ _ _).trans (max_le this h0)
  · by_cases h2 : i = 0
    · subst h2; simp only [if_true, show (0 : ℤ) ≠ -1 by omega, if_false, zero_add]
      rw [← norm_neg, neg_sub]; exact hs.1
    · simp only [h1, h2, if_false, add_zero]
      simpa using h0

end D
end PadicSections.G.LocalCurveModels
