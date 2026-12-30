import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.RootOfUnitySums
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Nilpotent
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.CyclicIndicator

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Subgroup

theorem conj_coset_count_mem_induced_span {G : Type} [Group G] [Finite G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (hdisj : ∀ a ∈ zpowers s, a ∈ B → a = 1)
    (hB : Group.IsNilpotent B) :
    BrauerInductionSpan.InIntegralNilpotentInducedSpan G (fun y => (Nat.card B : ℂ)⁻¹ *
      (Nat.card {x : G // s⁻¹ * (x⁻¹ * y * x) ∈ B} : ℂ)) := by
  classical
  obtain ⟨c, χ, hc, hid⟩ := exists_char_sum_eq_generator_indicator s
  set E := (ZpowersProdHom s B hcomm).range with hE
  set π := ZpowersProdRangeFst s B hcomm hdisj with hπ
  refine ⟨orderOf s, fun j => c ^ (j : ℕ), fun _ => E, fun j h => (χ (π h) : ℂ) ^ (j : ℕ),
    fun j => hc.pow _, fun _ => isNilpotent_range_zpowersProdHom s B hcomm hdisj hB,
    fun j => vc_pow (χ.comp π) j, fun y => ?_⟩
  rw [← inducedClassFunction₂_sum E (fun j => c ^ (j : ℕ)) (fun j h => (χ (π h) : ℂ) ^ (j : ℕ)) y]
  have hfun : (fun h : E => ∑ j : Fin (orderOf s), c ^ (j : ℕ) * (χ (π h) : ℂ) ^ (j : ℕ)) =
      fun h => if π h = ⟨s, mem_zpowers s⟩ then (orderOf s : ℂ) else 0 :=
    funext (fun h => hid (π h))
  rw [hfun]
  unfold inducedClassFunction₂
  have hsum : ∀ x : G, (if h : x⁻¹ * y * x ∈ E then
      (if π ⟨_, h⟩ = ⟨s, mem_zpowers s⟩ then (orderOf s : ℂ) else 0) else 0) =
      if s⁻¹ * (x⁻¹ * y * x) ∈ B then (orderOf s : ℂ) else 0 := by
    intro x
    by_cases hx : s⁻¹ * (x⁻¹ * y * x) ∈ B
    · have hmem := mem_range_zpowersProdHom_of_inv_mul_mem s B hcomm _ hx
      rw [dif_pos hmem, if_pos hx, if_pos ((zpowersProdRangeFst_iff s B hcomm hdisj _).2 hx)]
    · rw [if_neg hx]
      split_ifs with h1 h2
      · exact absurd ((zpowersProdRangeFst_iff s B hcomm hdisj _).1 h2) hx
      · rfl
      · rfl
  simp_rw [hsum]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_range_zpowersProdHom s B hcomm hdisj]
  haveI := Fintype.ofFinite G
  have hcard : (Nat.card {x : G // s⁻¹ * (x⁻¹ * y * x) ∈ B} : ℂ) =
      ((Finset.univ.filter (fun x : G => s⁻¹ * (x⁻¹ * y * x) ∈ B)).card : ℂ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hm : (orderOf s : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos s).ne'
  have hb : (Nat.card B : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  push_cast
  field_simp
  congr 1
  convert rfl

end GreenBrauerCharacters
end G
end PadicSections
