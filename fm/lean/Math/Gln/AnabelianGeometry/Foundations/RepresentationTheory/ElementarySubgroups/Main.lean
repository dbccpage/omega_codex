import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.PrimaryDecomposition
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.CentralizerSylow
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.CentralizerSylowCount
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.InducedIndicator
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.FiniteSums

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

theorem BrauerInductionSpan.inducedSpanHasCoprimeValuedMember_holds : BrauerInductionSpan.InducedSpanHasCoprimeValuedMember := by
  intro G _ _ q hq
  haveI : Fact q.Prime := ⟨hq⟩
  classical
  haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
  obtain ⟨k, M, e, f, hKM, hcop, he1, he2, hre, hf, hef⟩ := exists_primary_decomposition_exponents G q hq
  let V : G → G → ℂ := fun s y => (Nat.card (CentralizerSylow q s) : ℂ)⁻¹ *
    (Nat.card {x : G // s⁻¹ * (x⁻¹ * y * x) ∈ CentralizerSylow q s} : ℂ)
  have hV : ∀ s : G, s ^ M = 1 → BrauerInductionSpan.InIntegralNilpotentInducedSpan G (V s) := fun s hs =>
    conj_coset_count_mem_induced_span s (CentralizerSylow q s) (commute_of_mem_centralizerSylow q s)
      (eq_one_of_mem_zpowers_of_mem_centralizerSylow q k M hKM hcop s hs) (isNilpotent_centralizerSylow q s)
  let T : ConjClasses G → G → ℂ := fun c => if c.out ^ M = 1 then V c.out else fun _ => 0
  have hT : ∀ c, BrauerInductionSpan.InIntegralNilpotentInducedSpan G (T c) := by
    intro c
    by_cases h : c.out ^ M = 1
    · simp only [T, if_pos h]; exact hV _ h
    · simp only [T, if_neg h]; exact inIntegralNilpotentInducedSpan_zero
  refine ⟨fun y => ∑ c, T c y, inIntegralNilpotentInducedSpan_sum Finset.univ T hT, fun y => ?_⟩
  have hout : ∀ c : ConjClasses G, ConjClasses.mk c.out = c := fun c => Quotient.out_eq c
  set t := y ^ e with ht
  set c0 := ConjClasses.mk t with hc0
  have hconj : IsConj t c0.out := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, hout]
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  have h0 : g⁻¹⁻¹ * y ^ e * g⁻¹ = c0.out := by rw [inv_inv]; exact hg
  have hreg0 : c0.out ^ M = 1 := by
    rw [← h0, inv_mul_mul_pow_eq, hre y, mul_one, inv_mul_cancel]
  beta_reduce
  rw [Finset.sum_eq_single c0]
  · obtain ⟨F, hF, hFq⟩ := card_conj_centralizerSylow_eq_mul_not_dvd q k M e f hKM hcop he1 he2 hf hef c0.out hreg0 g⁻¹ y h0
    refine ⟨F, ?_, fun h => hFq (Int.natCast_dvd_natCast.1 h)⟩
    simp only [T, if_pos hreg0, V]
    rw [hF]
    have hb : (Nat.card (CentralizerSylow q c0.out) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    push_cast
    field_simp
  · intro c _ hc
    by_cases h : c.out ^ M = 1
    · simp only [T, if_pos h, V]
      have hem : IsEmpty {x : G // c.out⁻¹ * (x⁻¹ * y * x) ∈ CentralizerSylow q c.out} := by
        refine ⟨fun ⟨x, hx⟩ => hc ?_⟩
        have hx1 := conj_regular_part_eq_of_mem_centralizerSylow q k M e hKM hcop he1 he2 c.out h x y hx
        have : IsConj t c.out := isConj_iff.2 ⟨x⁻¹, by rw [inv_inv]; exact hx1⟩
        rw [← hout c, hc0]
        exact (ConjClasses.mk_eq_mk_iff_isConj.2 this).symm
      rw [@Nat.card_of_isEmpty _ hem]
      simp
    · simp only [T, if_neg h]
  · intro h; exact absurd (Finset.mem_univ c0) h

end GreenBrauerCharacters
end G
end PadicSections
