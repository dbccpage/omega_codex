import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.NetStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.NetLemmas

namespace PadicSections
namespace G

theorem netLevelSubgroupLemma_holds : NetLevelSubgroupLemma := by
  intro k _ _ A' _ A0 cc t N hA0 hcl hfin ⟨q, Sg, hq, hSg, hts⟩ hred
  obtain ⟨ta, hta⟩ := exists_zariski_dense_level_set t q Sg hq hSg hts
  obtain ⟨s0, hs0, -⟩ := hta 1 one_ne_zero
  have htaA : ta ∈ A0 := by rw [← hs0]; exact hA0 s0
  have hmap : ∀ s1, N.Red s1 →
      t s1 - ta ∈ {de : A' | de ∈ A0 ∧ ∀ c ∈ A0, cc c → cc (c + de)} := by
    intro s1 hs1
    refine ⟨A0.sub_mem (hA0 s1) htaA, fun c hc hcc => ?_⟩
    obtain ⟨T, hT⟩ := hcl (c - ta) (A0.sub_mem hc htaA)
    have hT0 : ∀ h ∈ T, h = 0 := by
      intro h hh
      by_contra hne
      obtain ⟨s, hst, hsv⟩ := hta (h * N.De) (mul_ne_zero hne N.Form_irreducible.ne_zero)
      rw [map_mul] at hsv
      have hDe : MvPolynomial.eval s N.De ≠ 0 := right_ne_zero_of_mul hsv
      have hh0 : MvPolynomial.eval s h ≠ 0 := left_ne_zero_of_mul hsv
      have hall := (hT s (vectorNetData_red_of_eval_denominator_ne_zero N s hDe)).mp (by rw [hst, sub_add_cancel]; exact hcc)
      exact hh0 (hall h hh)
    have hcc1 := (hT s1 hs1).mpr (fun h hh => by rw [hT0 h hh, map_zero])
    rwa [show c - ta + t s1 = c + (t s1 - ta) by abel] at hcc1
  have hinf : {c : k | N.Red ![-c, 1, 0]}.Infinite := by
    have he : {c : k | N.Red ![-c, 1, 0]} = {c : k | ¬ N.Red ![-c, 1, 0]}ᶜ := by
      ext c; simp
    rw [he]; exact hred.infinite_compl
  obtain ⟨c, hc, c', hc', hne, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (f := fun c => t ![-c, 1, 0] - ta) (fun c hc => hmap _ hc) hfin
  exact ⟨c, c', hne, hc, hc', sub_left_injective heq⟩

end G
end PadicSections
