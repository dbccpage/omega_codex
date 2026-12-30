import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Quotient
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem netMember_eq_sub_algebraMap (y g : F) (c : k) :
    E3a y g ![-c, 1, 0] = y - algebraMap k F c := by
  simp [E3a]
  ring

theorem sub_algebraMap_ne_zero_of_linearIndependent₂ (y g : F) (hli : LinearIndependent k ![(1 : F), y, g]) (c : k) :
    y - algebraMap k F c ≠ 0 := by
  intro h
  have := Fintype.linearIndependent_iff.1 hli ![-c, 1, 0] (by
    rw [Fin.sum_univ_three]
    simp [Algebra.smul_def]
    linear_combination h)
  have h1 := this 1
  simp at h1

theorem netMap_eq_of_isDivOf₂ (n : ℕ) (mp : WGa k F n →+ Pic k' F') (y g : F) (s : Fin 3 → k)
    (h : ∃ D : HDiv k F, E3a y g s ≠ 0 ∧ IsDivOf k F (E3a y g s) D) :
    ∃ hm : (h.choose, (0 : HDiv k F)) ∈ WGa k F n, E3t n mp y g s = mp ⟨_, hm⟩ := by
  refine ⟨⟨(DegreeZeroDivisors k F).zero_mem, ?_⟩, ?_⟩
  · show h.choose + (n : ℤ) • (0 : HDiv k F) ∈ Prin k F
    rw [smul_zero, add_zero]
    exact ⟨E3a y g s, h.choose_spec.1, h.choose_spec.2⟩
  · rw [E3t, dif_pos h]

theorem isDivOf_div_sub₂ {f f' : F} {D D' : HDiv k F}
    (hD : IsDivOf k F f D) (hD' : IsDivOf k F f' D') : IsDivOf k F (f / f') (D - D') := by
  intro V t ht
  rw [map_div₀, hD V t ht, hD' V t ht, Finsupp.sub_apply, zpow_sub₀ (Voc_unif_ne_zero V ht)]

theorem exists_isDivOf_of_hasReducedMember₂ (y g : F) (F0 : HDiv k F) (hli : LinearIndependent k ![(1 : F), y, g])
    (c : k) (hr : HasReducedMember y g F0 ![-c, 1, 0]) :
    ∃ D : HDiv k F, E3a y g ![-c, 1, 0] ≠ 0 ∧ IsDivOf k F (E3a y g ![-c, 1, 0]) D := by
  obtain ⟨-, D, hD, -⟩ := hr
  refine ⟨D - F0, ?_, hD⟩
  rw [netMember_eq_sub_algebraMap]
  exact sub_algebraMap_ne_zero_of_linearIndependent₂ y g hli c

theorem fibreDifference_quotient : PadicSections.G.SaE3Quot := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI c c' _ hr hr' ht
  have hin := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hli := hin.2.2.2.1
  have hred := hin.2.2.2.2.2.2.1
  have h := exists_isDivOf_of_hasReducedMember₂ y g (B₀ + W) hli c ((hred _).1 hr)
  have h' := exists_isDivOf_of_hasReducedMember₂ y g (B₀ + W) hli c' ((hred _).1 hr')
  obtain ⟨hm, e⟩ := netMap_eq_of_isDivOf₂ n mp y g _ h
  obtain ⟨hm', e'⟩ := netMap_eq_of_isDivOf₂ n mp y g _ h'
  have hdiv := isDivOf_div_sub₂ h.choose_spec.2 h'.choose_spec.2
  generalize h.choose = Dc at hm e hdiv
  generalize h'.choose = Dc' at hm' e' hdiv
  rw [netMember_eq_sub_algebraMap, netMember_eq_sub_algebraMap] at hdiv
  have hmem : (Dc - Dc', (0 : HDiv k F)) ∈ WGa k F n := by
    have := (WGa k F n).sub_mem hm hm'
    simpa using this
  refine ⟨_, hdiv, hmem, ?_⟩
  have hx : (⟨_, hmem⟩ : WGa k F n) = ⟨_, hm⟩ - ⟨_, hm'⟩ := by
    ext <;> simp
  rw [hx, map_sub, ← e, ← e', ht, sub_self]

end G
end PadicSections

end
