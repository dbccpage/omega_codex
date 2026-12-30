import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.RelationData
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.ClosednessBihomogeneous

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem netDifferenceClosed_of_polynomial : PadicSections.G.BihomogeneousCriterion → PadicSections.G.NetDifferenceClosed := by
  intro hX p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI c hc
  have hI' := hI
  obtain ⟨hp, hp2, hl, hlp, hn, hpn, hF, hF', hT, -, -, -, -, -, -⟩ := hI
  have : IsAlgClosed k := hF.1
  have : CharP k p := hF.2.1
  have : IsAlgClosed k' := hF'.1
  have : CharP k' p := hF'.2.1
  have hlk : (l : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  obtain ⟨D', hD'0, rfl⟩ := hc
  have hW' : (-((n : ℤ) • D'), D') ∈ WGa k' F' n :=
    ⟨hD'0, by rw [neg_add_cancel]; exact (Prin k' F').zero_mem⟩
  obtain ⟨D, hD, hmp⟩ := hT.1 _ _ hW'
  obtain ⟨T0, hTb, hT0⟩ := hX p l n k F k' F' hp hp2 hl hlk hn hpn hF.2.2.2 hF'.2.2.2 be mp hT
    ⟨_, hD⟩ (B₀ + W) (B₀ + W) 3 3 ![1, y, g] ![1, y, g]
  refine ⟨T0, fun h hh => netBihom_of_bihom h (hTb h hh), ?_⟩
  intro s s' hs hs'
  obtain ⟨Da, ha, hEa, ha1, ha2, ha3, ha4⟩ := exists_reduced_effective_divisor_jLin hI' s hs
  obtain ⟨Db, hb, hEb, hb1, hb2, hb3, hb4⟩ := exists_reduced_effective_divisor_jLin hI' s' hs'
  have key := hT0 s s' Da Db ha hb ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
  rw [hmp] at key
  rw [hEa, hEb]
  exact key

end G
end PadicSections

end
