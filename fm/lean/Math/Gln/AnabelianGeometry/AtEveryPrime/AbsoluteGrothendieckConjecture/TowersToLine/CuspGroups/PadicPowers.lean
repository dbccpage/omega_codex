import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.PadicPowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
open Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicPowers_proof_atEveryPrime : PadicPowersAtEveryPrime p := by
  intro X y ν
  have hP : ProP p X.F := X.hyp.1.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hν
      obtain ⟨e, hec, he1, hiff⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP y
      obtain ⟨u, hu⟩ := (hiff ν).1 hν
      exact ⟨Multiplicative.toAdd u, e, hec, he1, by rw [ofAdd_toAdd]; exact hu⟩
    · rintro ⟨h, E, hEc, hE1, hEh⟩
      have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p E hEc (Multiplicative.ofAdd h)
      rwa [hE1, hEh] at this
  · rintro ⟨E, -, -, hE0⟩
    rw [← hE0, ofAdd_zero, map_one]
  · intro h V w hPw hV hwc hw e hye hν
    obtain ⟨E, hEc, hE1, hEh⟩ := hPw
    let E' : Multiplicative ℤ_[p] →* X.F := E.comp (powMonoidHom e)
    have hE'c : Continuous E' := hEc.comp (continuous_pow e)
    have h1 : E' (Multiplicative.ofAdd 1) = y ^ e := by
      show E ((Multiplicative.ofAdd 1) ^ e) = y ^ e
      rw [map_pow, hE1]
    have hh : E' (Multiplicative.ofAdd h) = ν ^ e := by
      show E ((Multiplicative.ofAdd h) ^ e) = ν ^ e
      rw [map_pow, hEh]
    have := additiveOn_apply_padicPower hV hwc hw E' hE'c (by rw [h1]; exact hye) h
    rw [h1, hh, w_npow hw hν] at this
    exact this

end

end AbsoluteGrothendieck.TowerFormsPoints.CU
