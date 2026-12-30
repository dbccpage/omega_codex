import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part27

namespace ProPGrothendieck.CurveTowers.W
theorem m3_of (bf : CuspidalFrameLemma) (ft : FT) (fn : NormFormsOnRadicialLayer) (nr : ClosedNormsLemma) (lg : UnramifiedClassesPairing) (rc : ClassesWithTwoPoles₂) : M3 := by
  intro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk t re kt U m m' η η' R R' a X b ba L L' Lη Lη' hR hb hX
  exact ⟨m3_one bf fn nr rc p Y T v D x fl na cv xm dx ζ γ r S V z mk t re kt U m m' η R R' a X b ba L L' Lη hR hb hX,
    m3_two bf ft fn nr lg rc p Y T v D x fl na cv xm dx ζ γ r S V z mk t re kt U m η η' R a X b ba L Lη Lη' (fun q => (hR 0 q).2) hb hX⟩
end ProPGrothendieck.CurveTowers.W
