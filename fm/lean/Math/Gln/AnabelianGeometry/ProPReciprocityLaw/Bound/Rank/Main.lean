import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Rank.Data
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Assembly.PeriodBound.BaseOverTranscendentalPoint

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open TranscendenceDegreeOne.E

theorem rankLE : RankLE := by
  intro K₀ n g Φ K _ A l k δ Ax _ _ c p _ s _ χ D ϱ e q _ he hpos hη hone hspan
  obtain ⟨u, I, hI⟩ := FH.exists_eventually_eq_pow_exponents s
  obtain ⟨T, F, hT, hF⟩ := Rank.exists_adapted s (D := D) e q u (fun j => I j + c.J j)
    (fun j => (I j + c.J j) / 2) he <| by
      filter_upwards [hI, hspan] with j hI ⟨a, ha, h⟩
      rw [hI.2.1, Nat.pow_le_pow_iff_right c.std.1.one_lt] at ha
      exact ⟨a, by omega, h⟩
  obtain ⟨kf, nea, spt, low, mv, eq⟩ := lemmaOne_eight s χ T
  obtain ⟨chn⟩ := Rank.nonempty_chainData_of_adapted kf spt nea (eq (hone T hT)) low mv hI hF
  have := chainStmt _ _ _ _ _ c.g.m c.g.hK p _ _ l ϱ _ _ _ chn hpos hη
  rw [← mul_assoc] at this
  exact_mod_cast this

end MainClauses.AnabelianReciprocity.ProP.Bound
