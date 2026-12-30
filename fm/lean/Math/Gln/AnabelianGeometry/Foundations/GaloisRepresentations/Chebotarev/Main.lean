import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.DominantRestriction
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Purity
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
theorem cheb_of (h : ChebotarevPositiveProportion) : Cheb := by
  intro ka kb _ _ _ l _ A _ _ _ a U hb hN hU
  have := hN.2.1
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := ka) (S := A))
  obtain ⟨n₀, δ, h0, H⟩ := h ka kb l A a d U hb hN hd hU
  refine ⟨n₀, fun n g hn hg => ?_⟩
  have := GenericPurity.q2 hb
  exact Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) (H n g hn hg))).ne'
theorem chebotarev_curve_of_chebotarev (h : Cheb) : ChebotarevOnCurve₂ := fun ka kb _ _ _ l _ A _ _ _ a U hb hN _ hU => h ka kb l A a U hb hN hU
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
