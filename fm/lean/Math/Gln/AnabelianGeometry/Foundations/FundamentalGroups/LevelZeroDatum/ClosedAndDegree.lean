import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

theorem isClosed_levelZeroPartners {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)
    (e1 : D.Om → HE.RatFuncZModClosure p) (t : D.Om) (m : ℕ) : IsClosed (levelZeroPartners D e1 t m) := by
  have h : IsClosed (HE.PartnerPairLimitSetLevelZero p D e1 t m) := by
    unfold HE.PartnerPairLimitSetLevelZero HE.PartnerPairLimitSet
    exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_closure
  exact h.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem isProfiniteDegree_restrict {E : Type} [Field E] (H : Subgroup (HE.GK E)) (dg : HE.GK E → ProfiniteInteger)
    (h : IsProfiniteDegree dg) : IsProfiniteDegree (fun g : H => dg (g : HE.GK E)) := by
  intro n
  refine ⟨fun g g' => (h n).1 g g', ?_⟩
  exact (h n).2.preimage continuous_subtype_val

end G
end PadicSections

end
