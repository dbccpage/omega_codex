import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite

noncomputable section

namespace PadicSections
namespace G
namespace PartnerPairConjugates
open HE FrobeniusOnConstants LevelConstantsFiniteness

variable (p : ℕ) [hp : Fact p.Prime]

theorem val_conj {W : ValuationSubring (RatFuncZModClosure p)} {c0 : RatFuncZModClosure p} (c : RatFuncZModGaloisGroup p)
    (hv : W.valuation (cX p - c0) < 1) :
    (W.comap (c.symm : RatFuncZModClosure p →+* RatFuncZModClosure p)).valuation (cX p - c c0) < 1 := by
  rw [val_lt_one_iff] at hv ⊢
  have key : c.symm (cX p - c c0) = cX p - c0 := by
    rw [map_sub, AlgEquiv.symm_apply_apply]
    unfold cX
    rw [AlgEquiv.commutes]
  rcases hv with h | h
  · left
    exact (map_eq_zero_iff _ c.symm.injective).mp (by rw [key, h])
  · right
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe]
    rwa [map_inv₀, key]

theorem act_eq {K : Type} [Field K] {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ}
    (hF : Fr p g u n) : act g u = u := by
  ext a
  simp only [act, ValuationSubring.mem_comap, RingHom.coe_coe]
  have := hF.2.1 (g.symm a)
  simp only [AlgEquiv.apply_symm_apply] at this
  exact this.symm

end PartnerPairConjugates
end G
end PadicSections

end
