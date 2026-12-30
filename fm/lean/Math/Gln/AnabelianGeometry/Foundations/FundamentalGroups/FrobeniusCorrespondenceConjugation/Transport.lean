import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants

noncomputable section

namespace PadicSections
namespace G
namespace PartnerTransport

open HE ConstantsValuationRigidity

variable {p : ℕ} [Fact p.Prime]

theorem val_comap (W : ValuationSubring (RatFuncZModClosure p)) (σ : RatFuncZModGaloisGroup p) (b : RatFuncZModClosure p) :
    (W.comap (σ : RatFuncZModClosure p →+* RatFuncZModClosure p)).valuation b < 1 ↔ W.valuation (σ b) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap]
  have h1 : σ b = 0 ↔ b = 0 := by
    constructor
    · intro h; exact σ.injective (by rw [h, map_zero])
    · intro h; rw [h, map_zero]
  have h2 : (σ : RatFuncZModClosure p →+* RatFuncZModClosure p) b⁻¹ = (σ b)⁻¹ := by
    show σ b⁻¹ = (σ b)⁻¹
    exact map_inv₀ σ b
  rw [h2, h1]

theorem aut_apply_cX (σ : RatFuncZModGaloisGroup p) : σ (cX p) = cX p := by
  unfold cX; exact σ.commutes _

theorem partner_transport {K : Type} [Field K] (D : Datum K)
    (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (k0' : Set D.Om) (g : GK K) (u : ValuationSubring (Cl K))
    (n : ℕ) (x σ : RatFuncZModGaloisGroup p) (i i' : ℕ) (W : ValuationSubring (RatFuncZModClosure p)) (c : RatFuncZModClosure p)
    (j : RatFuncZModClosure p → Cl K)
    (hFr : Fr p g u n) (hti : t ∈ D.R i') (hk0 : ∀ z ∈ k0', z ∈ D.R i')
    (hW : Fr p x W n) (hc : c ∈ kSet (K := RatFunc (ZMod p)) p)
    (hcv : W.valuation (cX p - c) < 1)
    (hj : Set.BijOn j (kSet (K := RatFunc (ZMod p)) p) (kSet (K := K) p))
    (hjr : ∀ a ∈ kSet (K := RatFunc (ZMod p)) p, ∀ b ∈ kSet (K := RatFunc (ZMod p)) p,
        j (a + b) = j a + j b ∧ j (a * b) = j a * j b)
    (hjc : j c = D.ev i u t) (hev : D.ev i' u t = D.ev i u t)
    (hjz : ∀ z ∈ k0', j (σ (e1 z)) = D.ev i' u z) :
    CPartner p D e1 t k0' g u n (σ⁻¹ * x * σ) := by
  have hsig : ∀ a, (σ⁻¹ * x * σ) a = σ.symm (x (σ a)) := fun a => rfl
  have hσk : Set.BijOn σ (kSet (K := RatFunc (ZMod p)) p) (kSet (K := RatFunc (ZMod p)) p) := by
    refine ⟨fun a ha => cs_map σ ha, fun a _ b _ h => σ.injective h, fun y hy => ?_⟩
    exact ⟨σ.symm y, cs_map σ.symm hy, σ.apply_symm_apply y⟩
  refine ⟨hFr, i', hti, hk0, W.comap (σ : RatFuncZModClosure p →+* RatFuncZModClosure p), ⟨hW.1, fun a => ?_, fun a ha => ?_⟩,
    σ.symm c, cs_map σ.symm hc, ?_, j ∘ σ, hj.comp hσk, fun a ha b hb => ?_, fun z hz => hjz z hz, ?_⟩
  · rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    show σ ((σ⁻¹ * x * σ) a) ∈ W ↔ σ a ∈ W
    rw [hsig, σ.apply_symm_apply]
    exact hW.2.1 (σ a)
  · rw [val_comap]
    rw [ValuationSubring.mem_comap] at ha
    have : σ ((σ⁻¹ * x * σ) a - a ^ (p ^ n)) = x (σ a) - (σ a) ^ (p ^ n) := by
      rw [map_sub, map_pow, hsig, σ.apply_symm_apply]
    rw [this]
    exact hW.2.2 (σ a) ha
  · rw [val_comap, map_sub, aut_apply_cX, σ.apply_symm_apply]; exact hcv
  · have ha' := cs_map σ ha
    have hb' := cs_map σ hb
    simp only [Function.comp, map_add, map_mul]
    exact hjr _ ha' _ hb'
  · simp only [Function.comp, σ.apply_symm_apply]
    rw [hjc, hev]

end PartnerTransport
end G
end PadicSections

end
