import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace PartnerConjugation
open HE FrobeniusOnConstants

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

theorem constantsFixingGroup_apply (e1 : D.Om → RatFuncZModClosure p) (k0 : Set D.Om) {c : RatFuncZModGaloisGroup p} (hc : c ∈ ConstantsFixingSubgroup₂ p D e1 k0)
    {z : D.Om} (hz : z ∈ k0) : c (e1 z) = e1 z :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mp hc (e1 z)
    (IntermediateField.subset_adjoin _ _ ⟨z, hz, rfl⟩)

theorem bijOn_symm_kSet (c : RatFuncZModGaloisGroup p) :
    Set.BijOn (fun a => c.symm a) (kSet (K := RatFunc (ZMod p)) p) (kSet (K := RatFunc (ZMod p)) p) := by
  refine ⟨fun a ha => map_mem_kSet₂ p c.symm ha, fun a _ b _ h => c.symm.injective h, fun b hb => ?_⟩
  exact ⟨c b, map_mem_kSet₂ p c hb, by simp⟩

theorem partner_conj (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (k0 : Set D.Om) {g : GK K}
    {u : ValuationSubring (Cl K)} {n : ℕ} {y c : RatFuncZModGaloisGroup p} (hy : CPartner p D e1 t k0 g u n y)
    (hc : c ∈ ConstantsFixingSubgroup₂ p D e1 k0) : CPartner p D e1 t k0 g u n (c * y * c⁻¹) := by
  obtain ⟨hF, i, hti, hk, W, hW, c0, hc0, hv, j, hj, hjr, hje, hjc⟩ := hy
  refine ⟨hF, i, hti, hk, W.comap (c.symm : RatFuncZModClosure p →+* RatFuncZModClosure p), fr_conj p y c W n hW, c c0,
    map_mem_kSet₂ p c hc0, ?_, fun a => j (c.symm a), hj.comp (bijOn_symm_kSet p c), ?_, ?_, ?_⟩
  · rw [val_lt_one_iff] at hv ⊢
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
  · intro a ha b hb
    have ha' := map_mem_kSet₂ p c.symm ha
    have hb' := map_mem_kSet₂ p c.symm hb
    simp only [map_add, map_mul]
    exact hjr _ ha' _ hb'
  · intro z hz
    have h1 : c.symm (e1 z) = e1 z := by
      conv_lhs => rw [← constantsFixingGroup_apply p D e1 k0 hc hz]
      simp
    simp only [h1]
    exact hje z hz
  · simp only [AlgEquiv.symm_apply_apply]
    exact hjc

theorem correspondenceConjInvariant_holds : CorrespondenceConjInvariant := by
  intro K _ p _ D e1 t H k0 g x c hx hc
  unfold PartnerPairLimitSet at hx ⊢
  simp only [Set.mem_iInter] at hx ⊢
  intro S hS
  let Φ : GK K × RatFuncZModGaloisGroup p → GK K × RatFuncZModGaloisGroup p := fun q => (q.1, c * q.2 * c⁻¹)
  have hΦ : Continuous Φ :=
    continuous_fst.prodMk ((continuous_const.mul continuous_snd).mul continuous_const)
  have h1 := image_closure_subset_closure_image hΦ ⟨(g, x), hx S hS, rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨q, ⟨h1, h2, u, hu, hbu, n, hP⟩, rfl⟩
  exact ⟨h1, (ConstantsFixingSubgroup₂ p D e1 k0).mul_mem ((ConstantsFixingSubgroup₂ p D e1 k0).mul_mem hc h2)
    ((ConstantsFixingSubgroup₂ p D e1 k0).inv_mem hc), u, hu, hbu, n, partner_conj p D e1 t k0 hP hc⟩

end PartnerConjugation
end G
end PadicSections

end
