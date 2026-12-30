import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Defs

noncomputable section

namespace PadicSections
namespace G

theorem diffChar_eq_of_inv_mul_mem {K : Type} [Field K] {H N : Subgroup (HE.GK K)} {Th : HE.GK K → ℂ}
    (hN : N ≤ H) (hTh : HE.DiffChar H N Th) {g h : HE.GK K} (hg : g ∈ H) (hgh : g⁻¹ * h ∈ N) :
    Th h = Th g := by
  obtain ⟨n₁, n₂, r₁, r₂, hker, htr⟩ := hTh
  have hh : h ∈ H := by
    have : g * (g⁻¹ * h) ∈ H := H.mul_mem hg (hN hgh)
    simpa using this
  have key : (⟨h, hh⟩ : H) = ⟨g, hg⟩ * ⟨g⁻¹ * h, hN hgh⟩ := by
    ext; simp
  have e1 := htr ⟨h, hh⟩
  have e2 := htr ⟨g, hg⟩
  obtain ⟨k1, k2⟩ := hker ⟨g⁻¹ * h, hN hgh⟩ hgh
  simp only at e1 e2
  rw [e1, e2, key, map_mul, map_mul, k1, k2, mul_one, mul_one]

theorem rootC2_of_parts (h1 : Rc2Indep) (h2 : Rc2Loc) (h3 : Rc2Part) (h4 : Rc2Sub) : RootC2 := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀
    hco hsep hBne om
  obtain ⟨N, hN, Th, hTh, S, hS, hpart⟩ :=
    h3 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀ hco hsep hBne om
  refine ⟨N, hN, Th, hTh, ?_⟩
  intro g x hgx e he w hw zf hzf
  obtain ⟨hg, hx⟩ := h4 p l K D e1 t m' b (g, x) hgx
  rw [← h1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀ hco hsep hBne
    om x hx e he.1 w hw zf hzf]
  by_contra hne
  obtain ⟨U, hU, hxU, hUc⟩ := h2 p K l D b e1 P₀ Bp om e hP₀ hsep x
  have hcl : (g, x) ∈ closure {q : HE.GK K × HE.RatFuncZModGaloisGroup p | q.1 ∈ HE.GLa l D m' b ∧
      q.2 ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b) ∧ ∃ u ∈ D.PL, HE.below u ∉ S ∧
      ∃ n, HE.CPartner p D e1 t (HE.LevelConstants p l D m' b) q.1 u n q.2} := by
    have := hgx
    simp only [HE.PartnerPairLimitSetOfLevel, HE.PartnerPairLimitSet, Set.mem_iInter] at this
    exact this S hS
  have hVo : IsOpen ({h : HE.GK K | g⁻¹ * h ∈ N} ×ˢ U) := by
    refine IsOpen.prod ?_ hU
    exact hN.2.1.preimage (continuous_const.mul continuous_id)
  have hgV : (g, x) ∈ ({h : HE.GK K | g⁻¹ * h ∈ N} ×ˢ U) := by
    refine ⟨?_, hxU⟩
    simp only [Set.mem_setOf_eq, inv_mul_cancel]
    exact N.one_mem
  obtain ⟨q, ⟨hq1, hq2⟩, hqg, hqx, u, hu, huS, n, hpt⟩ :=
    (mem_closure_iff.mp hcl) _ hVo hgV
  apply hne
  have := hpart q.1 q.2 hqg hqx u hu huS n hpt e he
  rw [hUc q.2 hq2] at this
  rw [← this]
  exact (diffChar_eq_of_inv_mul_mem hN.1 hTh hg hq1).symm

end G
end PadicSections

end
