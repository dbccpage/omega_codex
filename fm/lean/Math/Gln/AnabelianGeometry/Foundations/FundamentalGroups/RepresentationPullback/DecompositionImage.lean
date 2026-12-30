import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.DecompositionReduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.InertiaClosed

noncomputable section

namespace PadicSections
namespace G

theorem proL_conj₂ {K : Type} [Field K] (r : ℕ) (c x : HE.GK K) (hx : HE.IsProLElement r x) :
    HE.IsProLElement r (c * x * c⁻¹) := by
  intro N hN
  have hcont : Continuous fun g : HE.GK K => c * g * c⁻¹ := by fun_prop
  let N' : Subgroup (HE.GK K) := N.comap (MulAut.conj c).toMonoidHom
  have hN' : IsOpen (N' : Set (HE.GK K)) := hN.preimage hcont
  obtain ⟨a, ha⟩ := hx N' hN'
  refine ⟨a, ?_⟩
  rw [conj_pow]; exact ha

theorem conj_apply_mem_act_iff {K : Type} [Field K] (c b : HE.GK K) (W : ValuationSubring (HE.Cl K))
    (hb : ∀ a, b a ∈ W ↔ a ∈ W) : ∀ a, (c * b * c⁻¹) a ∈ HE.act c W ↔ a ∈ HE.act c W := by
  have hm : ∀ a, a ∈ HE.act c W ↔ c⁻¹ a ∈ W := fun a => Iff.rfl
  have hcc : ∀ a, c⁻¹ (c a) = a := fun a => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  intro a
  rw [hm, hm, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hcc]; exact hb _

theorem eq_top_of_act_eq_top {K : Type} [Field K] (c : HE.GK K) (W : ValuationSubring (HE.Cl K))
    (h : HE.act c W = ⊤) : W = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have : c a ∈ HE.act c W := by rw [h]; exact ValuationSubring.mem_top _
  have e : c⁻¹ (c a) = a := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have h2 : c⁻¹ (c a) ∈ W := this
  rwa [e] at h2

theorem decompositionPreservedAtHit_holds : DecompositionPreservedAtHit := by
  intro p _ K' _ th hc r s W hr hrp hh z hz
  obtain ⟨ta, ph, n, hpro, hta, hsyl, hne, hthW, -, -⟩ := hh
  have hzz : ∀ a, z (z⁻¹ a) = a := fun a => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hxI : HE.InertAt (z * ta * z⁻¹) s := by
    refine ⟨mul_apply_mem_valuationSubring_iff (mul_apply_mem_valuationSubring_iff hz hta.1) (inv_apply_mem_valuationSubring_iff hz),
      fun a ha => ?_⟩
    have hb : z⁻¹ a ∈ s := (inv_apply_mem_valuationSubring_iff hz a).2 ha
    have e : (z * ta * z⁻¹) a - a = z (ta (z⁻¹ a) - z⁻¹ a) := by
      rw [map_sub, hzz, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    rw [e, valuation_apply_lt_one_iff_of_stabilizes₂ hz]
    exact hta.2 _ hb
  obtain ⟨g, hgI, hgmem⟩ := hsyl _ hxI (proL_conj₂ r z ta hpro)
  refine ⟨g, hgI, ?_⟩
  set y := g * z with hy
  have hyx : g * (z * ta * z⁻¹) * g⁻¹ = y * ta * y⁻¹ := by rw [hy]; group
  rw [hyx] at hgmem
  have himg : th (y * ta * y⁻¹) ∈ closure (Subgroup.zpowers (th ta) : Set (HE.GK (RatFunc (ZMod p)))) := by
    have h1 : th '' closure (Subgroup.zpowers ta : Set (HE.GK K')) ⊆
        closure (th '' (Subgroup.zpowers ta : Set (HE.GK K'))) := image_closure_subset_closure_image hc
    have h2 : th '' (Subgroup.zpowers ta : Set (HE.GK K')) ⊆
        (Subgroup.zpowers (th ta) : Set (HE.GK (RatFunc (ZMod p)))) := by
      rintro _ ⟨b, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by simp⟩
    exact closure_mono h2 (h1 ⟨_, hgmem, rfl⟩)
  have htW : HE.InertAt (th (y * ta * y⁻¹)) W := inertiaGroupClosed_holds _ W (th ta) hthW _ himg
  have hteq : th (y * ta * y⁻¹) = th y * th ta * (th y)⁻¹ := by simp [map_mul, map_inv]
  have htW' : ∀ a, th (y * ta * y⁻¹) a ∈ HE.act (th y) W ↔ a ∈ HE.act (th y) W := by
    rw [hteq]; exact conj_apply_mem_act_iff (th y) (th ta) W hthW.1
  have hWt : W ≠ ⊤ := by rintro rfl; exact hne (eq_one_of_inertAt_top₃ _ hthW)
  have hWt' : HE.act (th y) W ≠ ⊤ := fun h => hWt (eq_top_of_act_eq_top _ _ h)
  have hne' : th (y * ta * y⁻¹) ≠ 1 := by
    rw [hteq]; intro h; apply hne
    have := congrArg (fun q => (th y)⁻¹ * q * th y) h
    simpa [mul_assoc] using this
  have hproT : IsProPrimeElement r (th (y * ta * y⁻¹)) :=
    (proL_iff_isProPrimeElement r _).1 (proL_image_continuous_hom th hc r _ (proL_conj₂ r y ta hpro))
  have hWW : W = HE.act (th y) W := ratFuncProRFixesAtMostOnePlace_holds p r hr hrp _ hne' hproT W _ hWt hWt'
    ((fixesValuationSubring_closure_iff _ _).2 htW.1) ((fixesValuationSubring_closure_iff _ _).2 htW')
  have hinvk : ∀ a, (th y)⁻¹ a ∈ W ↔ a ∈ W := by
    intro a
    have := congrArg (fun V => a ∈ V) hWW
    exact (Iff.of_eq this).symm
  intro a
  have := inv_apply_mem_valuationSubring_iff hinvk a
  rwa [inv_inv] at this

end G
end PadicSections

end
