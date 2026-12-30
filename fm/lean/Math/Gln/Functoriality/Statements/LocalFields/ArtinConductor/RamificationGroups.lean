import Gln.Functoriality.Statements.LocalFields.ArtinConductor.RamificationNumberField
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup)
open WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.AutomorphismRamificationGroups WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.RamificationFiltrationAtPrime

theorem finite_inertiaQuotient (x : Pt) (N : Fld) (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) : Finite (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N) := by
  have : NumberField N := { to_finiteDimensional := h.1 }
  obtain ⟨b, hb⟩ := ram_fin (B := 𝓞 N) (under_max N x.max).ne_top
  let f : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N → RingAut (𝓞 N) := fun g => rho N ⟨g.out.1, mem_stabilizer_of_mem_inertia₂ h g.out.2⟩
  refine Finite.of_injective f fun a c e => ?_
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' c, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have hs := mem_stabilizer_of_mem_inertia₂ h (a.out⁻¹ * c.out).2
  refine mem_gal hs ?_
  have e1 : rho N ⟨((a.out⁻¹ * c.out : LocalInertiaGroup x.k x.P) : G), hs⟩ =
      (rho N ⟨a.out.1, mem_stabilizer_of_mem_inertia₂ h a.out.2⟩)⁻¹ * rho N ⟨c.out.1, mem_stabilizer_of_mem_inertia₂ h c.out.2⟩ := by
    rw [← map_inv, ← map_mul]
    rfl
  rw [e1]
  have : rho N ⟨a.out.1, mem_stabilizer_of_mem_inertia₂ h a.out.2⟩ = rho N ⟨c.out.1, mem_stabilizer_of_mem_inertia₂ h c.out.2⟩ := e
  rw [this, inv_mul_cancel]

theorem term_eq (x : Pt) (N : Fld) (θ : G → ℂ) (hθ : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N θ) (b : ℕ)
    (hb : ∀ g ∈ LocalInertiaGroup x.k x.P, WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P b g → g ∈ Gal N) (g : LocalInertiaGroup x.k x.P) :
    (WeilDeligneDictionary.EpsilonArtinConductor.iOf N x.P g : ℂ) * (θ 1 - θ g) =
      ∑ i ∈ Finset.range b, if WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g then θ 1 - θ g else 0 := by
  by_cases hg : (g : G) ∈ Gal N
  · have h0 : θ 1 - θ g = 0 := by
      have := hθ 1 (one_mem _) g ⟨g.2, hg⟩
      rw [one_mul] at this
      rw [this, sub_self]
    simp [h0]
  · have hs : {i : ℕ | WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g} = ↑((Finset.range b).filter fun i => WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      refine ⟨fun a => ⟨?_, a⟩, fun a => a.2⟩
      by_contra hc
      exact hg (hb _ g.2 (inRam_mono (by omega) a))
    rw [WeilDeligneDictionary.EpsilonArtinConductor.iOf, hs, Nat.card_coe_set_eq, Set.ncard_coe_finset, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_ramificationGroup_div_card (x : Pt) (N : Fld) (θ : G → ℂ) (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) (hθ : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N θ) :
    WeilDeligneDictionary.EpsilonArtinConductor.artin x N θ = ∑ᶠ i : ℕ,
      (∑ᶠ g ∈ {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g.out}, (θ 1 - θ g.out)) / Nat.card (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N) := by
  have := finite_inertiaQuotient x N h
  cases nonempty_fintype (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N)
  obtain ⟨b, hb⟩ := inRam_fin x N h
  have inner : ∀ i, (∑ᶠ g ∈ {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g.out}, (θ 1 - θ g.out)) =
      ∑ g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N, if WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g.out then θ 1 - θ g.out else 0 := by
    intro i
    rw [finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [Set.indicator_apply]
  have hz : ∀ i, b ≤ i → ∀ g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N,
      (if WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g.out then θ 1 - θ g.out else 0) = 0 := by
    intro i hi g
    split_ifs with hc
    · have := hθ 1 (one_mem _) g.out ⟨g.out.2, hb _ g.out.2 (inRam_mono hi hc)⟩
      rw [one_mul] at this
      rw [this, sub_self]
    · rfl
  have hsup : Function.support (fun i : ℕ =>
      (∑ᶠ g ∈ {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g.out}, (θ 1 - θ g.out)) / Nat.card (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N)) ⊆
      ↑(Finset.range b) := by
    intro i hi
    by_contra hc
    refine hi ?_
    have hbi : b ≤ i := by simpa using hc
    simp only [inner]
    rw [Finset.sum_eq_zero fun g _ => hz i hbi g, zero_div]
  rw [finsum_eq_sum_of_support_subset _ hsup, WeilDeligneDictionary.EpsilonArtinConductor.artin, finsum_eq_sum_of_fintype]
  simp only [inner]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => term_eq x N θ hθ b hb g.out

end WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.RamificationFiltrationAtPrime

namespace WeilDeligneDictionary.EpsilonArtinConductor
open WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.RamificationFiltrationAtPrime

theorem ramificationGroupProperties_holds : RamificationGroupProperties₂ where
  grp x N i h := by
    refine ⟨{ carrier := {g | g ∈ LocalInertiaGroup x.k x.P ∧ InRam N x.P i g}
              mul_mem' := fun {a c} ha hc => ⟨mul_mem ha.1 hc.1, inRam_mul (mem_stabilizer_of_mem_inertia₂ h ha.1) (mem_stabilizer_of_mem_inertia₂ h hc.1) ha.2 hc.2⟩
              one_mem' := ⟨one_mem _, fun z => ⟨0, zero_mem _, by simp⟩⟩
              inv_mem' := fun {a} ha => ⟨inv_mem ha.1, inRam_inv (mem_stabilizer_of_mem_inertia₂ h ha.1) ha.2⟩ }, fun g => Iff.rfl,
      fun g hg => ⟨hg.1, fun z => ⟨0, zero_mem _, ?_⟩⟩, fun d hd g hg => ⟨?_, ?_⟩⟩
    · have : g ((z : N) : Qb) = ((z : N) : Qb) := (IntermediateField.mem_fixingSubgroup_iff N g).1 hg.2 _ z.1.2
      simp [this]
    · have hk : d * g * d⁻¹ ∈ Gal x.k := mul_mem (mul_mem hd.2 (mem_inertia_iff₃.1 hg.1).2) (inv_mem hd.2)
      refine mem_inertia_iff₃.2 ⟨fun u => ?_, hk⟩
      have h1 := (mem_inertia_iff₃.1 hg.1).1 (d⁻¹ • u)
      have h2 := Ideal.smul_mem_pointwise_smul d _ x.P h1
      rw [show d • x.P = x.P from hd.1, smul_sub, smul_smul, smul_smul, smul_inv_smul] at h2
      exact h2
    · exact inRam_conj (mem_st h hd.2) hd.1 (mem_stabilizer_of_mem_inertia₂ h hg.1) hg.2
  zero x N h g hg := inRam_zero h hg
  mono N P i j g hij a := inRam_mono hij a
  fin x N h := inRam_fin x N h
  unif x N i π h h1 h2 g hg := inRam_unif x N i π h h1 h2 g hg
  pGroup₂ x N p h _ hp := exists_pow_mem_gal_of_wild_ramification x N p h hp
  sum x N θ h hθ := sum_ramificationGroup_div_card x N θ h hθ

end WeilDeligneDictionary.EpsilonArtinConductor
