import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace CompactGroupMeans
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V} {C : Subgroup H} {D : Subgroup C} {x : V}
theorem out_mk (hx : ∀ d ∈ D, ρ d.1 x = x) (g : C) : ρ (g : C ⧸ D).out.1 x = ρ g.1 x := by
  obtain ⟨d, hd⟩ := QuotientGroup.mk_out_eq_mul D g
  rw [hd, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hx _ d.2]
theorem out_smul (hx : ∀ d ∈ D, ρ d.1 x = x) (g : C) (c : C ⧸ D) : ρ (g • c).out.1 x = ρ g.1 (ρ c.out.1 x) := by
  rw [← MulAction.Quotient.mk_smul_out, out_mk hx, smul_eq_mul, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
variable [Fintype (C ⧸ D)]
theorem sum_fixed (hx : ∀ d ∈ D, ρ d.1 x = x) : Fixed ρ C (∑ c : C ⧸ D, ρ c.out.1 x) := fun g hg => by
  rw [map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm (⟨g, hg⟩ : C)) _ _ fun c => (out_smul hx ⟨g, hg⟩ c).symm
theorem orbitMean_eq_sum (hx : ∀ d ∈ D, ρ d.1 x = x) : orbitMean ρ C x = (Fintype.card (C ⧸ D) : ℂ)⁻¹ • ∑ c : C ⧸ D, ρ c.out.1 x := by
  set F : C ⧸ D → V := fun c => ρ c.out.1 x with hF
  have hO : (ρ · x) '' C = ↑(Finset.univ.image F) := by
    rw [Finset.coe_image, Finset.coe_univ]
    exact Set.ext fun y => ⟨fun ⟨g, hg, e⟩ => ⟨((⟨g, hg⟩ : C) : C ⧸ D), trivial, (out_mk hx _).trans e⟩, fun ⟨c, _, e⟩ => ⟨_, c.out.2, e⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, ∀ y ∈ Finset.univ.image F, (Finset.univ.filter (F · = y)).card = r := by
    refine ⟨(Finset.univ.filter (F · = x)).card, fun y hy => ?_⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    refine (Finset.card_equiv (MulAction.toPerm c.out) fun d => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.toPerm_apply, hF, out_smul hx]
    exact (ρ.apply_bijective _).1.eq_iff.symm
  have h1 : Fintype.card (C ⧸ D) = (Finset.univ.image F).card * r := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image F, Finset.sum_congr rfl hr, Finset.sum_const, smul_eq_mul]
  have h2 : ∑ c, F c = (r : ℂ) • ∑ y ∈ Finset.univ.image F, y := by
    rw [Finset.sum_comp (fun y => y) F, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y hy => by rw [hr y hy, Nat.cast_smul_eq_nsmul]
  have r0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun e => Fintype.card_ne_zero (by rw [h1, e, mul_zero])
  rw [orbitMean, hO, Set.ncard_coe_finset, finsum_mem_coe_finset, h1, h2, smul_smul, Nat.cast_mul, mul_inv, inv_mul_cancel_right₀ r0]
end CompactGroupMeans

open CompactGroupMeans in
theorem s_means : St_means := by
  intro H _ _ _ C U hC
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : Finite (C ⧸ U.1.subgroupOf C) := Subgroup.quotient_finite_of_isOpen _ (U.isOpen.preimage continuous_subtype_val)
  let _ := Fintype.ofFinite (C ⧸ U.1.subgroupOf C)
  let j : C ⧸ U.1.subgroupOf C ↪ H := ⟨fun c => c.out.1, Subtype.val_injective.comp Quotient.out_injective⟩
  let N := Fintype.card (C ⧸ U.1.subgroupOf C)
  have key {M : Type} [AddCommMonoid M] (f : H → ℂ → M) (hf : ∀ g, f g 0 = 0) :
      ((Finsupp.equivFunOnFinite.symm fun _ => (N : ℂ)⁻¹).embDomain j).sum f = ∑ c, f (j c) (N : ℂ)⁻¹ := by
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ fun c => hf _]; rfl
  refine ⟨(Finsupp.equivFunOnFinite.symm fun _ => (N : ℂ)⁻¹).embDomain j, fun g hg => ?_, ?_, ?_, fun V _ _ ρ x hx => ?_⟩
  · rw [Finsupp.support_embDomain, Finset.coe_map] at hg
    obtain ⟨c, -, rfl⟩ := hg
    exact c.out.2
  · rw [key _ fun _ => rfl]; simp [N]
  · rw [key _ fun _ => norm_zero]; simp [N]
  · have hx' : ∀ d ∈ U.1.subgroupOf C, ρ d.1 x = x := fun d hd => hx _ hd
    have e : comb ρ ((Finsupp.equivFunOnFinite.symm fun _ => (N : ℂ)⁻¹).embDomain j) x = (N : ℂ)⁻¹ • ∑ c : C ⧸ U.1.subgroupOf C, ρ c.out.1 x := by
      rw [comb, key (fun g c => c • ρ g) fun _ => zero_smul _ _, LinearMap.sum_apply, Finset.smul_sum]; rfl
    rw [e]
    exact ⟨orbitMean_eq_sum hx', fun g hg => by rw [map_smul, sum_fixed hx' g hg]⟩

end GeneralLinearForms.LocalBijection
