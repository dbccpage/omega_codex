import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterStabiliserLemmas

open Filter Topology Function
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP CharacterStabilisers

theorem s_s (h29 : St_cliff) : St_s := by
  intro G G' Γ _ γ γ' S hS Φ ⟨h, al⟩
  have k := CyclicP.identityComponent_eq_ker hS.1
  refine ⟨⟨P γ γ' Φ, ?_, isClosed_connectedComponent.inter (Set.isClosed_centralizer _), le_rfl, fun p m => sig_P hS (sig_Φ hS h m), fun a => (pair_one_mem_iff_mem_identityComponentCentre hS h).2, fun g => ?_, fun p m => ?_⟩,
    fun Q A u => ⟨fun p q m s => sig_conj hS s (upto_le hS h u m), fun H χ o ⟨d, ρ, i, c⟩ => ?_⟩⟩
  · show (G0 G ⊓ .centralizer (G0 G : Set G)).Normal
    rw [k]; infer_instance
  · obtain ⟨C, l, i, g', m⟩ := al g
    exact ⟨g', sig_P hS (sig_of hS h l i m)⟩
  · obtain ⟨C, l, i, g', n⟩ := al p.1
    obtain ⟨x, hx⟩ := ex2 h (show g'⁻¹ * p.2 ∈ componentMapKernel γ' by rw [mem_continuousHomKer_iff, map_mul, map_inv, ← P.same m, ← hS.2.2.1.same _ _ (i _ n), inv_mul_cancel])
    have s := sig_of hS h l i (mul_mem n (l hx))
    rw [show (p.1, g') * (x, g'⁻¹ * p.2) = (p.1 * x * p.1⁻¹, 1) * p from Prod.ext (by simp) (by simp)] at s
    exact ⟨_, (pair_one_mem_iff_mem_identityComponentCentre hS h).1 ((mul_mem_cancel_right m).1 (sig_P hS s)), s⟩
  have l : componentMapKernel γ ≤ H := k ▸ G0_le o
  obtain ⟨U, oU, rfl⟩ : ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ H = pre γ U := by
    have e : H = pre γ (H.map γ.toMonoidHom) := (Subgroup.comap_map_eq_self l).symm
    refine ⟨_, (γ.continuous.isClosedMap.isQuotientMap γ.continuous hS.1.1).isOpen_preimage.1 ?_, e⟩
    rwa [e] at o
  obtain ⟨f', cf, tw⟩ := hS.2.2.1.twin U oU _ (chOn_ext0_of_isCh (isCh_tr_rep ρ))
  let D : Subgroup (G.prod G') := (pre γ U).prod (pre γ' U) ⊓ Subgroup.normalizer (Φ : Set (G × G'))
  have cD : IsClosed (D : Set (G.prod G')) := ((closed_pre γ oU).prod (closed_pre γ' oU)).inter (closed_norm (closed_graph h))
  have QD : Q ⊓ (pre γ U).prod ⊤ ≤ D := fun p m => ⟨⟨m.2.1, mem_pre.2 (P.same (upto_le hS h u m.1) ▸ m.2.1)⟩, (upto_le hS h u m.1).1⟩
  have lD : Φ ≤ D := fun p m => QD ⟨u.2.2.2.1 m, l (mem1 h m), trivial⟩
  have : (Φ.subgroupOf D).Normal := Subgroup.normal_subgroupOf_of_le_normalizer inf_le_right
  let a : D →ₜ* pre γ U := ⟨⟨⟨fun x => ⟨x.1.1, x.2.1.1⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  let a' : D →ₜ* pre γ' U := ⟨⟨⟨fun x => ⟨x.1.2, x.2.1.2⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  have t (x : D) (s : S x.1.1 x.1.2) : f' x.1.2 = tr ρ (a x) := (tw _ _ s x.2.1.1).symm.trans (extendByZero_of_mem₆ _ x.2.1.1)
  obtain ⟨s, ks, e⟩ := (h29 ((G.prod G').sub D cD) (Φ.subgroupOf D) d (ρ.comp a)).2 ((closed_graph h).preimage continuous_subtype_val)
    ⟨i.1, fun M hM => i.2 M fun g hg => by
      obtain ⟨x', hx⟩ := Φ_G0 hS h hg
      exact hM ⟨_, lD hx⟩ hx⟩ _ (IsUnitaryRepCharacter.comp cf a') fun x hx => t x (h.1 _ hx)
  replace e (x : D) : f' x.1.2 = s x * tr ρ (a x) := e x
  refine ⟨(s.toMonoidHom.comp (Subgroup.inclusion QD))⁻¹, fun p => ⟨fun b hb => ?_, fun sp => inv_eq_one.2 ?_⟩⟩
  · have e1 := e (Subgroup.inclusion QD p)
    have e2 := t 1 (h.1 _ (one_mem _))
    have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast i.1.ne'
    rw [show (Subgroup.inclusion QD p).1.2 = (1 : D).1.2 from (congrArg Prod.snd hb :), e2, map_one, tr_one, tr, c b _ (congrArg Prod.fst hb)] at e1
    refine inv_eq_of_mul_eq_one_right (Circle.ext (mul_right_cancel₀ d0 ?_))
    simpa [mul_assoc] using e1.symm
  · obtain ⟨x, hx, ne⟩ := dagger o i (a (Subgroup.inclusion QD p))
    obtain ⟨x', m⟩ := Φ_G0 hS h hx
    have e1 := e (Subgroup.inclusion QD p * ⟨_, lD m⟩)
    rw [t _ (sp.2 _ (Subgroup.mul_mem_sup (Subgroup.mem_zpowers _) m)), map_mul s, mem_continuousHomKer_iff.1 (ks (show ⟨_, lD m⟩ ∈ Φ.subgroupOf D from m)), mul_one] at e1
    exact Circle.ext (mul_right_cancel₀ ne (e1.symm.trans (one_mul _).symm))

end GeneralLinearForms.Unique
