import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
import Gln.ArtinConjecture.AllFields.Chains.Syzygy
import Gln.ArtinConjecture.AllFields.Chains.Corestriction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.NormalSubgroupHochschildSerre
open ArtinAllFields.Ch ArtinAllFields.Ch.Sys
attribute [-simp] Subgroup.coe_subtype

theorem exists_cover {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] {Φ : ArtinAllFields.Ch.Sys R Γ I A}
    (v : Φ.Valid) (Δ : Subgroup Γ) [Δ.Normal] :
    ∃ τ : Representation R (Γ ⧸ Δ) (restrictToSubgroup Φ Δ).Ch, (∀ γ : Γ, τ (QuotientGroup.mk γ) = conjMap Φ Δ γ) ∧
      ArtinAllFields.Ch.Syzygy₂.Cover τ (ArtinAllFields.Ch.Corestriction₄.cor Φ Δ) := by
  set q : Γ →* Γ ⧸ Δ := QuotientGroup.mk' Δ with hq
  obtain ⟨τ, k⟩ := v.exists_deck Δ.subtype q Subtype.val_injective
    (by rw [Subgroup.range_subtype, hq, QuotientGroup.ker_mk']) (QuotientGroup.mk'_surjective Δ)
  have w := v.res Δ.subtype Subtype.val_injective
  have hτ (γ : Γ) (s : List I) (a : A) :
      τ (q γ) ((Φ.res Δ.subtype).of s a) = (Φ.res Δ.subtype).of (s.map (Φ.act γ)) (Φ.ρ γ a) := (k γ).2.2 s a
  have qΔ (δ : Δ) : q δ = 1 := (QuotientGroup.eq_one_iff _).2 δ.2
  have tt (γ' γ : Γ) (x : (restrictToSubgroup Φ Δ).Ch) : τ (q (γ' * γ⁻¹)) (τ (q γ) x) = τ (q γ') x := by
    rw [map_mul, map_inv, map_mul, Module.End.mul_apply, Representation.inv_self_apply]
  obtain ⟨fr, hfr⟩ := v.exists_frame
  have o := (Φ.res Δ.subtype).isCo_of
  have σ : Φ.IsCo fun s a => τ (q (fr s)) ((Φ.res Δ.subtype).of s a) :=
    ⟨fun a => by rw [Sys.of_eq_zero (Φ := Φ.res Δ.subtype) (.inl rfl)]; exact (τ _).map_zero, fun s => (o.post _).lin s, fun s => (o.post _).null s, fun γ s a _ _ => by
      by_cases n : s = []
      · subst n; simp
      · rw [hfr γ s n, ← hτ, tt]⟩
  have jc : (Φ.res Δ.subtype).IsCo fun s a => (Finsupp.lsingle (q (fr s)) ∘ₗ τ (q (fr s))) ((Φ.res Δ.subtype).of s a) :=
    ⟨fun a => by rw [Sys.of_eq_zero (Φ := Φ.res Δ.subtype) (.inl rfl)]; exact (Finsupp.lsingle _ ∘ₗ τ _).map_zero,
      fun s => (o.post _).lin s, fun s => (o.post _).null s, fun δ s a h _ => by
      by_cases n : s = []
      · subst n; simp
      · have e1 : fr (s.map ((Φ.res Δ.subtype).act δ)) = fr s * (δ : Γ)⁻¹ := hfr δ s n
        have e2 : q (fr s * (δ : Γ)⁻¹) = q (fr s) := by rw [map_mul, map_inv, qΔ δ, inv_one, mul_one]
        rw [e1, e2, w.of_act δ h]⟩
  refine ⟨τ, fun γ => (k γ).1, ⟨w.isDifferentialGraded₂, v.isDifferentialGraded₂, fun g => ?_, ArtinAllFields.Ch.Corestriction₄.isHom_cor v Δ, fun y => ?_, fun g x => ?_,
    fun ψ inv x z => ?_, ⟨(Φ.res Δ.subtype).desc fun s a => (Finsupp.lsingle (q (fr s)) ∘ₗ τ (q (fr s))) ((Φ.res Δ.subtype).of s a),
      fun g x => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective Δ g
    exact (k γ).2.1
  · refine Ch.ind' (p := fun y => ∃ x, ArtinAllFields.Ch.Corestriction₄.cor Φ Δ x = y) ⟨0, map_zero _⟩ (fun s _ a _ => ⟨_, ArtinAllFields.Ch.Corestriction₄.cor_of Δ s a⟩)
      (fun _ _ ⟨x, hx⟩ ⟨x', hx'⟩ => ⟨x + x', by rw [map_add, hx, hx']⟩) y
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective Δ g
    have e : ArtinAllFields.Ch.Corestriction₄.cor Φ Δ ∘ₗ τ (q γ) = ArtinAllFields.Ch.Corestriction₄.cor Φ Δ := Sys.hom_ext fun s _ a h => by
      rw [LinearMap.comp_apply, hτ, ArtinAllFields.Ch.Corestriction₄.cor_of, ArtinAllFields.Ch.Corestriction₄.cor_of]; exact v.of_act γ h
    exact LinearMap.congr_fun e x
  · have sec : ∀ x, ψ (Φ.desc (fun s a => τ (q (fr s)) ((Φ.res Δ.subtype).of s a)) (ArtinAllFields.Ch.Corestriction₄.cor Φ Δ x)) = ψ x := fun x =>
      Ch.ind' (p := fun x => ψ (Φ.desc (fun s a => τ (q (fr s)) ((Φ.res Δ.subtype).of s a)) (ArtinAllFields.Ch.Corestriction₄.cor Φ Δ x)) = ψ x)
        (by simp only [map_zero]) (fun s _ a h => by rw [ArtinAllFields.Ch.Corestriction₄.cor_of, σ.desc_of h]; exact inv _ _)
        (fun x y a b => by simp only [map_add, a, b]) x
    rw [← sec x, z, map_zero, map_zero]
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective Δ g
    refine Ch.ind' (p := fun x => (Φ.res Δ.subtype).desc (fun s a => (Finsupp.lsingle (q (fr s)) ∘ₗ τ (q (fr s)))
        ((Φ.res Δ.subtype).of s a)) (τ (q γ) x) = Finsupp.mapDomain (· * (q γ)⁻¹) ((Φ.res Δ.subtype).desc (fun s a =>
        (Finsupp.lsingle (q (fr s)) ∘ₗ τ (q (fr s))) ((Φ.res Δ.subtype).of s a)) x)) (by simp) (fun s n a h => ?_)
      (fun x y a b => by simp only [map_add, a, b, Finsupp.mapDomain_add]) x
    rw [hτ, jc.desc_of (v.sub_act γ s a h), jc.desc_of h]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.mapDomain_single]
    rw [hfr γ s n, ← hτ, tt, map_mul, map_inv]
  · refine Ch.ind' (p := fun x => (((Φ.res Δ.subtype).desc fun s a => (Finsupp.lsingle (q (fr s)) ∘ₗ τ (q (fr s)))
        ((Φ.res Δ.subtype).of s a)) x).sum (fun g y => τ g⁻¹ y) = x) (by rw [map_zero, Finsupp.sum_zero_index])
      (fun s _ a h => by rw [jc.desc_of h, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.sum_single_index,
        Representation.inv_self_apply]; exact map_zero _)
      (fun x y a b => by rw [map_add, Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _), a, b]) x

end ArtinAllFieldsProofs.StrataBlockAnnihilation.NormalSubgroupHochschildSerre
