import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RepresentationTheory.FiniteIndex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open CategoryTheory ArtinAllFields.Ch

theorem vanishes_of_local {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M] (ρ : Representation ℤ Δ M)
    (h : ∀ s : Finset M, ∃ P e : M →+ M, (∀ g x, P (ρ g x) = ρ g (P x)) ∧ (∀ x, ∑ g, ρ g⁻¹ (e (ρ g x)) = P x) ∧ ∀ x ∈ s, P x = x) :
    Vanishes ρ 0 := by
  classical
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  let A := Rep.of ρ
  let B := Rep.res (⊥ : Subgroup Δ).subtype A
  have Z : Limits.IsZero (groupHomology (Rep.coind (⊥ : Subgroup Δ).subtype B) (n + 1)) :=
    (isZero_groupHomology_succ_of_subsingleton B n).of_iso
      ((groupHomology.functor ℤ Δ (n + 1)).mapIso (Rep.indCoindIso B).symm ≪≫ groupHomology.indIso ⊥ B (n + 1))
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  suffices ∀ x : groupHomology A (n + 1), x = 0 by rw [this x, this y]
  intro x
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (groupHomology.π A (n + 1))).1 (HomologicalComplex.instEpiHomologyπ _ _) x
  set z := (groupHomology.iCycles A (n + 1)).hom c
  obtain ⟨P, e, hc, hn, hs⟩ := h (z.support.image z)
  let Φ : A ⟶ A := Rep.ofHom ⟨P.toIntLinearMap, fun g => LinearMap.ext fun x => hc g x⟩
  let ι : A ⟶ Rep.coind (⊥ : Subgroup Δ).subtype B := Rep.resCoindToHom _ _ _ (𝟙 B)
  let r : Rep.coind (⊥ : Subgroup Δ).subtype B ⟶ A :=
    Rep.ofHom ⟨⟨⟨fun f => ∑ g, ρ g⁻¹ (e (f.1 g)), by simp [Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum]⟩, fun t => LinearMap.ext fun f => by
      change ∑ g, ρ g⁻¹ (e (f.1 (g * t))) = ρ t (∑ g, ρ g⁻¹ (e (f.1 g)))
      rw [map_sum]; exact Fintype.sum_equiv (.mulRight t) _ _ (by simp)⟩
  have fac : ι ≫ r = Φ := by ext x; exact hn x
  have zero : groupHomology.map (B := A) (MonoidHom.id Δ) Φ (n + 1) = 0 := by
    rw [← fac]
    rw [← groupHomology.functor_map]
    rw [Functor.map_comp, Z.eq_zero_of_src ((groupHomology.functor ℤ Δ (n + 1)).map r)]
    exact Limits.comp_zero
  have fix : groupHomology.cyclesMap (B := A) (MonoidHom.id Δ) Φ (n + 1) c = c := by
    apply (ModuleCat.mono_iff_injective (groupHomology.iCycles A (n + 1))).1 inferInstance
    have := congrArg (fun f => f.hom c) (HomologicalComplex.cyclesMap_i (groupHomology.chainsMap (B := A) (MonoidHom.id Δ) Φ) (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, groupHomology.chainsMap_id_f_hom_eq_mapRange]
    ext a
    by_cases m : a ∈ z.support
    · exact hs _ (Finset.mem_image_of_mem z m)
    · rw [Finsupp.notMem_support_iff] at m
      change P (z a) = z a
      rw [m, map_zero]
  have := congrArg (fun f => f.hom c) (groupHomology.π_map (B := A) (MonoidHom.id Δ) Φ (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, zero, fix] at this
  exact this.symm.trans rfl

end ArtinAllFieldsProofs.FineGroupModule
