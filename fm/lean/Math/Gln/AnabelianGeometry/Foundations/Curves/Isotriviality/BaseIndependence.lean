import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

private theorem indep_iff {F E : Type} [Field F] [Field E] (j : F →+* E) (x : Fin 2 → F) :
    AlgebraicIndependent (⊥ : Subfield F) x ↔ AlgebraicIndependent (⊥ : Subfield E) (j ∘ x) := by
  have hmem : ∀ a : (⊥ : Subfield F), j a ∈ (⊥ : Subfield E) := fun a => by
    rw [← Subfield.map_bot j]; exact Subfield.mem_map.2 ⟨a, a.2, rfl⟩
  let f : (⊥ : Subfield F) →+* (⊥ : Subfield E) := (j.comp (⊥ : Subfield F).subtype).codRestrict _ hmem
  have hf : Function.Injective f := fun a b h => Subtype.ext (j.injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := fun b => by
    have hb : (b : E) ∈ (⊥ : Subfield F).map j := by rw [Subfield.map_bot]; exact b.2
    obtain ⟨a, ha, hab⟩ := Subfield.mem_map.1 hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  have hc : (algebraMap (⊥ : Subfield E) E).comp f = j.comp (algebraMap (⊥ : Subfield F) F) := by
    ext a; rfl
  exact ⟨fun H => H.ringHom_of_comp_eq f j hs j.injective hc, fun H => H.of_ringHom_of_comp_eq f j hf hc⟩

theorem moB_holds : MoB := by
  intro k Ω _ _ _ Fk _ _ M hok
  obtain ⟨-, -, hLk⟩ := hok
  obtain ⟨h1, -, hFL, -⟩ := hLk
  have hA : (algebraMap Ω M.C.F '' (k0 k k Ω : Set Ω)) = M.j '' Set.range (algebraMap k Fk) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := (AlgHom.mem_fieldRange).1 hx
      exact ⟨algebraMap k Fk c, ⟨c, rfl⟩, by rw [h1]; rfl⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨algebraMap k Ω c, (AlgHom.mem_fieldRange).2 ⟨c, rfl⟩, (h1 c).symm⟩
  have hcl : ∀ S : Set Fk, Subfield.closure (M.j '' S) = (Subfield.closure S).map M.j :=
    fun S => (RingHom.map_field_closure M.j S).symm
  have hinj : Function.Injective M.j := M.j.injective
  have hind : ∀ x y : Fk, AlgebraicIndependent (⊥ : Subfield Fk) ![x, y] ↔
      AlgebraicIndependent (⊥ : Subfield M.C.F) ![M.j x, M.j y] := by
    intro x y
    rw [indep_iff M.j]
    have : (M.j ∘ ![x, y]) = ![M.j x, M.j y] := by ext i; fin_cases i <;> rfl
    rw [this]
  constructor
  · intro hMo J hJ
    have hJs : (J : Set M.C.F) ⊆ Set.range M.j := by
      intro x hx
      have : x ∈ M.C.FunctionSubfieldOver (k0 k k Ω) := hJ ▸ Subfield.subset_closure (Or.inr hx)
      rw [hFL] at this
      exact (RingHom.mem_fieldRange).1 this
    let J' : Finset Fk := J.preimage M.j hinj.injOn
    have hJ' : M.j '' (J' : Set Fk) = J := by
      simp only [J', Finset.coe_preimage]
      exact Set.image_preimage_eq_of_subset hJs
    have hmap : (Subfield.closure (Set.range (algebraMap k Fk) ∪ (J' : Set Fk))).map M.j =
        (⊤ : Subfield Fk).map M.j := by
      rw [← hcl, Set.image_union, hJ', ← hA, hJ, hFL, RingHom.fieldRange_eq_map]
    have htop : Subfield.closure (Set.range (algebraMap k Fk) ∪ (J' : Set Fk)) = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      have hx : M.j x ∈ (⊤ : Subfield Fk).map M.j := Subfield.mem_map.2 ⟨x, trivial, rfl⟩
      rw [← hmap] at hx
      obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.1 hx
      exact hinj hxy ▸ hy
    obtain ⟨x, hx, y, hy, hxy⟩ := hMo J' htop
    exact ⟨M.j x, Finset.mem_preimage.1 hx, M.j y, Finset.mem_preimage.1 hy, (hind x y).1 hxy⟩
  · intro hMoC J hJ
    obtain ⟨x', hx', y', hy', hxy⟩ := hMoC (J.image M.j) (by
      rw [Finset.coe_image, hA, ← Set.image_union, hcl, hJ, hFL, RingHom.fieldRange_eq_map])
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact ⟨x, hx, y, hy, (hind x y).2 hxy⟩

end PadicSections.G.Mv
