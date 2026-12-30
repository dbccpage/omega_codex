import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UnramifiedCompositum.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TameExtensionGeneratorMap

open IntermediateFieldPreimage TameExtensionGenerators

variable {F F' : Type} [Field F] [Field F']

theorem gen_map (p : ℕ) (P : ValuationSubring (HE.Cl (RatFunc F)) → Prop)
    (P' : ValuationSubring (HE.Cl (RatFunc F')) → Prop)
    (ψ : HE.Cl (RatFunc F) ≃+* HE.Cl (RatFunc F'))
    (hk : ∀ x, ψ x ∈ HE.kz (F := F') p ↔ x ∈ HE.kz (F := F) p)
    (hP : ∀ w' : ValuationSubring (HE.Cl (RatFunc F')), w' ≠ ⊤ → P' w' →
      P (w'.comap ψ.toRingHom)) :
    ∀ y ∈ gen p P, ψ y ∈ gen p P' := by
  intro y hy
  let S := pull (K := RatFunc F) ψ.toRingHom (gen p P')
    (fun r => kz_le_generated p P' _ ((hk _).2 (IntermediateField.algebraMap_mem _ r)))
  suffices h : gen p P ≤ S from h hy
  refine iSup_le fun E => ?_
  obtain ⟨E, hfd, hgal, hsol, hcop, hram⟩ := E
  intro y hy
  let E' : IntermediateField (HE.kz (F := F') p) (HE.Cl (RatFunc F')) :=
    { E.toSubfield.map ψ.toRingHom with
      algebraMap_mem' := fun r => ⟨ψ.symm r,
        E.algebraMap_mem ⟨ψ.symm r, (hk _).1 (by simpa using r.2)⟩, by simp⟩ }
  have hmem : ∀ x', x' ∈ E' ↔ ∃ x ∈ E, ψ x = x' := fun x' => Subfield.mem_map
  let ψk : HE.kz (F := F) p ≃+* HE.kz (F := F') p :=
    { toFun := fun k => ⟨ψ k, (hk k).2 k.2⟩
      invFun := fun k' => ⟨ψ.symm k', (hk _).1 (by simpa using k'.2)⟩
      left_inv := fun k => Subtype.ext (by simp)
      right_inv := fun k' => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let e : E ≃+* E' :=
    { toFun := fun x => ⟨ψ x, (hmem _).2 ⟨x, x.2, rfl⟩⟩
      invFun := fun x' => ⟨ψ.symm x', by
        obtain ⟨x, hx, h⟩ := (hmem _).1 x'.2
        rw [← h, ψ.symm_apply_apply]; exact hx⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x' => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  obtain ⟨hfd', hrank, hgal', ⟨gi⟩⟩ := semi ψk e (fun k => rfl)
  have hgood : FiniteDimensional (HE.kz (F := F') p) E' ∧ IsGalois (HE.kz (F := F') p) E' ∧
      Group.IsSolvable (E' ≃ₐ[HE.kz (F := F') p] E') ∧
      Nat.Coprime (Module.finrank (HE.kz (F := F') p) E') p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc F')), w ≠ ⊤ → P' w →
        ∀ g : HE.GK (RatFunc F'), (∀ x ∈ HE.kz (F := F') p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E', g x = x := by
    refine ⟨hfd' hfd, hgal' hgal, solvable_of_surjective (f := gi.toMonoidHom) gi.surjective,
      hrank ▸ hcop, ?_⟩
    intro w' hw' hPw g' hfix hin x hx
    obtain ⟨x0, hx0, rfl⟩ := (hmem _).1 hx
    let w := w'.comap ψ.toRingHom
    have hw : w ≠ ⊤ := by
      intro htop; apply hw'; ext a
      simp only [ValuationSubring.mem_top, iff_true]
      have : ψ.symm a ∈ w := htop ▸ ValuationSubring.mem_top _
      simpa [w, ValuationSubring.mem_comap] using this
    let gr : HE.Cl (RatFunc F) ≃+* HE.Cl (RatFunc F) := (ψ.trans g'.toRingEquiv).trans ψ.symm
    have hgr : ∀ a, gr a = ψ.symm (g' (ψ a)) := fun a => rfl
    have hfixk : ∀ a ∈ HE.kz (F := F) p, gr a = a := fun a ha => by
      rw [hgr, hfix _ ((hk a).2 ha)]; simp
    let g : HE.GK (RatFunc F) := AlgEquiv.ofRingEquiv (f := gr)
      (fun r => hfixk _ (IntermediateField.algebraMap_mem _ r))
    have hg : ∀ a, g a = ψ.symm (g' (ψ a)) := fun a => rfl
    have hgin : HE.InertAt g w := by
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · simp only [w, ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hg,
          RingEquiv.apply_symm_apply]
        exact hin.1 _
      · rw [val_lt_one_iff]
        have h2 := hin.2 (ψ a) ha
        rw [val_lt_one_iff] at h2
        have e1 : ψ (g a - a) = g' (ψ a) - ψ a := by simp [hg]
        rcases h2 with h2 | h2
        · left; apply ψ.injective; rw [e1, h2, map_zero]
        · right; intro h3; apply h2
          have : ψ (g a - a)⁻¹ ∈ w' := h3
          rwa [map_inv₀, e1] at this
    have := hram w hw (hP w' hw' hPw) g (fun a ha => hfixk a ha) hgin x0 hx0
    have e2 : g' (ψ x0) = ψ (g x0) := by simp [hg]
    rw [e2, this]
  exact (le_iSup (fun E : {E : IntermediateField (HE.kz (F := F') p) (HE.Cl (RatFunc F')) //
      FiniteDimensional (HE.kz (F := F') p) E ∧ IsGalois (HE.kz (F := F') p) E ∧
      Group.IsSolvable (E ≃ₐ[HE.kz (F := F') p] E) ∧
      Nat.Coprime (Module.finrank (HE.kz (F := F') p) E) p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc F')), w ≠ ⊤ → P' w →
        ∀ g : HE.GK (RatFunc F'), (∀ x ∈ HE.kz (F := F') p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E.1, g x = x} => E.1.restrictScalars (RatFunc F')) ⟨E', hgood⟩)
    ((hmem _).2 ⟨y, hy, rfl⟩)

end TameExtensionGeneratorMap
end G
end PadicSections
