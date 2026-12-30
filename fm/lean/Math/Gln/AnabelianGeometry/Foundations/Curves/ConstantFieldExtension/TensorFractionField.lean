import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Part06

noncomputable section

open scoped TensorProduct

namespace PadicSections.G.FractionFieldExtension

theorem frac_of {Ω E T : Type} [Field Ω] [Field E] [CommRing T] [Algebra Ω E] [Algebra Ω T]
    (φ : T →ₐ[Ω] E) (s : Set E) (hs : s ⊆ φ.range) (hcl : Subfield.closure s = ⊤) :
    IsFractionRing φ.range E := by
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ Subfield.closure s := by rw [hcl]; trivial
  obtain ⟨y, hy, w, hw, rfl⟩ := (Subfield.mem_closure_iff).mp hz
  have hle : Subring.closure s ≤ φ.range.toSubring := Subring.closure_le.mpr hs
  exact ⟨⟨y, hle hy⟩, ⟨w, hle hw⟩, rfl⟩

theorem ext_holds : PadicSections.G.FieldMapExtensionStatement.Ext := by
  intro k Ω E E' A A' _ _ _ _ _ _ _ _ _ _ _ ι ι' hι hι' hcl hli hli' a
  letI : Algebra k E := ((algebraMap Ω E).comp (algebraMap k Ω)).toAlgebra
  haveI : IsScalarTower k Ω E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra k E' := ((algebraMap Ω E').comp (algebraMap k Ω)).toAlgebra
  haveI : IsScalarTower k Ω E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let κ : A →ₐ[k] E := { ι with commutes' := hι }
  let κ' : A' →ₐ[k] E' := { ι' with commutes' := hι' }
  let φ := Algebra.TensorProduct.lift (Algebra.ofId Ω E) κ (fun _ _ => Commute.all _ _)
  let φ' := Algebra.TensorProduct.lift (Algebra.ofId Ω E') κ' (fun _ _ => Commute.all _ _)
  have hφ : Function.Injective φ := PadicSections.G.LinearIndependenceInjective.inj_of κ (fun n x hx => hli n x hx)
  have hφ' : Function.Injective φ' := PadicSections.G.LinearIndependenceInjective.inj_of κ' (fun n x hx => hli' n x hx)
  let ψ : Ω ⊗[k] A →ₐ[Ω] Ω ⊗[k] A' := Algebra.TensorProduct.map (AlgHom.id Ω Ω) a
  have hψ : Function.Injective ψ := by
    have h0 := Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) a.toLinearMap
      a.toRingHom.injective
    have : ⇑ψ = ⇑(a.toLinearMap.lTensor Ω) := by
      funext t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [ψ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [this]; exact h0
  let s : Set E := Set.range (algebraMap Ω E) ∪ Set.range ι
  have hs : s ⊆ φ.range := by
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    · exact φ.range.algebraMap_mem c
    · exact ⟨1 ⊗ₜ x, by simp [φ, κ]⟩
  haveI := frac_of φ s hs hcl
  let e := AlgEquiv.ofInjective φ hφ
  let g : φ.range →ₐ[Ω] E' := (φ'.comp ψ).comp e.symm.toAlgHom
  have hg : Function.Injective g := (hφ'.comp hψ).comp e.symm.injective
  let J : E →ₐ[Ω] E' := IsFractionRing.liftAlgHom (K := E) hg
  have hJ : ∀ x : A, J (ι x) = ι' (a x) := by
    intro x
    have h1 : ι x = algebraMap φ.range E (e (1 ⊗ₜ x)) := by simp [e, φ, κ]
    rw [h1]
    simp only [J, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    simp [g, ψ, φ', κ']
  refine ⟨J, fun J' => ⟨fun hJ' => ?_, fun hJ' => ?_⟩, fun ha hcl' => ?_⟩
  · apply AlgHom.coe_ringHom_injective
    apply RingHom.ext; intro z
    have hz : z ∈ Subfield.closure s := by rw [hcl]; trivial
    refine RingHom.eqOn_field_closure ?_ hz
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    · simp
    · have := RingHom.congr_fun hJ' x
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom] at this
      simp [this, hJ]
  · rw [hJ']
    exact RingHom.ext fun x => by simp [hJ]
  · refine ⟨J.toRingHom.injective, ?_⟩
    intro y
    have hy : y ∈ Subfield.closure (Set.range (algebraMap Ω E') ∪ Set.range ι') := by
      rw [hcl']; trivial
    have hle : Subfield.closure (Set.range (algebraMap Ω E') ∪ Set.range ι') ≤
        (J : E →+* E').fieldRange := by
      rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨algebraMap Ω E c, J.commutes c⟩
      · obtain ⟨x, rfl⟩ := ha.2 y
        exact ⟨ι x, hJ x⟩
    obtain ⟨z, hz⟩ := hle hy
    exact ⟨z, hz⟩

end PadicSections.G.FractionFieldExtension
