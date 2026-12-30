import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.FirstStepBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.condJ

section chain
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev inclusionAlgebra₂ {E E' : IntermediateField K L} (h : E ≤ E') : Algebra E E' :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

def extEq {E E' : IntermediateField K L} (h : E ≤ E') :
    letI := inclusionAlgebra₂ h; IntermediateField.extendScalars h ≃ₐ[E] E' :=
  letI := inclusionAlgebra₂ h
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun x => ⟨x.1, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

theorem inc_tower {E E' : IntermediateField K L} (h : E ≤ E') : letI := inclusionAlgebra₂ h; IsScalarTower K E E' := by
  letI := inclusionAlgebra₂ h
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem ext_galois {E E' : IntermediateField K L} (h : E ≤ E') (hg : IsGalois E (IntermediateField.extendScalars h)) :
    letI := inclusionAlgebra₂ h; IsGalois E E' :=
  letI := inclusionAlgebra₂ h; (extEq h).transfer_galois.1 hg

theorem ext_finrank {E E' : IntermediateField K L} (h : E ≤ E') :
    letI := inclusionAlgebra₂ h; Module.finrank E (IntermediateField.extendScalars h) = Module.finrank E E' :=
  letI := inclusionAlgebra₂ h; (extEq h).toLinearEquiv.finrank_eq

def topEq {E : IntermediateField K L} (h : E ≤ ⊤) : IntermediateField.extendScalars h ≃+* L where
  toFun x := (x : L)
  invFun y := ⟨y, show y ∈ (⊤ : IntermediateField K L) from IntermediateField.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem top_comm {E : IntermediateField K L} (h : E ≤ ⊤) :
    (algebraMap E L).comp (RingEquiv.refl E : E →+* E) =
      ((topEq h : IntermediateField.extendScalars h ≃+* L) : IntermediateField.extendScalars h →+* L).comp
        (algebraMap E (IntermediateField.extendScalars h)) := by
  ext x; rfl

theorem top_gal {E : IntermediateField K L} (h : E ≤ ⊤) (hg : IsGalois E (IntermediateField.extendScalars h)) :
    IsGalois E L :=
  IsGalois.of_equiv_equiv (f := RingEquiv.refl E) (g := topEq h) (top_comm h)

theorem top_finrank {E : IntermediateField K L} (h : E ≤ ⊤) :
    Module.finrank E (IntermediateField.extendScalars h) = Module.finrank E L :=
  Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl E) (topEq h) (top_comm h)

theorem bot_comm {E : IntermediateField K L} (h : ⊥ ≤ E) :
    (algebraMap K E).comp ((IntermediateField.botEquiv K L).toRingEquiv : (⊥ : IntermediateField K L) →+* K) =
      (((extEq h).toRingEquiv : IntermediateField.extendScalars h ≃+* E) : IntermediateField.extendScalars h →+* E).comp
        (algebraMap (⊥ : IntermediateField K L) (IntermediateField.extendScalars h)) := by
  ext x
  obtain ⟨y, rfl⟩ := (IntermediateField.botEquiv K L).symm.surjective x
  simp [IntermediateField.botEquiv_symm, extEq]
  rfl

theorem bot_gal {E : IntermediateField K L} (h : ⊥ ≤ E)
    (hg : IsGalois (⊥ : IntermediateField K L) (IntermediateField.extendScalars h)) : IsGalois K E :=
  IsGalois.of_equiv_equiv (f := (IntermediateField.botEquiv K L).toRingEquiv) (g := (extEq h).toRingEquiv) (bot_comm h)

theorem bot_finrank {E : IntermediateField K L} (h : ⊥ ≤ E) :
    Module.finrank (⊥ : IntermediateField K L) (IntermediateField.extendScalars h) = Module.finrank K E :=
  Algebra.finrank_eq_of_equiv_equiv (IntermediateField.botEquiv K L).toRingEquiv (extEq h).toRingEquiv (bot_comm h)

theorem chain (P : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F], Prop) (R0 : Prop)
    (hstep : ∀ (F F' : Type) [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra K F] [Algebra F F']
      [Algebra K F'] [IsScalarTower K F F'], IsGalois F F' → (Module.finrank F F').Prime → P F' → P F)
    (hbot : ∀ (F' : Type) [Field F'] [NumberField F'] [Algebra K F'], IsGalois K F' →
      (Module.finrank K F').Prime → P F' → R0)
    (hdeg : (⊥ : IntermediateField K L) = ⊤ → R0) (htop : P L) (ht : SolubleTowers.IsTower K L) : R0 := by
  unfold SolubleTowers.IsTower at ht
  have key : ∀ E : IntermediateField K L, Relation.ReflTransGen (fun E E' : IntermediateField K L =>
      ∃ h : E ≤ E', IsGalois E (IntermediateField.extendScalars h) ∧
        (Module.finrank E (IntermediateField.extendScalars h)).Prime) E ⊤ → E = ⊤ ∨ P E := by
    intro E hE
    induction hE using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | head h' _ ih =>
      obtain ⟨hle, hg, hp⟩ := h'
      right
      rcases ih with e | hc
      · subst e
        exact hstep _ L (top_gal hle hg) (top_finrank hle ▸ hp) htop
      · letI := inclusionAlgebra₂ hle
        haveI := inc_tower hle
        exact hstep _ _ (ext_galois hle hg) (ext_finrank hle ▸ hp) hc
  rcases ht.cases_head with e | ⟨c, ⟨hle, hg, hp⟩, hc⟩
  · exact hdeg e
  · have hg' := bot_gal hle hg
    have hp' := bot_finrank hle ▸ hp
    rcases key c hc with e | hPc
    · subst e
      exact hbot L ((IntermediateField.topEquiv (F := K) (E := L)).transfer_galois.1 hg') (by rw [← IntermediateField.finrank_top']; exact hp') htop
    · exact hbot c hg' hp' hPc
end chain
end ArtinGaloisProofs.condJ
