import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.LinearGaloisCompositum
theorem exists_injective_representation_range {G H k : Type} [Group G] [Group H] [Field k] {n : ℕ} (φ : G →* H) (ρ : H →* GL (Fin n) k) (h : Function.Injective ρ) :
    ∃ τ : Representation k φ.range (Fin n → k), Function.Injective τ :=
  ⟨(Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toMonoidHom.comp ((Units.coeHom _).comp (ρ.comp φ.range.subtype)),
    (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).injective.comp (Units.val_injective.comp (h.comp Subtype.val_injective))⟩

variable {K E : Type} [Field K] [Field E] [Algebra K E]
theorem smul_eq_of_mem_sSup_fixingSubgroup {T : Set (IntermediateField K E)} {b : Gal(E/K)} (h : ∀ L ∈ T, b ∈ L.fixingSubgroup) {x : E} (m : x ∈ sSup T) : b • x = x := by
  have : sSup T ≤ IntermediateField.fixedField (Subgroup.zpowers b) := sSup_le fun L l => (IntermediateField.le_iff_le _ _).2 ((Subgroup.zpowers_le).2 (h L l))
  exact this m ⟨b, Subgroup.mem_zpowers b⟩

theorem exists_restriction_hom_ker_eq_fixingSubgroup (L : IntermediateField K E) [FiniteDimensional K L] [Normal K L] : ∃ φ : Gal(E/K) →* Gal(L/K), φ.ker = L.fixingSubgroup ∧ IsOpen (φ.ker : Set Gal(E/K)) :=
  ⟨AlgEquiv.restrictNormalHom L, L.restrictNormalHom_ker, L.restrictNormalHom_ker ▸ L.fixingSubgroup_isOpen⟩

theorem compactSpace_and_isOpen_stabilizer [IsGalois K E] : CompactSpace Gal(E/K) ∧ ∀ x : E, IsOpen (MulAction.stabilizer Gal(E/K) x : Set Gal(E/K)) :=
  ⟨inferInstance, fun x => stabilizer_isOpen_of_isIntegral x⟩
end HilbertianFields.HilbertianProofs.LinearGaloisCompositum
