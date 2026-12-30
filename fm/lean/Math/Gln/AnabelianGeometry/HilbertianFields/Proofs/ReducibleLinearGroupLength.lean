import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.SubAndQuotientRepresentations
set_option autoImplicit false
theorem HilbertianFields.HilbertianProofs.reducibleLinearGroupLength_of_lengthExtension (lex : HilbertianFields.AbelianSimpleLengthExtension) (lsm : HilbertianFields.AbelianSimpleLengthElementaryBounds) : HilbertianFields.ReducibleLinearGroupLength := by
  intro k G V _ _ _ _ _ _ ρ n c lin inj le ⟨W, b, t, h⟩
  have step : ∀ (H U : Type) [Group H] [Finite H] [AddCommGroup U] [Module k U] [FiniteDimensional k U] (σ : Representation k H U) (m : ℕ),
      Module.finrank k U ≤ n → HilbertianFields.AbelianSimpleLengthLE m (MonoidHom.ker σ) → HilbertianFields.AbelianSimpleLengthLE (c + m) H := fun H U _ _ _ _ _ σ m d l => by
    obtain ⟨σ', i⟩ := HilbertianFields.HilbertianProofs.SubAndQuotientRepresentationsLemmas.exists_injective_representation_quotient_ker σ
    refine lex H _ (QuotientGroup.mk' (MonoidHom.ker σ)) c m ?_ (lin _ U σ' i d) ?_
    · rw [MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _)]
      infer_instance
    · rw [QuotientGroup.ker_mk']
      exact l
  obtain ⟨σ, τ, cm⟩ := HilbertianFields.HilbertianProofs.SubAndQuotientRepresentationsLemmas.exists_sub_quotient_representations_kernel_comm ρ inj W fun g => h g (Subgroup.mem_top g)
  obtain ⟨d, d'⟩ := HilbertianFields.HilbertianProofs.SubAndQuotientRepresentationsLemmas.finrank_le_and_finrank_quotient_le b t le
  exact step G W σ _ d (step _ _ (τ.comp (MonoidHom.ker σ).subtype) 1 d' ((lsm _).2.2.1 fun x y => Subtype.ext (Subtype.ext (cm _ _ x.1.2 x.2 y.1.2 y.2))))
