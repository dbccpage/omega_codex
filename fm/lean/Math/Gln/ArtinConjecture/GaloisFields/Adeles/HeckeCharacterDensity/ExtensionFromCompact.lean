import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PrincipalIdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
namespace ArtinGaloisProofs.e_dens
open ArtinGalois.LocalGlobalCompatibilityInputs

variable {F : Type} [Field F] [NumberField F]

theorem princ_closed : IsClosed ((ArtinGaloisProofs.GrunwaldWangTheorem.princ F).range : Set (RamanujanSelberg.Ad F)ˣ) := by
  have e : ((ArtinGaloisProofs.GrunwaldWangTheorem.princ F).range : Set (RamanujanSelberg.Ad F)ˣ) = (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (F := F)) ⁻¹' ((AutomorphicRepresentationsGL.principalIdele₂ F).range : Set _) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat y).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (F := F)).injective ?_⟩
      exact (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat y).trans hy
  rw [e]
  exact NonSolubleDescent.CoboundaryLemmas.rat_closed.preimage (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (F := F)).continuous

theorem principal_idele_eq_one_of_mem (S : Finset (RamanujanSelberg.Pl F)) (y : Fˣ) (h : ArtinGaloisProofs.GrunwaldWangTheorem.princ F y ∈ IdelesSupportedOn S) : y = 1 := by
  have : Infinite (HeightOneSpectrum (𝓞 F)) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  have h1 : algebraMap F (v.adicCompletion F) (y : F) = 1 := h v hv
  have h2 : (y : F) = 1 := by
    rw [← map_one (algebraMap F (v.adicCompletion F))] at h1
    exact (algebraMap F (v.adicCompletion F)).injective h1
  exact Units.ext h2

theorem clause2 (hE : IdeleClassCharacterExtension) (S : Finset (RamanujanSelberg.Pl F)) (B : Subgroup (RamanujanSelberg.Ad F)ˣ) (ξ : B →* Circle)
    (hBS : (B : Set (RamanujanSelberg.Ad F)ˣ) ⊆ IdelesSupportedOn S) (hξ : Continuous ξ) (hB : IsCompact (B : Set (RamanujanSelberg.Ad F)ˣ)) :
    ∃ χ, IsUnitaryHeckeCharacter₇ χ ∧ ∀ y : B, χ y.1 = ξ y := by
  let R := (ArtinGaloisProofs.GrunwaldWangTheorem.princ F).range
  let f : B × R →* (RamanujanSelberg.Ad F)ˣ := B.subtype.coprod R.subtype
  have hf : ∀ s : B × R, f s = s.1.1 * s.2.1 := fun s => rfl
  let g : B × R →* Circle := ξ.comp (MonoidHom.fst _ _)
  have fk : f.rangeRestrict.ker ≤ g.ker := by
    rintro ⟨b, r⟩ h
    have h' : b.1 * r.1 = 1 := congrArg Subtype.val h
    obtain ⟨y, hy⟩ := r.2
    have hb : b.1 = ArtinGaloisProofs.GrunwaldWangTheorem.princ F y⁻¹ := by
      rw [map_inv, hy]; exact eq_inv_of_mul_eq_one_left h'
    have y1 : y⁻¹ = 1 := principal_idele_eq_one_of_mem S y⁻¹ (hb ▸ hBS b.2)
    have : b = 1 := Subtype.ext (by rw [hb, y1, map_one]; rfl)
    show ξ b = 1
    rw [this, map_one]
  let μ : f.range →* Circle := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g, fk⟩
  have hμ : ∀ s, μ (f.rangeRestrict s) = ξ s.1 := fun s =>
    (f.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv f.rangeRestrict_surjective)
      ⟨g, fk⟩ s)
  have hcpt : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have himg : ∀ Z : Set Circle, Subtype.val '' (μ ⁻¹' Z) = (Subtype.val '' (ξ ⁻¹' Z) : Set (RamanujanSelberg.Ad F)ˣ) * ((ArtinGaloisProofs.GrunwaldWangTheorem.princ F).range : Set (RamanujanSelberg.Ad F)ˣ) := by
    intro Z
    ext x
    constructor
    · rintro ⟨⟨_, s, rfl⟩, h, rfl⟩
      have h' : ξ s.1 ∈ Z := by
        have := hμ s
        simp only [Set.mem_preimage] at h
        rw [show (⟨f s, s, rfl⟩ : f.range) = f.rangeRestrict s from rfl, this] at h
        exact h
      exact ⟨s.1.1, ⟨s.1, h', rfl⟩, s.2.1, s.2.2, (hf s).symm⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, r, hr, rfl⟩
      refine ⟨f.rangeRestrict (b, ⟨r, hr⟩), ?_, rfl⟩
      simp only [Set.mem_preimage]
      rw [hμ]; exact hb
  have hμc : Continuous μ := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    have hc : IsClosed (Subtype.val '' (μ ⁻¹' Z) : Set (RamanujanSelberg.Ad F)ˣ) := by
      rw [himg]
      exact princ_closed.mul_left_of_isCompact ((hZ.preimage hξ).isCompact.image continuous_subtype_val)
    rw [← Set.preimage_image_eq (μ ⁻¹' Z) Subtype.val_injective]
    exact hc.preimage continuous_subtype_val
  have hRc : IsClosed (f.range : Set (RamanujanSelberg.Ad F)ˣ) := by
    have := himg Set.univ
    rw [Set.preimage_univ, Set.preimage_univ, Set.image_univ, Set.image_univ, Subtype.range_val,
      Subtype.range_val] at this
    rw [this]
    exact princ_closed.mul_left_of_isCompact hB
  obtain ⟨χ, hχ, e⟩ := hE F f.range μ hRc hμc fun y => by
    refine ⟨⟨(1, ⟨_, y, rfl⟩), by simp [f]; rfl⟩, ?_⟩
    have := hμ (1, ⟨_, y, rfl⟩)
    rw [map_one] at this
    exact (congrArg μ (Subtype.ext (by simp [f]; rfl))).trans this
  refine ⟨χ, hχ, fun y => ?_⟩
  have h1 := e ⟨f (y, 1), (y, 1), rfl⟩
  have h2 : μ ⟨f (y, 1), (y, 1), rfl⟩ = ξ y := hμ (y, 1)
  have h3 : f (y, 1) = y.1 := by simp [f]
  calc χ y.1 = χ (f (y, 1)) := by rw [h3]
    _ = _ := h1
    _ = ξ y := h2

end ArtinGaloisProofs.e_dens
