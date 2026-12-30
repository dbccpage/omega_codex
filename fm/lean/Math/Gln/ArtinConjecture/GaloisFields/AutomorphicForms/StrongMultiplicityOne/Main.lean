import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.UnramifiedComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.StrongMultiplicityOneSatake₂
open LocalCorrespondence (lf)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem conj_eq {A B : Matrix (Fin n) (Fin n) ℂ} (X : GL (Fin n) ℂ) (h : B * X.val = X.val * A) :
    B = X.val * A * X⁻¹.val := by
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

theorem unr_of_iso {V U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) (hV : V.Unr) : U.Unr := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨?_, (WeilDeligneDictionary.WeilDeligneTempered.inv_top U).2 fun w hw => ?_⟩
  · rw [conj_eq X hN, hV.1]
    simp
  · rw [conj_eq X (hρ w), (WeilDeligneDictionary.WeilDeligneTempered.inv_top V).1 hV.2 w hw]
    simp

theorem charpoly_eq_of_iso₃ {V U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) (w : x.W) :
    (U.ρ w).charpoly = (V.ρ w).charpoly := by
  obtain ⟨X, -, hρ⟩ := h
  rw [conj_eq X (hρ w)]
  have := Matrix.charpoly_units_conj X (V.ρ w)
  rwa [← Matrix.coe_units_inv] at this

end ArtinGaloisProofs.StrongMultiplicityOneSatake₂

theorem ArtinGalois.Fam.localParametersOfSameSpace_holds : ArtinGalois.Fam.LocalParametersOfSameSpace := by
  intro hSm
  refine ⟨fun K _ n φ hn hφ ar ε r hL w => ⟨ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn φ hφ.1 hφ.2 r w,
    fun V V' h h' => ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique hn φ hφ.1 hL w V V' h h'⟩, ?_⟩
  intro K _ n φ hn hφ ar ε r hL w V a hP
  obtain ⟨σ, hσ, hiso⟩ := hP
  obtain ⟨π, -, hLk⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin n), π.Unitary ∧ RamanujanSelberg.Link φ π :=
    RamanujanSelberg.down K (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.mkF hn φ hφ.1)
  have hI := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hn hφ.2 hσ.2 π hLk
  have R := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.rec_unr hL σ π hI
  obtain ⟨Φ0, hΦ0⟩ := (RegularReciprocity.LocalGlobal₂.locSan.1.2.1.1 (LocalCorrespondence.lf w)).2.2
  have hSm' : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ := fun ψ hψ h0 => (hSm K n φ hn hφ ψ hψ h0).1
  constructor
  · intro hs
    obtain ⟨hsph, hsa⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd hn hφ hSm' π hLk w a hs
    refine ⟨ArtinGaloisProofs.StrongMultiplicityOneSatake₂.unr_of_iso hiso (R.1.2 hsph), fun Φ hΦ => ?_⟩
    rw [ArtinGaloisProofs.StrongMultiplicityOneSatake₂.charpoly_eq_of_iso₃ hiso, R.2 hsph Φ hΦ, hsa]
  · rintro ⟨hu, hr⟩
    have hsph := R.1.1 (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.unr_of_iso (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_symm hiso) hu)
    have e1 := R.2 hsph Φ0 hΦ0
    rw [← ArtinGaloisProofs.StrongMultiplicityOneSatake₂.charpoly_eq_of_iso₃ hiso, hr Φ0 hΦ0] at e1
    rw [e1]
    exact ArtinGaloisProofs.StrongMultiplicityOneSatake₂.satakeAt_of_spherical_component hn hφ π hLk w hsph

theorem ArtinGalois.Fam.strong_multiplicity_one_holds : ArtinGalois.Fam.StrongMultiplicityOneOfParameters := by
  intro hL hU hI hV K _ n φ hn hφ
  exact ⟨fun ar ε r hr w => ⟨(hL K n φ hn hφ ar ε r hr w).1, (hL K n φ hn hφ ar ε r hr w).2,
    fun V a hP => hU K n φ hn hφ ar ε r hr w V a hP⟩, hI K n φ hn hφ, hV K n φ hn hφ⟩
