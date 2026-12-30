import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.UniversalCharacterCoordinates
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.CoordinateCoefficientChange
open ArtinGalois.Fam

variable {B : Base}

theorem symm_eq (c : Coef B) (hi : ArtinGalois.ReciprocityTheoremAssembly.IsO B.p (Oof B c.Ep)) {G : Type} [CommGroup G] [TopologicalSpace G] {m : ℕ}
    (b : ArtinGalois.ReciprocityTheoremAssembly.PadicIntPower B.p m ≃ₜ* G) [ArtinSoluble.PComplete B.p (Oof B c.Ep)]
    (e : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra (@ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂.mk B.p _ (Oof B c.Ep) hi) m ≃+* ArtinSoluble.Iwasawa c.O G)
    (he : ArtinGalois.ReciprocityTheoremAssembly.IsCoord c (@ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂.mk B.p _ (Oof B c.Ep) hi) b e) :
    ∀ x, e (ArtinSoluble.Iwasawa.coords (Oof B c.Ep) b.symm x) = x := by
  classical
  obtain ⟨hC, hθ⟩ := he
  obtain ⟨θ, hu, -, -⟩ := ArtinGaloisProofs.rk_coord.coord_univ (O := Oof B c.Ep) (ArtinGaloisProofs.PadicCharacterResidue.p_nonunit B.p _) G b
  have key : ((ArtinSoluble.Iwasawa.coords (Oof B c.Ep) b.symm).toAlgHom.toRingHom : ArtinSoluble.Iwasawa c.O G →+* _) =
      e.symm.toRingHom := by
    refine ArtinSoluble.Iwasawa.ringHom_ext_basis b.symm
      ((⊥ : Ideal (Oof B c.Ep)).comap (MvPowerSeries.constantCoeff (σ := Fin m))) (fun i => ?_) (fun a => ?_) (fun i => ?_)
    · simp [ArtinSoluble.Iwasawa.constantCoeff_coords]
    · refine ((ArtinSoluble.Iwasawa.coords (Oof B c.Ep) b.symm).commutes a).trans ?_
      exact e.eq_symm_apply.2 (hC a a rfl)
    · refine (ArtinSoluble.Iwasawa.coords_of_basis b.symm i).trans (e.eq_symm_apply.2 ?_)
      rw [← hu.1 i]
      exact hθ θ hu _
  intro x
  have := DFunLike.congr_fun key x
  exact (congrArg e this).trans (e.apply_symm_apply x)

theorem coord (c c' : Coef B) (k k' : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ B.p) (hc : c.Ep ≤ c'.Ep) (h : k.O ≤ k'.O)
    (G : Type) [CommGroup G] [TopologicalSpace G] (m : ℕ) (b : ArtinGalois.ReciprocityTheoremAssembly.PadicIntPower B.p m ≃ₜ* G)
    (e : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m ≃+* ArtinSoluble.Iwasawa c.O G) (e' : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k' m ≃+* ArtinSoluble.Iwasawa c'.O G)
    (hk : k.O = Oof B c.Ep) (hk' : k'.O = Oof B c'.Ep) (he : ArtinGalois.ReciprocityTheoremAssembly.IsCoord c k b e) (he' : ArtinGalois.ReciprocityTheoremAssembly.IsCoord c' k' b e') :
    ∀ s, e' (MvPowerSeries.map (Subring.inclusion h) s) = ArtinSoluble.Iwasawa.mapCoeff G (Coef.inc hc) (e s) := by
  classical
  revert hk hk'
  obtain ⟨O, hi⟩ := k
  obtain ⟨O', hi'⟩ := k'
  intro hk hk'
  obtain rfl : O = Oof B c.Ep := hk
  obtain rfl : O' = Oof B c'.Ep := hk'
  have hpc : ArtinSoluble.PComplete B.p (Oof B c.Ep) := ArtinGaloisProofs.f6_64.CoefficientRing_pComplete c
  have hpc' : ArtinSoluble.PComplete B.p (Oof B c'.Ep) := ArtinGaloisProofs.f6_64.CoefficientRing_pComplete c'
  intro s
  obtain ⟨x, rfl⟩ := (ArtinSoluble.Iwasawa.coords (Oof B c.Ep) b.symm).surjective s
  rw [symm_eq c _ b e he x]
  have hm := ArtinSoluble.Iwasawa.coords_mapCoeff (A := Oof B c.Ep) (B := Oof B c'.Ep) b.symm (Subring.inclusion h) x
  exact (congrArg e' hm.symm).trans (symm_eq c' _ b e' he' _)

end ArtinGaloisProofs.CoordinateCoefficientChange
