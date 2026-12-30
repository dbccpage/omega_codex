import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.LimitMap
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.IwasawaMapLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightGaloisAction
open ArtinGalois.Fam

theorem pComplete_coefficientRing {B : Base} (c : Coef B) : ArtinSoluble.PComplete B.p c.O := (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties ArtinGalois.Fam.coefficientRingProperties_holds c).fin.1

theorem X_mem {ι : Type} {O : Type} [CommRing O] (i : ι) :
    (1 + MvPowerSeries.X i : MvPowerSeries ι O) - 1 ∈ (⊥ : Ideal O).comap (MvPowerSeries.constantCoeff (σ := ι)) := by
  simp

theorem coords_join {B : Base} {D D' : Datum B} (c : Coef B) (m f : ℕ) [NeZero f]
    (σ : WeightGroup D' × Dg D' →* WeightGroup D' × Dg D') (hσ : Continuous σ) (ν : WeightGroup D' × Dg D' →* WeightGroup D × Dg D) (hν : Continuous ν)
    (Φ : WeightGroup D × Dg D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))
    (Φ' : WeightGroup D' × Dg D' ≃ₜ* Multiplicative (Fin m × ZMod f → ℤ_[B.p]))
    (ha : ∀ i g, σ (Φ'.symm (.ofAdd (Pi.single (i, g) 1))) = Φ'.symm (.ofAdd (Pi.single (i, g + 1) 1)))
    (hb : ∀ i g, ν (Φ'.symm (.ofAdd (Pi.single (i, g) 1))) = Φ.symm (.ofAdd (Pi.single i 1))) :
    ∃ (e' : WeightDiamondIwasawaAlgebra D' c ≃ₐ[c.O] ArtinGalois.FA.B0 c.O m f) (e : WeightDiamondIwasawaAlgebra D c ≃ₐ[c.O] MvPowerSeries (Fin m) c.O),
      (∀ s, e' (iwasawaAlgebraMap (RingHom.id _) σ hσ s) = ArtinGalois.FA.cyclicVariableShift c.O m f (e' s)) ∧
      ∀ s, e (iwasawaAlgebraMap (RingHom.id _) ν hν s) = ArtinGalois.FA.diag c.O m f (e' s) := by
  have := pComplete_coefficientRing c
  let e' := ArtinSoluble.Iwasawa.coords (p := B.p) c.O Φ'
  let e := ArtinSoluble.Iwasawa.coords (p := B.p) c.O Φ
  have descentField2 : ∀ i g, ArtinGalois.FA.cyclicVariableShift c.O m f (MvPowerSeries.X (i, g)) = MvPowerSeries.X (i, g + 1) := by
    intro i g
    simp [ArtinGalois.FA.cyclicVariableShift]
  have hdiag : ∀ i g, ArtinGalois.FA.diag c.O m f (MvPowerSeries.X (i, g)) = MvPowerSeries.X i := by
    intro i g
    simp [ArtinGalois.FA.diag]
  have v1 : ∀ i g, e' (iwasawaAlgebraMap (RingHom.id _) σ hσ (ArtinSoluble.Iwasawa.of c.O (Φ'.symm (.ofAdd (Pi.single (i, g) 1))))) =
      1 + MvPowerSeries.X (i, g + 1) := by
    intro i g
    rw [ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_of₄, ha]
    exact ArtinSoluble.Iwasawa.coords_of_basis Φ' (i, g + 1)
  have v2 : ∀ i g, ArtinGalois.FA.cyclicVariableShift c.O m f (e' (ArtinSoluble.Iwasawa.of c.O (Φ'.symm (.ofAdd (Pi.single (i, g) 1))))) =
      1 + MvPowerSeries.X (i, g + 1) := by
    intro i g
    rw [show e' (ArtinSoluble.Iwasawa.of c.O (Φ'.symm (.ofAdd (Pi.single (i, g) 1)))) = 1 + MvPowerSeries.X (i, g) from
      ArtinSoluble.Iwasawa.coords_of_basis Φ' (i, g), map_add, map_one, descentField2]
  have v3 : ∀ i g, e (iwasawaAlgebraMap (RingHom.id _) ν hν (ArtinSoluble.Iwasawa.of c.O (Φ'.symm (.ofAdd (Pi.single (i, g) 1))))) =
      1 + MvPowerSeries.X i := by
    intro i g
    rw [ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_of₄, hb]
    exact ArtinSoluble.Iwasawa.coords_of_basis Φ i
  have v4 : ∀ i g, ArtinGalois.FA.diag c.O m f (e' (ArtinSoluble.Iwasawa.of c.O (Φ'.symm (.ofAdd (Pi.single (i, g) 1))))) =
      1 + MvPowerSeries.X i := by
    intro i g
    rw [show e' (ArtinSoluble.Iwasawa.of c.O (Φ'.symm (.ofAdd (Pi.single (i, g) 1)))) = 1 + MvPowerSeries.X (i, g) from
      ArtinSoluble.Iwasawa.coords_of_basis Φ' (i, g), map_add, map_one, hdiag]
  refine ⟨e', e, fun s => ?_, fun s => ?_⟩
  · have := ArtinSoluble.Iwasawa.ringHom_ext_basis (p := B.p) Φ' ((⊥ : Ideal c.O).comap (MvPowerSeries.constantCoeff (σ := Fin m × ZMod f)))
      (F := e'.toAlgHom.toRingHom.comp (iwasawaAlgebraMap (RingHom.id _) σ hσ))
      (F' := (ArtinGalois.FA.cyclicVariableShift c.O m f).toAlgHom.toRingHom.comp e'.toAlgHom.toRingHom)
      (fun ⟨i, g⟩ => by
        have := v1 i g
        simp only [RingHom.comp_apply] at this ⊢
        erw [this]
        exact X_mem _)
      (fun a => by simp [ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_alg])
      (fun ⟨i, g⟩ => by
        have h1 := v1 i g
        have h2 := v2 i g
        simp only [RingHom.comp_apply] at h1 h2 ⊢
        erw [h1, h2])
    exact DFunLike.congr_fun this s
  · have := ArtinSoluble.Iwasawa.ringHom_ext_basis (p := B.p) Φ' ((⊥ : Ideal c.O).comap (MvPowerSeries.constantCoeff (σ := Fin m)))
      (F := e.toAlgHom.toRingHom.comp (iwasawaAlgebraMap (RingHom.id _) ν hν))
      (F' := (ArtinGalois.FA.diag c.O m f).toRingHom.comp e'.toAlgHom.toRingHom)
      (fun ⟨i, g⟩ => by
        have := v3 i g
        simp only [RingHom.comp_apply] at this ⊢
        erw [this]
        exact X_mem _)
      (fun a => by simp [ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_alg])
      (fun ⟨i, g⟩ => by
        have h1 := v3 i g
        have h2 := v4 i g
        simp only [RingHom.comp_apply] at h1 h2 ⊢
        erw [h1, h2])
    exact DFunLike.congr_fun this s
end ArtinGaloisProofs.WeightGaloisAction
