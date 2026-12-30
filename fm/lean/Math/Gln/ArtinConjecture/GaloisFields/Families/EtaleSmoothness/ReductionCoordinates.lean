import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.KillingVariables
set_option autoImplicit false
open IsLocalRing ArtinSoluble
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly

def coefficientResidueMap {B : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef B) (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) :
    c.O →+* ResidueField k.O :=
  (residue k.O).comp (RingEquiv.subringCongr hk.symm).toRingHom

theorem coefficientResidueMap_apply {B : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef B) (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep)
    (a : k.O) (a' : c.O) (h : a.1 = a'.1) : coefficientResidueMap c k hk a' = residue k.O a := by
  unfold coefficientResidueMap
  rw [RingHom.comp_apply]
  congr 1
  exact Subtype.ext h.symm

theorem star {B : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef B) (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep)
    {G : Type} [CommGroup G] [TopologicalSpace G] {n : ℕ} (β : PadicIntPower B.p n ≃ₜ* G)
    (E : WeightAlgebra k n ≃+* Iwasawa c.O G) (hE : IsCoord c k β E) (θ : PadicIntPower B.p n →* (WeightAlgebra k n)ˣ) (hθ : IsUniv θ)
    (s : WeightAlgebra k n) :
    Iwasawa.coords (ResidueField k.O) β.symm (Iwasawa.mapCoeff G (coefficientResidueMap c k hk) (E s)) =
      MvPowerSeries.map (residue k.O) s := by
  have hX : ∀ i, (Iwasawa.coords (ResidueField k.O) β.symm).toAlgHom.toRingHom.comp
      ((Iwasawa.mapCoeff G (coefficientResidueMap c k hk)).comp E.toRingHom) (MvPowerSeries.X i) = MvPowerSeries.X i := by
    intro i
    have h1 : (MvPowerSeries.X i : WeightAlgebra k n) = (θ (.ofAdd (Pi.single i 1)) : WeightAlgebra k n) - 1 := by
      rw [hθ.1 i]; ring
    have hb : Iwasawa.coords (ResidueField k.O) β.symm (Iwasawa.of (ResidueField k.O) (β (.ofAdd (Pi.single i 1)))) =
        1 + MvPowerSeries.X i := by
      simpa using Iwasawa.coords_of_basis (A := ResidueField k.O) β.symm i
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h1, map_sub, map_one,
      hE.2 θ hθ, Iwasawa.mapCoeff_of]
    erw [hb]
    ring
  have key := Iwasawa.Adic.series_ext
    ((⊥ : Ideal (ResidueField k.O)).comap (MvPowerSeries.constantCoeff (σ := Fin n)))
    (F := (Iwasawa.coords (ResidueField k.O) β.symm).toAlgHom.toRingHom.comp
      ((Iwasawa.mapCoeff G (coefficientResidueMap c k hk)).comp E.toRingHom))
    (F' := MvPowerSeries.map (residue k.O)) (fun i => by
      rw [hX i, Ideal.mem_comap, MvPowerSeries.constantCoeff_X]; exact Submodule.zero_mem _)
    (fun a => by
      have h2 := hE.1 a ⟨a.1, hk ▸ a.2⟩ rfl
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have hC : algebraMap k.O (MvPowerSeries (Fin n) k.O) a = MvPowerSeries.C a := rfl
      rw [hC, h2, Iwasawa.mapCoeff_algebraMap, coefficientResidueMap_apply c k hk a _ rfl, MvPowerSeries.map_C]
      erw [AlgEquiv.commutes]
      rfl)
    (fun i => by rw [hX i, MvPowerSeries.map_X])
  exact DFunLike.congr_fun key s

end ArtinGaloisProofs.rk_l2
