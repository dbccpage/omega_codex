import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.CharacterSumTransport
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingCountStatement
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.ToralComponents
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PlacesBelow
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8f_ord
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.F13_zero (cval)

theorem localNorm_comp {x y z : LocalCorrespondence.LF} (e1 : LocalCorrespondence.Ext x y) (e2 : LocalCorrespondence.Ext y z) (c : z.K) :
    e1.nm (e2.nm c) = (letI := (e2.f.comp e1.f).toAlgebra; Algebra.norm x.K c) := by
  letI : Algebra x.K y.K := e1.f.toAlgebra
  letI : Algebra y.K z.K := e2.f.toAlgebra
  letI : Algebra x.K z.K := (e2.f.comp e1.f).toAlgebra
  haveI : IsScalarTower x.K y.K z.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  show Algebra.norm x.K (Algebra.norm y.K c) = Algebra.norm x.K c
  exact Algebra.norm_norm

theorem localNorm_natCast {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (m : ℕ) : e.nm (m : y.K) = (m : x.K) ^ e.deg := by
  letI : Algebra x.K y.K := e.f.toAlgebra
  show Algebra.norm x.K (m : y.K) = (m : x.K) ^ Module.finrank x.K y.K
  rw [← map_natCast (algebraMap x.K y.K) m, Algebra.norm_algebraMap]

theorem cval_eq_of_artin_eq {x : LocalCorrespondence.LF} (a : LocalCorrespondence.ArtinMapFamily) {U : WD x 1} (h : ∀ g, a x g = 1 → cval U g = 1) {g1 g2 : x.W}
    (he : a x g1 = a x g2) : cval U g1 = cval U g2 := by
  have h1 : a x (g1 * g2⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
  calc cval U g1 = cval U (g1 * g2⁻¹ * g2) := by rw [inv_mul_cancel_right]
    _ = cval U g2 := by rw [map_mul, h _ h1, one_mul]

theorem hom_ext_dense {A : Type} [Field A] [NumberField A] (v : RamanujanSelberg.Pl A) {R : Type} [Ring R] [TopologicalSpace R]
    [T2Space R] (f g : (lf v).K →+* R) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : A, f (algebraMap A _ a) = g (algebraMap A _ a)) : f = g :=
  RingHom.ext fun t => congrFun ((ArtinGaloisProofs.DegreeOneInductionRestriction.coe_dense v).equalizer hf hg (funext h)) t

theorem exists_unit_eq_norm_unit {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] {v : RamanujanSelberg.Pl F} {v' : RamanujanSelberg.Pl F'}
    (e : LocalCorrespondence.Ext (lf v) (lf v')) (u : (v'.adicCompletionIntegers F')ˣ) :
    ∃ x : (v.adicCompletionIntegers F)ˣ, ((x : v.adicCompletionIntegers F) : v.adicCompletion F) =
      e.nm ((u : v'.adicCompletionIntegers F') : v'.adicCompletion F') := by
  have hu : Valued.v ((u : v'.adicCompletionIntegers F') : v'.adicCompletion F') = 1 := by
    refine le_antisymm u.val.2 ?_
    have h3 : Valued.v ((u : v'.adicCompletionIntegers F') : v'.adicCompletion F') *
        Valued.v (((u⁻¹ : (v'.adicCompletionIntegers F')ˣ) : v'.adicCompletionIntegers F') : v'.adicCompletion F') = 1 := by
      rw [← map_mul, ← Submonoid.coe_mul, Units.mul_inv, Submonoid.coe_one, map_one]
    calc 1 = _ := h3.symm
      _ ≤ _ * 1 := mul_le_mul' le_rfl (u⁻¹).val.2
      _ = _ := mul_one _
  have hn : Valued.v (e.nm ((u : v'.adicCompletionIntegers F') : v'.adicCompletion F')) = 1 :=
    (ArtinGaloisProofs.F8R_T.norm_iff v _).1 (ArtinGaloisProofs.DegreeOneTowerBaseChange.norm_extension_norm_eq_one e ((ArtinGaloisProofs.F8R_T.norm_iff v' _).2 hu))
  have hne : e.nm ((u : v'.adicCompletionIntegers F') : v'.adicCompletion F') ≠ 0 := fun h => by
    rw [h, map_zero] at hn; exact zero_ne_one hn
  refine ⟨⟨⟨_, hn.le⟩, ⟨(e.nm ((u : v'.adicCompletionIntegers F') : v'.adicCompletion F'))⁻¹,
    show Valued.v ((e.nm ((u : v'.adicCompletionIntegers F') : v'.adicCompletion F'))⁻¹ : v.adicCompletion F) ≤ 1 by
      rw [map_inv₀, hn, inv_one]⟩,
    Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩

section places
variable {E K K' : Fld} [NumberField E] [NumberField K] [NumberField K']

theorem und_trans₂ (hE : E ≤ K) (hK : K ≤ K') (w' : RamanujanSelberg.Pl K') :
    AutomorphicTensorProduct.und (hE.trans hK) w' = AutomorphicTensorProduct.und hE (AutomorphicTensorProduct.und hK w') := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_form.ex_lies w'
  have h1 := AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := hE.trans hK) hP.2
  have h2 := AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := hE) (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := hK) hP.2)
  exact HeightOneSpectrum.ext (h1.symm.trans h2)

theorem ov_iff_eq_und (h : K ≤ K') (w : RamanujanSelberg.Pl K') (v : RamanujanSelberg.Pl K) : PlaceLiesAbove w v ↔ v = AutomorphicTensorProduct.und h w :=
  ⟨ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver h, fun e => e ▸ ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow h w⟩

theorem liesOver_under_of_liesOver {F F' : Fld} [NumberField F] [NumberField F'] (hF : F ≤ F') (hF'K' : F' ≤ K')
    (hK : K ≤ K') {w' : RamanujanSelberg.Pl K'} {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F} (h1 : PlaceLiesAbove w' v') (h2 : PlaceLiesAbove v' v) :
    PlaceLiesAbove (AutomorphicTensorProduct.und hK w') v := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_form.ex_lies w'
  have e1 : P.under (𝓞 F') = v'.asIdeal := by
    rw [ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver hF'K' h1]; exact AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2
  have e2 : P.under (𝓞 F) = v.asIdeal := by
    rw [ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver hF h2]; exact AutomorphicTensorProduct.under_eq_placeUnder_of_under e1
  exact ⟨P, hP.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2, e2⟩
end places

end ArtinGaloisProofs.F8f_ord
