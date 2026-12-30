import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.LocalArtinMapComparison
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.IdelicHeckeCharacter
set_option autoImplicit false
open NumberField

theorem ArtinGalois.Fam.F8B_hk3.n_Bwd_holds : ArtinGalois.Fam.F8B_hk3.N_Bwd := by
  unfold ArtinGalois.Fam.F8B_hk3.N_Bwd ArtinGalois.Fam.F8B_hk3.ArtinReciprocityBackward
  intro hT hCP _hP1 _llc K _ _ χ hχ hS hP
  obtain ⟨c, hcs, η, hker, hm, hloc⟩ := ArtinGaloisProofs.ArtinMapComparison.glob hT hCP hχ hS hP
  refine ⟨η, hker, hm, ?_⟩
  intro a ε r hL v σ i hσ hi
  refine ⟨ArtinGaloisProofs.F8B_hk2.weilDeligne_rank_one_monodromy_eq_zero _, fun w g hg himg => ?_⟩
  obtain ⟨P, hP', ho, w', τ, hτ, hw', ha⟩ := ArtinGaloisProofs.ArtinMapComparison.localLanglands_artin_eq_reciprocity hL v i hi w g himg
  have hcc := (ArtinGaloisProofs.F8B_hk2.loc_cc hcs hσ).1
  have e1 : (r _ _ σ).ρ w 0 0 = ((ArtinGaloisProofs.F8B_hk2.om c v (a (LocalCorrespondence.lf v) w) : ℂˣ) : ℂ) :=
    (Matrix.det_fin_one _).symm.trans (hL.2.2.cc _ 1 σ _ hcc w)
  have hau : a (LocalCorrespondence.lf v) w = WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk K inferInstance v P hP' ho) w' := Units.ext ha
  have hmem : τ⁻¹ * g * τ ∈ DworkFamily.St.Gal K :=
    (DworkFamily.St.Gal K).mul_mem ((DworkFamily.St.Gal K).mul_mem ((DworkFamily.St.Gal K).inv_mem hτ) hg) hτ
  have e2 := hloc v P hP' ho w' ⟨τ⁻¹ * g * τ, hmem⟩ hw'.symm
  rw [e1, ArtinGaloisProofs.F8B_hk2.localCharacter_val₃, hau, ← e2]
  have e3 : (⟨τ⁻¹ * g * τ, hmem⟩ : DworkFamily.St.Gal K) = (⟨τ, hτ⟩ : DworkFamily.St.Gal K)⁻¹ * ⟨g, hg⟩ * ⟨τ, hτ⟩ := rfl
  rw [e3, map_mul, map_mul, map_inv, mul_comm ((η ⟨τ, hτ⟩)⁻¹), mul_assoc, inv_mul_cancel, mul_one]
