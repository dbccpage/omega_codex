import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Value
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InducedDetHeckeCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam
open ArtinGalois.Fam.InducedDetHeckeCharacter (rd CompositumIsCM InducedDetContinuousUnramified PWt PTr RankOneUnramifiedCompatibility)

theorem join (hCM : CompositumIsCM) (hR : InducedDetContinuousUnramified) (hW : PWt) (hT : PTr) (hL : RankOneUnramifiedCompatibility) : ArtinGalois.Fam.DescentsExistUnique.N_det := by
  unfold ArtinGalois.Fam.DescentsExistUnique.N_det
  intro _ hIns hWt
  unfold ArtinGalois.Fam.DescentsExistUnique.InducedDeterminantIsHeckeCharacter
  intro B D A η hη K _ hK
  have : NumberField D.kF := numberField_kF D
  have : IsCMField D.kF := hCM B D
  obtain ⟨hrep, hunr⟩ := hR B D A η hη
  obtain ⟨k, hk1, hk2⟩ := hW hWt B D A η hη
  obtain ⟨χ0, h0, hbel, -⟩ := hIns.hecke.1 B D.kF (rd A η) k hrep hk1 hk2
  obtain ⟨χ, hχ, hwd⟩ := hT hIns B.p B.iC D.kF K hK (rd A η) χ0 h0 hbel
  have le := gal_anti' hK
  have hrepK : DworkFamily.St.IsRep K (rd A η) :=
    ⟨fun a ha b hb => hrep.1 a (le ha) b (le hb), hrep.2.mono fun g hg => le hg⟩
  have hunrK : ∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K, rd A η g = 1 :=
    fun P hP hp g hg => hunr P hP hp g ⟨hg.1, le hg.2⟩
  have hloc := hL hIns B.p B.iC K (rd A η) χ hχ hrepK hunrK hwd
  refine ⟨χ, hχ, fun w hw => ⟨(hloc w hw).1, fun P f a hP hf ha => ?_⟩⟩
  rw [(hloc w hw).2 P f a hP hf ha, rd_val_eq_det_indRep]

end ArtinGaloisProofs.InducedDetHeckeCharacter
