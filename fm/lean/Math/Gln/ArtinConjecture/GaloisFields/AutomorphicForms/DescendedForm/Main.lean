import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.UnramifiedSummands
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Neatness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.DescentsToralLevelZero
open ArtinGalois.Fam ArtinGaloisProofs.DescentsToralLevelZero
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem n_join_holds : N_join := by
  intro hN hL hW hI
  unfold FamilyFormImplication DescentsToralLevelZero
  intro _ hIns hTow h100 hdesc B D A η hη hOK hS0 K1 _ h φ1 hφ
  obtain ⟨hT, hU, hU1, hO⟩ := hL hIns hTow h100 hdesc B D A η hη hOK hS0 K1 h φ1 hφ
  refine ⟨⟨hOK.1, hN B D A hOK hS0 K1 h⟩, hT, hU, hU1, hI hIns hTow h100 hdesc B D A η hη hOK hS0 K1 h φ1 hφ, ?_⟩
  intro j χ hj hχ
  have hCu : IsAlmostSphericalCuspForm φ1 := by
    obtain ⟨w0, hw0⟩ := exists_place_notMem_of_odd K1 B.p B.b B.hp
    exact ⟨hφ.1, (hφ.2.1 w0 hw0).1⟩
  refine ⟨hφ.1, ?_, hW hIns hTow h100 hdesc B D A η hη hOK hS0 K1 h φ1 hφ j χ hj hχ, ?_, ?_,
    hO j χ hj hχ, fun i => i.elim0⟩
  · intro x
    have : (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ 0 • x) : Dg (D.noR K1 h.1.1)) = 1 :=
      Subsingleton.elim _ _
    rw [this, map_one]
  · intro w hw
    apply hφ.2.1 w
    intro hp
    obtain ⟨v, hv, hov⟩ := in_S0 (D := D.noR K1 h.1.1) hS0 w hp
    exact hw ⟨v, Or.inl hv, hov⟩
  · refine (hIns.lev B (D.noR K1 h.1.1) φ1 hCu hOK.1 hT).2 ?_
    intro ar ε r hL w hw V U hV hUs u k _ hu
    obtain ⟨a, ha⟩ := hU w (not_in hw)
    have hVu := ((((hIns.smo K1 D.N φ1 B.fp.out.pos hCu).1 ar ε r hL w).2.2 V a hV).1 ha).1
    exact sum_one_of_unr hUs hVu u hu k

theorem datumHasNeatLevel_holds : DatumHasNeatLevel := fun B D A hOK hS0 K1 _ h => ArtinGaloisProofs.DescentsToralLevelZero.neat_datum_of_intermediate_field B D A hOK hS0 K1 h

end ArtinGalois.Fam.DescentsToralLevelZero
