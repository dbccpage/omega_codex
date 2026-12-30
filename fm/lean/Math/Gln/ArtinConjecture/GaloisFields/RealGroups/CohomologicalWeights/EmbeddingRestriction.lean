import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisStability
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical
namespace ArtinGaloisProofs.CMTypeRestriction
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison

theorem two {α : Type} [Fintype α] (h : Fintype.card α = 2) {a b c : α} (hab : a ≠ b) (hcb : c ≠ b) :
    c = a := by
  by_contra hca
  have h3 : ({a, b, c} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hca]),
    Finset.card_pair (Ne.symm hcb), h] at h3
  omega

variable {B : Base} (D : Datum B)

def resE (ι : D.K →+* ℂ) : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom

theorem phi_iff (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) :
    Phi D j ι ↔ resE D ι = j.comp (algebraMap B.E DworkFamily.St.Qb) := by
  constructor
  · intro h
    exact RingHom.ext fun x => h (IntermediateField.inclusion D.hEK x) x.2
  · intro h x hx
    exact RingHom.congr_fun h ⟨(x : DworkFamily.St.Qb), hx⟩

theorem res_comp_eq (ι : D.K →+* ℂ) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K)
    (hg : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) :
    resE D (ι.comp gK) = resE D ι ↔ g ∈ DworkFamily.St.Gal B.E := by
  constructor
  · intro h
    refine (IntermediateField.mem_fixingSubgroup_iff B.E g).2 fun x hx => ?_
    have h1 : gK (IntermediateField.inclusion D.hEK ⟨x, hx⟩) = IntermediateField.inclusion D.hEK ⟨x, hx⟩ :=
      ι.injective (RingHom.congr_fun h ⟨x, hx⟩)
    have h2 := hg (IntermediateField.inclusion D.hEK ⟨x, hx⟩)
    rw [h1] at h2
    exact h2.symm
  · intro h
    refine RingHom.ext fun x => ?_
    have h1 : gK (IntermediateField.inclusion D.hEK x) = IntermediateField.inclusion D.hEK x := by
      apply Subtype.ext
      rw [hg]
      exact (IntermediateField.mem_fixingSubgroup_iff B.E g).1 h _ x.2
    exact congrArg ι h1

end ArtinGaloisProofs.CMTypeRestriction

open ArtinGaloisProofs.CMTypeRestriction in
theorem ArtinGalois.HarmonicFormComparison.phiGam_holds : ArtinGalois.HarmonicFormComparison.PhiGam := by
  unfold ArtinGalois.HarmonicFormComparison.PhiGam
  intro B D j g gK _ hg ι
  rw [phi_iff, phi_iff]
  by_cases hm : g ∈ DworkFamily.St.Gal B.E
  · rw [(res_comp_eq D ι g gK hg).2 hm]
    exact ⟨fun h => ⟨fun _ => hm, fun _ => h⟩, fun h => h.2 hm⟩
  · have hne : resE D (ι.comp gK) ≠ resE D ι := fun h => hm ((res_comp_eq D ι g gK hg).1 h)
    refine ⟨fun h => ⟨fun h' => absurd (h.trans h'.symm) hne, fun h' => absurd h' hm⟩, fun h => ?_⟩
    have hcard : Fintype.card (B.E →+* ℂ) = 2 := (NumberField.Embeddings.card B.E ℂ).trans B.dE
    exact two hcard (fun e => hm (h.1 e.symm)) hne
