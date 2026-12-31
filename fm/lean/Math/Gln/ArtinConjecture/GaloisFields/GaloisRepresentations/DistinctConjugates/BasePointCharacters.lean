import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.WeightRelation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Preliminaries.InvariantHomomorphism

set_option autoImplicit false
noncomputable section
open scoped Classical
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
namespace ArtinGaloisProofs.HodgeTateWeightRelation
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem step (d9 : I9 d8) {tt : Fin p → AbsGaloisRat} (cos : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) {g : AbsGaloisRat}
    (hg : g ∈ Gal (d2.k ⊔ d9.F)) (x : Fin p) :
    ∃ z, ∀ h ∈ Gal (d9.K ⊔ d6.Mt), v d8 (tt x) (g * h * g⁻¹) = v d8 (tt z) h := by
  obtain ⟨z, hz⟩ := cos.2.2 (g⁻¹ * tt x) (mul_mem (inv_mem hg) (cos.1 x))
  refine ⟨z, fun h hh => v_conj d9 ?_ (cos.1 z) hh⟩
  rw [mul_assoc]
  exact gal_anti (compositum_le_base_sup_auxiliaryField_sup d9) hz

theorem step_eq (d9 : I9 d8) {tt : Fin p → AbsGaloisRat} (cos : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) (y m : Fin p) :
    ∀ h ∈ Gal (d9.K ⊔ d6.Mt), v d8 (tt y) ((tt y * (tt m)⁻¹) * h * (tt y * (tt m)⁻¹)⁻¹) = v d8 (tt m) h := by
  intro h hh
  refine v_conj d9 ?_ (cos.1 m) hh
  rw [show (tt m)⁻¹ * (tt y * (tt m)⁻¹)⁻¹ * tt y = 1 by group]
  exact one_mem _

theorem not_inv (d9 : I9 d8) {tt : Fin p → AbsGaloisRat} (cos : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) {a b : Fin p}
    (hab : a ≠ b) :
    ¬ ArtinGalois.Data.IsConjugationInvariant d9.F (d9.K ⊔ d6.Mt) (fun h => ArtinSoluble.P.padicLogarithm (v d8 (tt a) h) - ArtinSoluble.P.padicLogarithm (v d8 (tt b) h)) := by
  intro hI
  obtain ⟨m0, -, hm0⟩ := Finset.exists_max_image Finset.univ (fun x => d8.w (d3.j.comp (tt x : Qb →+* Qb)))
    ⟨a, Finset.mem_univ _⟩
  have gF : ∀ y, tt y * (tt m0)⁻¹ ∈ Gal (d2.k ⊔ d9.F) := fun y => mul_mem (cos.1 y) (inv_mem (cos.1 m0))
  obtain ⟨z1, hz1⟩ := step d9 cos (gF b) a
  have r1 := wt_rel (d3 := d3) d9 (cos.1 z1) (cos.1 b) (cos.1 a) (cos.1 m0) fun h hh => by
    have e := hI _ (gal_anti le_sup_right (gF b)) h hh
    simp only at e
    rw [hz1 h hh, step_eq d9 cos b m0 h hh] at e
    linear_combination e
  obtain ⟨z2, hz2⟩ := step d9 cos (gF a) b
  have r2 := wt_rel (d3 := d3) d9 (cos.1 m0) (cos.1 b) (cos.1 a) (cos.1 z2) fun h hh => by
    have e := hI _ (gal_anti le_sup_right (gF a)) h hh
    simp only at e
    rw [hz2 h hh, step_eq d9 cos a m0 h hh] at e
    linear_combination e
  have b1 := hm0 z1 (Finset.mem_univ _)
  have b2 := hm0 z2 (Finset.mem_univ _)
  exact hab (wt_inj d9 cos (by omega))

theorem main (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {tt : Fin p → AbsGaloisRat}
    (cos : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) {a b : Fin p} (hab : a ≠ b) (F' : Fld)
    (fF : FiniteDimensional ℚ F') :
    ∃ h ∈ Gal F' ⊓ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), d8.ψ ((tt a)⁻¹ * h * tt a) ≠ d8.ψ ((tt b)⁻¹ * h * tt b) := by
  have hB : ArtinGalois.Data.LemmaB2_3' (p := p) d9.F (d9.K ⊔ d6.Mt) d10.Ω :=
    ArtinGalois.BNodes2.globalDataAuxiliaryProperty_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  obtain ⟨h, hh, hne⟩ := (hB _ (continuousHom_padicLog_sub d9 (cos.1 a) (cos.1 b))).1 (not_inv (d3 := d3) d9 cos hab) (Gal F')
    (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_open fF)
  refine ⟨h, hh, fun e => hne ?_⟩
  show ArtinSoluble.P.padicLogarithm (v d8 (tt a) h) - ArtinSoluble.P.padicLogarithm (v d8 (tt b) h) = 0
  unfold v
  rw [e, sub_self]

end ArtinGaloisProofs.HodgeTateWeightRelation

theorem ArtinGalois.BNodes18.conjDistinctR0_holds : ArtinGalois.BNodes18.ConjDistinctR0 := by
  unfold ArtinGalois.BNodes18.ConjDistinctR0
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 tt cos a b hab F' fF
  exact ArtinGaloisProofs.HodgeTateWeightRelation.main d9 d10 cos hab F' fF
