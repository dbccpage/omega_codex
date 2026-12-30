import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalParameters
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def ent (g : AbsGaloisRat) : Ql B.p := (A.psiEta η g).val 0 0

theorem ent_eq (g : AbsGaloisRat) : ent A η g = (A.ψ g).val 0 0 * (η (A.xi g) : Ql B.p) := by
  simp [ent, F0.psiEta, Matrix.mul_apply, Matrix.scalar_apply]

theorem ent_mul {x y : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) :
    ent A η (x * y) = ent A η x * ent A η y := by
  rw [ent_eq, ent_eq, ent_eq, A.rep.1 x hx y hy, ArtinGaloisProofs.DescentMatchAlmostAll.xi_mul A hx hy, map_mul]
  simp [Matrix.mul_apply]; ring

theorem ent_one : ent A η 1 = 1 := by
  have h := A.rep.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  have h1 : A.ψ 1 = 1 := mul_left_cancel (h.symm.trans (mul_one (A.ψ 1)).symm)
  rw [ent_eq, h1, ArtinGaloisProofs.DescentMatchAlmostAll.xi_one, map_one]; simp

def mat (g : AbsGaloisRat) : Matrix (Fin B.p) (Fin B.p) (Ql B.p) := fun a b =>
  if (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) then ent A η ((A.t a)⁻¹ * g * A.t b) else 0

theorem mat_mul (g : AbsGaloisRat) {h : AbsGaloisRat} (hh : h ∈ Gal D.K) : mat A η (g * h) = mat A η g * mat A η h := by
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.DescentMatchAlmostAll.cos' A
  ext a d
  obtain ⟨b, hb⟩ := h3 (h * A.t d) (mul_mem hh (h1 d))
  have hb' : (A.t b)⁻¹ * h * A.t d ∈ Gal (D.kF ⊔ A.M) := by rwa [mul_assoc]
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · have e : (A.t a)⁻¹ * (g * h) * A.t d = ((A.t a)⁻¹ * g * A.t b) * ((A.t b)⁻¹ * h * A.t d) := by group
    simp only [mat]
    rw [e, Subgroup.mul_mem_cancel_right _ hb', if_pos hb']
    split
    · exact ent_mul A η ‹_› hb'
    · rw [zero_mul]
  · intro b' _ ne
    simp only [mat]
    rw [if_neg (fun hc : (A.t b')⁻¹ * h * A.t d ∈ Gal (D.kF ⊔ A.M) => ne (h2 b' b ?_)), mul_zero]
    have e : (A.t b')⁻¹ * A.t b = ((A.t b')⁻¹ * h * A.t d) * ((A.t b)⁻¹ * h * A.t d)⁻¹ := by group
    rw [e]; exact mul_mem hc (inv_mem hb')
  · simp

theorem mat_one : mat A η 1 = 1 := by
  ext a b
  rcases eq_or_ne a b with rfl | ne
  · have h : (A.t a)⁻¹ * 1 * A.t a = 1 := by group
    simp only [mat, h, one_mem, if_true, Matrix.one_apply_eq]
    exact ent_one A η
  · simp only [mat, mul_one, Matrix.one_apply_ne ne]
    exact if_neg fun h => ne ((ArtinGaloisProofs.DescentMatchAlmostAll.cos' A).2.1 a b h)

theorem mat_unit {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : IsUnit (mat A η g) := by
  refine IsUnit.of_mul_eq_one (mat A η g⁻¹) ?_
  rw [← mat_mul A η g (inv_mem hg), mul_inv_cancel, mat_one]

theorem rho_val {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : (inducedCharacterRep A η g).val = mat A η g := by
  have u := mat_unit A η hg
  unfold inducedCharacterRep ArtinGalois.Data.IndRep
  dsimp only
  rw [dif_pos (by exact u)]
  rfl

theorem rho_mul {x y : AbsGaloisRat} (hx : x ∈ Gal D.K) (hy : y ∈ Gal D.K) : inducedCharacterRep A η (x * y) = inducedCharacterRep A η x * inducedCharacterRep A η y := by
  ext1
  rw [Units.val_mul, rho_val A η (mul_mem hx hy), rho_val A η hx, rho_val A η hy, mat_mul A η x hy]

end ArtinGaloisProofs.DescentLocalParameters

namespace ArtinGaloisProofs.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalParameters
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem open_H : IsOpen (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) := by
  have := A.finiteDimensional_Mt
  have ho : IsOpen (Gal (D.K ⊔ A.Mt) : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen (D.K ⊔ A.Mt)
  refine Subgroup.isOpen_mono (fun g hg => ?_) ho
  rw [ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup] at hg ⊢
  obtain ⟨hk, ht⟩ := hg
  obtain ⟨hF, hc, -⟩ := (A.hMt g).1 ht
  exact ⟨ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hk, (A.hM g).2 ⟨hF, hc⟩⟩

theorem ent_cont (hc : Continuous fun w => (η w : Ql B.p)) : ContinuousOn (ent A η) (Gal (D.kF ⊔ A.M)) := by
  have hm : Continuous fun X : Matrix (Fin 1) (Fin 1) (Ql B.p) => X 0 0 :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  have h1 : ContinuousOn (fun g => (A.ψ g).val 0 0) (Gal (D.kF ⊔ A.M)) := hm.comp_continuousOn A.rep.2
  have h2 : ContinuousOn (fun g => (η (A.xi g) : Ql B.p)) (Gal (D.kF ⊔ A.M)) :=
    (hc.comp continuous_ofAdd).comp_continuousOn A.isW.cont
  exact (h1.mul h2).congr fun g _ => ent_eq A η g

theorem mat_cont (hc : Continuous fun w => (η w : Ql B.p)) : Continuous (mat A η) := by
  have hH := open_H A
  have hHc : IsClosed (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ hH
  refine continuous_pi fun a => continuous_pi fun b => ?_
  let f : AbsGaloisRat → AbsGaloisRat := fun g => (A.t a)⁻¹ * g * A.t b
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  refine continuous_iff_continuousAt.mpr fun g => ?_
  by_cases hg : f g ∈ Gal (D.kF ⊔ A.M)
  · have hev : ∀ᶠ x in 𝓝 g, f x ∈ Gal (D.kF ⊔ A.M) := hf.continuousAt.preimage_mem_nhds (hH.mem_nhds hg)
    have hca : ContinuousAt (fun x => ent A η (f x)) g :=
      ((ent_cont A η hc).continuousAt (hH.mem_nhds hg)).comp hf.continuousAt
    refine hca.congr (hev.mono fun x hx => ?_)
    simp only [mat, f] at hx ⊢
    rw [if_pos hx]
  · have hev : ∀ᶠ x in 𝓝 g, f x ∉ Gal (D.kF ⊔ A.M) :=
      hf.continuousAt.preimage_mem_nhds (hHc.isOpen_compl.mem_nhds hg)
    refine (continuousAt_const (y := (0 : Ql B.p))).congr (hev.mono fun x hx => ?_)
    simp only [mat, f] at hx ⊢
    rw [if_neg hx]

theorem rho_isRep (hc : Continuous fun w => (η w : Ql B.p)) : DworkFamily.St.IsRep D.K (inducedCharacterRep A η) :=
  ⟨fun x hx y hy => rho_mul A η hx hy,
   (mat_cont A η hc).continuousOn.congr fun g hg => rho_val A η hg⟩

end ArtinGaloisProofs.DescentLocalParameters
