import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Uniqueness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.CoordinateImage

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.DescentDualInvariance
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep IsRep)
open ArtinGalois.Fam
open ArtinGalois.Data (IndRep Cosets)

variable {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ}

abbrev J (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) : GL (Fin B.p) (Ql B.p) := IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g

theorem cc_mul_self {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨e, he⟩ := hc
  refine AlgEquiv.ext fun z => e.injective ?_
  show e (c (c z)) = e z
  rw [he, he, star_star]

theorem c0_inv : A.c0⁻¹ = A.c0 := inv_eq_of_mul_eq_one_right (cc_mul_self A.hc0)

theorem c0_props : A.c0 ∈ Gal D.F ∧ A.cc A.c0 = 0 ∧ A.ω A.c0 = 1 :=
  (A.hMt A.c0).1 ((IntermediateField.mem_fixingSubgroup_iff _ _).2 (A.real A.c0 A.hc0))

theorem c0_conj_mem_gal_E {g : AbsGaloisRat} (hg : g ∈ Gal B.E) : A.c0 * g * A.c0 ∈ Gal B.E := by
  rcases ArtinGaloisProofs.F10_two.E_two A.hc0 (g * A.c0) with h | h
  · exact absurd (by simpa using mul_mem (inv_mem hg) h) (ArtinGaloisProofs.F10_two.complexConj_notMem_gal (B := B) A.hc0)
  · rwa [c0_inv, ← mul_assoc] at h

theorem mem_gal_kF_iff {g : AbsGaloisRat} : g ∈ Gal D.kF ↔ g ∈ Gal B.E ∧ g ∈ Gal D.F := ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup _ _

theorem c0_conj_mem_gal_kF {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) : A.c0 * g * A.c0 ∈ Gal D.kF :=
  (mem_gal_kF_iff).2 ⟨c0_conj_mem_gal_E A ((mem_gal_kF_iff).1 hg).1, mul_mem (mul_mem (c0_props A).1 ((mem_gal_kF_iff).1 hg).2) (c0_props A).1⟩

theorem cc_c0_conj {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.cc (A.c0 * g * A.c0) = A.cc g := by
  obtain ⟨hF, h0, h1⟩ := c0_props A
  rw [A.cocyc _ (mul_mem hF hg) _ hF, A.cocyc _ hF _ hg, h0, h1]
  simp

theorem c0_conj_G {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) : A.c0 * g * A.c0 ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨hk, hM⟩ := (ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup _ _).1 hg
  obtain ⟨hF, hc⟩ := (A.hM g).1 hM
  exact (ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup _ _).2 ⟨c0_conj_mem_gal_kF A hk,
    (A.hM _).2 ⟨mul_mem (mul_mem (c0_props A).1 hF) (c0_props A).1, by rw [cc_c0_conj A hF, hc]⟩⟩

theorem hmem (a : Fin B.p) : (A.t a)⁻¹ * (A.c0 * A.t a * A.c0) ∈ Gal (D.kF ⊔ A.M) := by
  have hk : A.t a ∈ Gal D.kF := (ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A).1 a
  have hF := ((mem_gal_kF_iff).1 hk).2
  have hc := (c0_props A).1
  refine (ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup _ _).2 ⟨mul_mem (inv_mem hk) (c0_conj_mem_gal_kF A hk),
    (A.hM _).2 ⟨mul_mem (inv_mem hF) (mul_mem (mul_mem hc hF) hc), ?_⟩⟩
  rw [A.cocyc _ (inv_mem hF) _ (mul_mem (mul_mem hc hF) hc), cc_c0_conj A hF, ← A.cocyc _ (inv_mem hF) _ hF,
    inv_mul_cancel, ArtinGaloisProofs.DescentsExistUnique.cc_one]

def ch (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) : Ql B.p := (A.psiEta η g).val 0 0

variable (hη : A.Ari η)
include hη

theorem character_mul_of_mem_gal {x y : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) :
    ch A η (x * y) = ch A η x * ch A η y :=
  ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul (ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hη.1) hx hy

theorem character_map_one₃ : ch A η 1 = 1 := ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_one (ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hη.1)

theorem character_inv_of_mem_gal {x : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) : ch A η x⁻¹ = (ch A η x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← character_mul_of_mem_gal A hη (inv_mem hx) hx, inv_mul_cancel, character_map_one₃ A hη])

theorem ch_conj_c0_eq_inv {x : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) : ch A η (A.c0 * x * A.c0) = (ch A η x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have e1 : A.xi (A.c0 * x * A.c0) = (A.xi x)⁻¹ := by
    have := A.isW.inv x hx
    rw [c0_inv] at this
    simp [F0.xi, this, ofAdd_neg]
  have key : ∀ (M N : GL (Fin 1) (Ql B.p)), M * N = 1 → M.val 0 0 * N.val 0 0 = 1 := fun M N h => by
    have := congrArg (fun Z : GL (Fin 1) (Ql B.p) => Z.val 0 0) h
    simpa [Matrix.mul_apply] using this
  have u : ∀ u : (Ql B.p)ˣ, ((u⁻¹ : (Ql B.p)ˣ) : Ql B.p) * u = 1 := fun u => Units.inv_mul u
  have k1 := key _ _ (inv_mul_cancel (A.ψ x))
  simp only [ch, F0.psiEta, A.anti A.c0 A.hc0 x hx, e1, map_inv, Units.val_mul, Units.coe_map, Matrix.mul_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Units.coe_map_inv]
  have sc : ∀ z : Ql B.p, (Matrix.scalar (Fin 1) z) 0 0 = z := fun z => by simp
  erw [sc, sc]
  linear_combination (((η (A.xi x))⁻¹ : (Ql B.p)ˣ) : Ql B.p) * (η (A.xi x) : Ql B.p) * k1 + u (η (A.xi x))

theorem J_val {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) :
    (J A η g).val = ArtinGaloisProofs.InducedHodgeTateWeightStep.mat A.t (D.kF ⊔ A.M) (A.psiEta η) g :=
  ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep (ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hη.1) (ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A) hg

theorem J_mul {g h : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hh : h ∈ Gal D.kF) : J A η (g * h) = J A η g * J A η h :=
  Units.ext (by
    rw [Units.val_mul, J_val A hη hg, J_val A hη hh, J_val A hη (mul_mem hg hh),
      ArtinGaloisProofs.InducedHodgeTateWeightStep.mat_mul (ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hη.1) (ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A) g hh])

theorem J_inv {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) : J A η g⁻¹ = (J A η g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← J_mul A hη (inv_mem hg) hg, inv_mul_cancel]
  refine Units.ext ?_
  rw [J_val A hη (one_mem _), ArtinGaloisProofs.InducedHodgeTateWeightStep.mat_one (ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hη.1) (ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A)]
  rfl

theorem charpoly_c0 {f : AbsGaloisRat} (hf : f ∈ Gal D.kF) :
    (J A η (A.c0 * f * A.c0)).val.charpoly = (J A η f⁻¹).val.charpoly := by
  rw [J_val A hη (c0_conj_mem_gal_kF A hf), J_val A hη (inv_mem hf)]
  set m := ArtinGaloisProofs.InducedHodgeTateWeightStep.mat A.t (D.kF ⊔ A.M) (A.psiEta η) with hm
  let d : Fin B.p → Ql B.p := fun a => ch A η ((A.t a)⁻¹ * (A.c0 * A.t a * A.c0))
  have d0 : ∀ a, d a ≠ 0 := fun a h => by
    have := character_mul_of_mem_gal A hη (inv_mem (hmem A a)) (hmem A a)
    rw [inv_mul_cancel, character_map_one₃ A hη, show ch A η ((A.t a)⁻¹ * (A.c0 * A.t a * A.c0)) = 0 from h, mul_zero] at this
    exact one_ne_zero this
  let U : (Matrix (Fin B.p) (Fin B.p) (Ql B.p))ˣ := ⟨Matrix.diagonal d, Matrix.diagonal fun a => (d a)⁻¹,
    by simp [d0], by simp [d0]⟩
  have e : m (A.c0 * f * A.c0) = U.val * (m f⁻¹)ᵀ * (U⁻¹).val := by
    ext a b
    show _ = (Matrix.diagonal d * (m f⁻¹)ᵀ * Matrix.diagonal fun a => (d a)⁻¹) a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    simp only [hm, ArtinGaloisProofs.InducedHodgeTateWeightStep.mat]
    set x := (A.t a)⁻¹ * (A.c0 * f * A.c0) * A.t b with hx
    set y := (A.t b)⁻¹ * f⁻¹ * A.t a with hy
    set α := (A.t a)⁻¹ * (A.c0 * A.t a * A.c0) with hα
    set β := (A.t b)⁻¹ * (A.c0 * A.t b * A.c0) with hβ
    have cc := cc_mul_self A.hc0
    have e1 : A.c0 * x * A.c0 = α⁻¹ * y⁻¹ * β := by
      simp only [hx, hy, hα, hβ, mul_inv_rev, inv_inv, c0_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
    have e2 : x = A.c0 * (α⁻¹ * y⁻¹ * β) * A.c0 := by
      rw [← e1]
      simp only [mul_assoc, cc, mul_one]
      rw [← mul_assoc, cc, one_mul]
    have ha : α ∈ Gal (D.kF ⊔ A.M) := hmem A a
    have hb : β ∈ Gal (D.kF ⊔ A.M) := hmem A b
    have iff1 : x ∈ Gal (D.kF ⊔ A.M) ↔ y ∈ Gal (D.kF ⊔ A.M) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := c0_conj_G A h
        rw [e1] at this
        exact inv_mem_iff.1 ((Subgroup.mul_mem_cancel_left _ (inv_mem ha)).1 ((Subgroup.mul_mem_cancel_right _ hb).1 this))
      · rw [e2]; exact c0_conj_G A (mul_mem (mul_mem (inv_mem ha) (inv_mem h)) hb)
    by_cases h : y ∈ Gal (D.kF ⊔ A.M)
    · rw [if_pos h, if_pos (iff1.2 h)]
      show ch A η x = d a * ch A η y * (d b)⁻¹
      rw [e2, ch_conj_c0_eq_inv A hη (mul_mem (mul_mem (inv_mem ha) (inv_mem h)) hb), character_mul_of_mem_gal A hη (mul_mem (inv_mem ha) (inv_mem h)) hb,
        character_mul_of_mem_gal A hη (inv_mem ha) (inv_mem h), character_inv_of_mem_gal A hη ha, character_inv_of_mem_gal A hη h, mul_inv, mul_inv, inv_inv, inv_inv]
    · rw [if_neg h, if_neg (fun k => h (iff1.1 k)), mul_zero, zero_mul]
  rw [e, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_transpose]

theorem charpoly_conj {g f : AbsGaloisRat} (hg : g ∈ Gal D.F) (hf : f ∈ Gal D.kF) :
    (J A η (g * f * g⁻¹)).val.charpoly = (J A η (if g ∈ Gal B.E then f else f⁻¹)).val.charpoly := by
  have inner : ∀ v h : AbsGaloisRat, v ∈ Gal D.kF → h ∈ Gal D.kF →
      (J A η (v * h * v⁻¹)).val.charpoly = (J A η h).val.charpoly := fun v h hv hh => by
    rw [J_mul A hη (mul_mem hv hh) (inv_mem hv), J_mul A hη hv hh, J_inv A hη hv, Units.val_mul, Units.val_mul,
      Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  by_cases hE : g ∈ Gal B.E
  · rw [if_pos hE, inner g f ((mem_gal_kF_iff).2 ⟨hE, hg⟩) hf]
  · rw [if_neg hE]
    have hv : g * A.c0 ∈ Gal D.kF := by
      refine (mem_gal_kF_iff).2 ⟨?_, mul_mem hg (c0_props A).1⟩
      rcases ArtinGaloisProofs.F10_two.E_two A.hc0 g with h | h
      · exact absurd h hE
      · rw [c0_inv] at h
        have := c0_conj_mem_gal_E A h
        rwa [← mul_assoc, cc_mul_self A.hc0, one_mul] at this
    have e : g * f * g⁻¹ = (g * A.c0) * (A.c0 * f * A.c0) * (g * A.c0)⁻¹ := by
      rw [mul_inv_rev, c0_inv]
      simp only [mul_assoc]
      rw [← mul_assoc A.c0 A.c0, cc_mul_self A.hc0, one_mul, ← mul_assoc A.c0 A.c0, cc_mul_self A.hc0, one_mul]
    rw [e, inner _ _ hv (c0_conj_mem_gal_kF A hf), charpoly_c0 A hη hf]

end ArtinGaloisProofs.DescentDualInvariance
