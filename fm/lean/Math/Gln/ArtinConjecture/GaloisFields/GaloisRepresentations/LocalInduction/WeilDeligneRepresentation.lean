import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.SemisimpleElements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

section img
variable {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb)

theorem img_uniq {w : (lf v).W} {g g' : AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) (h' : RegularReciprocity.St.IsWeilGroupImage i w g') : g = g' := by
  ext x
  apply i.injective
  rw [h x, h' x]

theorem img_mul {w1 w2 : (lf v).W} {g1 g2 : AbsGaloisRat} (h1 : RegularReciprocity.St.IsWeilGroupImage i w1 g1) (h2 : RegularReciprocity.St.IsWeilGroupImage i w2 g2) :
    RegularReciprocity.St.IsWeilGroupImage i (w1 * w2) (g1 * g2) := by
  intro x
  show i (g1 (g2 x)) = (w1.1.1 * w2.1.1) (i x)
  rw [AlgEquiv.mul_apply, h1, h2]

theorem img_one : RegularReciprocity.St.IsWeilGroupImage i (1 : (lf v).W) 1 := fun _ => rfl

theorem img_mem (hi : RegularReciprocity.St.Over v i) {w : (lf v).W} {g : AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ Gal K := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply i.injective
  rw [h x]
  have := hi ⟨x, hx⟩
  simp only at this
  rw [this]
  exact w.1.1.commutes _

end img

variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)
variable {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb) (hex : ∀ w : (lf v).W, ∃ g, RegularReciprocity.St.IsWeilGroupImage i w g)

def gal (w : (lf v).W) : AbsGaloisRat := (hex w).choose
theorem gal_spec (w : (lf v).W) : RegularReciprocity.St.IsWeilGroupImage i w (gal i hex w) := (hex w).choose_spec

def inducedWeilRepresentation (hi : RegularReciprocity.St.Over v i) (hk : D.kF ≤ K) : (lf v).W →* LocalCorrespondence.Mat B.p where
  toFun w := (InducedCharacterMatrix A η (gal i hex w)).map B.iC
  map_one' := by
    rw [img_uniq i (gal_spec i hex 1) (img_one i), Am_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' a b := by
    rw [img_uniq i (gal_spec i hex (a * b)) (img_mul i (gal_spec i hex a) (gal_spec i hex b)),
      Am_mul A η (gal_anti hk (img_mem i hi (gal_spec i hex b)))]
    exact Matrix.map_mul (f := B.iC.toRingHom)

theorem inducedWeilRepresentation_apply (hi : RegularReciprocity.St.Over v i) (hk : D.kF ≤ K) (w : (lf v).W) :
    inducedWeilRepresentation A η i hex hi hk w = (InducedCharacterMatrix A η (gal i hex w)).map B.iC := rfl

theorem deg_mul {x : LocalCorrespondence.LF} (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := rfl
theorem deg_inv {x : LocalCorrespondence.LF} (a : x.W) : LocalCorrespondence.LF.deg a⁻¹ = - LocalCorrespondence.LF.deg a := rfl

theorem inducedWeilRepresentation_eq_one_of_deg_eq_zero (hi : RegularReciprocity.St.Over v i) (hk : D.kF ≤ K) {P : Ideal Zb} (hP : ArtinGalois.Fam.Lies P v)
    (hv : (B.p : 𝓞 K) ∉ v.asIdeal) (hine : ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ Ine P)
    (w : (lf v).W) (hw : LocalCorrespondence.LF.deg w = 0) : inducedWeilRepresentation A η i hex hi hk w = 1 := by
  have hp : ((B.p : ℕ) : Zb) ∉ P := by
    intro h; apply hv
    rw [← hP.2, Ideal.under, Ideal.mem_comap, map_natCast]; exact h
  rw [inducedWeilRepresentation_apply, Am_eq_one_of_mem_inertia A η hP.1 hp (hine w _ hw (gal_spec i hex w)) (gal_anti hk (img_mem i hi (gal_spec i hex w)))]
  exact Matrix.map_one _ (map_zero _) (map_one _)

def InducedWeilDeligneRep (hi : RegularReciprocity.St.Over v i) (hk : D.kF ≤ K) {P : Ideal Zb} (hP : ArtinGalois.Fam.Lies P v)
    (hv : (B.p : 𝓞 K) ∉ v.asIdeal) (hine : ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ Ine P) :
    LocalCorrespondence.WD (lf v) B.p where
  ρ := inducedWeilRepresentation A η i hex hi hk
  N := 0
  smooth := by
    refine isOpen_iff_forall_mem_open.2 fun w hw => ⟨{u | LocalCorrespondence.LF.deg u = LocalCorrespondence.LF.deg w}, fun u hu => ?_,
      (isOpen_discrete {d : Multiplicative ℤ | d.toAdd = LocalCorrespondence.LF.deg w}).preimage
        (continuous_snd.comp continuous_subtype_val), rfl⟩
    have h0 : LocalCorrespondence.LF.deg (w⁻¹ * u) = 0 := by
      rw [deg_mul, deg_inv]; rw [show LocalCorrespondence.LF.deg u = LocalCorrespondence.LF.deg w from hu]; ring
    show inducedWeilRepresentation A η i hex hi hk u = 1
    have e : u = w * (w⁻¹ * u) := by group
    rw [e, map_mul, inducedWeilRepresentation_eq_one_of_deg_eq_zero A η i hex hi hk hP hv hine _ h0, mul_one]
    exact hw
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := inducedCharacterMatrix_isSemisimple A η (gal_anti hk (img_mem i hi (gal_spec i hex w)))

theorem Vw_unramified (hi : RegularReciprocity.St.Over v i) (hk : D.kF ≤ K) {P : Ideal Zb} (hP : ArtinGalois.Fam.Lies P v)
    (hv : (B.p : 𝓞 K) ∉ v.asIdeal) (hine : ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ Ine P) :
    (InducedWeilDeligneRep A η i hex hi hk hP hv hine).Unr := by
  refine ⟨rfl, eq_top_iff.2 fun x _ => ?_⟩
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf]
  intro w hw
  show x ∈ LinearMap.ker (inducedWeilRepresentation A η i hex hi hk w - 1).mulVecLin
  rw [inducedWeilRepresentation_eq_one_of_deg_eq_zero A η i hex hi hk hP hv hine w hw, sub_self]
  simp

theorem charpoly_Vw_eq_map_charpoly_indRep (hi : RegularReciprocity.St.Over v i) (hk : D.kF ≤ K) {P : Ideal Zb} (hP : ArtinGalois.Fam.Lies P v)
    (hv : (B.p : 𝓞 K) ∉ v.asIdeal) (hine : ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ Ine P)
    (Φ : (lf v).W) (g : AbsGaloisRat) (hg : RegularReciprocity.St.IsWeilGroupImage i Φ g) :
    ((InducedWeilDeligneRep A η i hex hi hk hP hv hine).ρ Φ).charpoly =
      (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.charpoly.map B.iC.toRingHom := by
  have e := img_uniq i (gal_spec i hex Φ) hg
  show (inducedWeilRepresentation A η i hex hi hk Φ).charpoly = _
  rw [inducedWeilRepresentation_apply, e, indRep_val A η (gal_anti hk (img_mem i hi hg))]
  exact Matrix.charpoly_map (InducedCharacterMatrix A η g) B.iC.toRingHom

end ArtinGaloisProofs.LocalInductionOfCharacter
