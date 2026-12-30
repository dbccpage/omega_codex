import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LinearWeights.WeightTable
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.SplitTotallyReal
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.DualAndTensor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ConjugateWeights
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.DecompositionGroups

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7)

noncomputable section
namespace ArtinGaloisProofs.VertexWeightTable

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma ind_ex (σ : Qb →+* Ql p) : ∃ P, Ind σ P := by
  obtain ⟨Q, _, _, hQ⟩ := (PadicHodge.trans p).ind σ
  exact ⟨Q, hQ⟩

abbrev sqrtPrimeProduct (d2 : I2 d1) : Qb := ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)

def ee (d2 : I2 d1) (d3 : I3 p d1 d2) (σ : Qb →+* Ql p) : Bool := decide (σ (sqrtPrimeProduct d2) = d3.j (sqrtPrimeProduct d2))

def lab (d6 : I6 d5) (R P : Ideal Zb) : ZMod p :=
  if h : ∃ g ∈ Gal d2.kp, g • P = R then d6.c h.choose else 0

lemma neZ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

def toFin (z : ZMod p) : Fin p := ⟨z.val, by have := (neZ : NeZero p); exact ZMod.val_lt z⟩

lemma toFin_cast (z : ZMod p) : (((toFin z : Fin p) : ℕ) : ZMod p) = z := by
  have := (neZ : NeZero p); exact ZMod.natCast_zmod_val z

lemma toFin_inj : Function.Injective (toFin : ZMod p → Fin p) := fun x y h => by
  rw [← toFin_cast x, ← toFin_cast y, h]

lemma toFin_zero : ((toFin (0 : ZMod p) : Fin p) : ℕ) = 0 := by
  have := (neZ : NeZero p); simp [toFin]

def wf (d6 : I6 d5) (σ : Qb →+* Ql p) : ℤ :=
  if LieOverSamePlace d2.k (ind_ex σ).choose d3.v0 then wt0 d3.b d4.κ (ee d2 d3 σ) (toFin (lab d6 d3.v0 (ind_ex σ).choose))
  else if LieOverSamePlace d2.k (ind_ex σ).choose d3.v1 then
    wt1 d3.b d4.κ (ee d2 d3 σ) (toFin (lab d6 d3.v1 (ind_ex σ).choose))
  else 0

lemma wf_eq (d6 : I6 d5) {σ : Qb →+* Ql p} {P : Ideal Zb} (hP : Ind σ P) :
    wf d6 σ = if LieOverSamePlace d2.k P d3.v0 then wt0 d3.b d4.κ (ee d2 d3 σ) (toFin (lab d6 d3.v0 P))
      else if LieOverSamePlace d2.k P d3.v1 then wt1 d3.b d4.κ (ee d2 d3 σ) (toFin (lab d6 d3.v1 P)) else 0 := by
  have e : (ind_ex σ).choose = P := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_uniq (ind_ex σ).choose_spec hP
  unfold wf; rw [e]

lemma c_eq_of_smul_eq (d6 : I6 d5) {R P : Ideal Zb} (hR : Over p R) {g g' : AbsGaloisRat} (hg : g ∈ Gal d2.kp) (hgP : g • P = R)
    (hg' : g' ∈ Gal d2.kp) (hgP' : g' • P = R) : d6.c g' = d6.c g := by
  have hd : g' * g⁻¹ ∈ DecompositionGroupAt R ⊓ Gal d2.kp := by
    refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mul_mem _ hg' (Subgroup.inv_mem _ hg)⟩
    show (g' * g⁻¹) • R = R
    rw [mul_smul, ← hgP, inv_smul_smul]
    exact hgP'.trans hgP.symm
  have hMt : g' * g⁻¹ ∈ Gal d6.Mt := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.2 (ArtinGaloisProofs.DecompositionGroupSplitting.decomposition_fixes_Mt d6 R hR _ hd)
  obtain ⟨_, hc, hω⟩ := (d6.hMt _).1 hMt
  have e : g' = (g' * g⁻¹) * g := by group
  rw [e, d6.cocyc _ (Subgroup.mem_inf.1 hd).2 _ hg, hc, hω]
  simp

lemma label_eq_of_smul_eq (d6 : I6 d5) {R P : Ideal Zb} (hR : Over p R) {g : AbsGaloisRat} (hg : g ∈ Gal d2.kp) (hgP : g • P = R) :
    lab d6 R P = d6.c g := by
  have h : ∃ g ∈ Gal d2.kp, g • P = R := ⟨g, hg, hgP⟩
  unfold lab
  rw [dif_pos h]
  exact c_eq_of_smul_eq d6 hR hg hgP h.choose_spec.1 h.choose_spec.2

lemma label_smul₃ (d6 : I6 d5) {R P : Ideal Zb} (hR : Over p R) {g : AbsGaloisRat} (hg : g ∈ Gal d2.kp) (hgP : g • P = R)
    {h : AbsGaloisRat} (hh : h ∈ Gal d6.M) : lab d6 R (h • P) = lab d6 R P := by
  have hhi' := (d6.hM _).1 (inv_mem hh)
  rw [label_eq_of_smul_eq d6 hR hg hgP, label_eq_of_smul_eq d6 hR (mul_mem hg hhi'.1) (by rw [mul_smul, inv_smul_smul, hgP]),
    d6.cocyc _ hg _ hhi'.1, hhi'.2, mul_zero, add_zero]

lemma exists_g {R P : Ideal Zb} (hR : Over p R) (hP : Over p P) (h : LieOverSamePlace d2.k P R) :
    ∃ g ∈ Gal d2.kp, g • P = R :=
  ArtinGalois.Fam.LocalArtinImage.galTrans_holds d2.kp inferInstance P R hP.1 hR.1 (ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono ArtinGaloisProofs.RelativeIndexOrder.plusField_le_baseField h)

lemma vert (d6 : I6 d5) (d7 : I7 d6) {R u : Ideal Zb} (hR : Over p R) {g : AbsGaloisRat} (hg : g ∈ Gal d2.kp)
    (hgu : g • u = R) {s : AbsGaloisRat} (hs : s ∈ Gal d7.kk) :
    lab d6 R (s⁻¹ • u) = d6.c g + (d2.ω g : ZMod p) * d6.c s := by
  have hs' : s ∈ Gal d2.kp := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le (ArtinGaloisProofs.InducedRepresentationBreaks.plusField_le_extensionField d7) hs
  rw [label_eq_of_smul_eq d6 hR (mul_mem hg hs') (by rw [mul_smul, smul_inv_smul, hgu]), d6.cocyc _ hg _ hs']

lemma baseField_le_extensionField {d6 : I6 d5} (d7 : I7 d6) : d2.k ≤ d7.kk := le_sup_left

end ArtinGaloisProofs.VertexWeightTable
