import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.ReferenceEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.LocalArtinImage (GalTrans EmbSame PowNbhd LocalArtinKernel LocalGaloisImage SplitE)

theorem gal_apply_inv_apply (g : AbsGaloisRat) (z : Qb) : g (g⁻¹ z) = z := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

section img
variable {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb}

theorem img_gi {w : (LocalCorrespondence.lf v).W} {g : AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ LocalGaloisImage i := ⟨w.1.1, h⟩

theorem img_mul {w w' : (LocalCorrespondence.lf v).W} {g g' : AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) (h' : RegularReciprocity.St.IsWeilGroupImage i w' g') :
    RegularReciprocity.St.IsWeilGroupImage i (w * w') (g * g') := by
  intro z
  rw [AlgEquiv.mul_apply, h, h']
  rfl

theorem img_inv {w : (LocalCorrespondence.lf v).W} {g : AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) : RegularReciprocity.St.IsWeilGroupImage i w⁻¹ g⁻¹ := by
  intro z
  have h1 := h (g⁻¹ z)
  rw [gal_apply_inv_apply] at h1
  rw [h1]
  show _ = (w.1.1)⁻¹ (w.1.1 _)
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem img_one : RegularReciprocity.St.IsWeilGroupImage i (1 : (LocalCorrespondence.lf v).W) (1 : AbsGaloisRat) := fun _ => rfl

theorem gi_gal (hi : RegularReciprocity.St.Over v i) {g : AbsGaloisRat} (hg : g ∈ LocalGaloisImage i) : g ∈ Gal F := by
  obtain ⟨α, hα⟩ := hg
  rw [gal_iff]
  intro a ha
  apply i.injective
  have e : i a = algebraMap (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (algebraMap F (LocalCorrespondence.lf v).K ⟨a, ha⟩) := hi ⟨a, ha⟩
  rw [hα, e, α.commutes]

theorem gi_dec {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {P : Ideal Zb} (hs : RegularReciprocity.St.InduceSamePrime i j P)
    {g : AbsGaloisRat} (hg : g ∈ LocalGaloisImage i) : g ∈ DecompositionGroupAt P := by
  obtain ⟨α, hα⟩ := hg
  show g ∈ MulAction.stabilizer AbsGaloisRat P
  rw [MulAction.mem_stabilizer_iff]
  ext z
  rw [mem_smul_iff, hs.2, hs.2]
  have h1 := hα (g⁻¹ (z : Qb))
  rw [gal_apply_inv_apply] at h1
  have e : i ((g⁻¹ • z : Zb) : Qb) = α.symm (i z) := by
    rw [smul_coe, h1, AlgEquiv.symm_apply_apply]
  rw [e, ← spectralNorm_eq_of_equiv α.symm]

end img

variable {B : Base} {D : Datum B}

theorem prime_mem_refEmbedding_ideal (A : F0 D) {v : D.P} (r0 : Ref A v) : (B.p : Zb) ∈ r0.P := by
  obtain ⟨w, h1, h3⟩ := P_sub A v.1 v.2
  have hp := p_mem_of_liesOver h1 h3
  rw [← r0.underF, natCast_mem_under] at hp
  exact hp

theorem gi_H (A : F0 D) {v : D.P} (r0 : Ref A v) {g : AbsGaloisRat} (hg : g ∈ LocalGaloisImage r0.i) : g ∈ Gal (D.kF ⊔ A.M) :=
  spl_H A r0.P ⟨r0.max, prime_mem_refEmbedding_ideal A r0⟩ ⟨gi_dec r0.same hg, gi_gal r0.hov hg⟩

def SmallXiSubgroup (A : F0 D) (ε : ℝ) (hε : 0 < ε) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal (D.kF ⊔ A.M) ∧ ∀ t, ‖A.a g t‖ < ε}
  one_mem' := ⟨one_mem _, fun t => by rw [a_one]; simpa using hε⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun t => by
    rw [a_mul A ha.1 hb.1, Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (ha.2 t) (hb.2 t))⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun t => by
    rw [a_inv A ha.1, Pi.neg_apply, norm_neg]; exact ha.2 t⟩

theorem smallXiSubgroup_open (A : F0 D) (ε : ℝ) (hε : 0 < ε) : IsOpen (SmallXiSubgroup A ε hε : Set AbsGaloisRat) := by
  have hH : IsOpen ((D.kF ⊔ A.M).fixingSubgroup : Set AbsGaloisRat) := by
    have := finiteDimensional_kF_sup A
    exact IntermediateField.fixingSubgroup_isOpen _
  have ht : IsOpen {y : Fin A.dW → ℤ_[B.p] | ∀ t, ‖y t‖ < ε} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun t => isOpen_lt (continuous_norm.comp (continuous_apply t)) continuous_const
  exact A.isW.cont.isOpen_inter_preimage hH ht

theorem smallXiSubgroup_norm (A : F0 D) (ε : ℝ) (hε : 0 < ε) {g m : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M))
    (hm : m ∈ SmallXiSubgroup A ε hε) : g * m * g⁻¹ ∈ SmallXiSubgroup A ε hε := by
  have h1 : g * m ∈ Gal (D.kF ⊔ A.M) := mul_mem hg hm.1
  refine ⟨mul_mem h1 (inv_mem hg), fun t => ?_⟩
  rw [a_mul A h1 (inv_mem hg), a_mul A hg hm.1, a_inv A hg]
  have : A.a g + A.a m + -A.a g = A.a m := by abel
  rw [this]; exact hm.2 t

theorem smallXiSubgroup_comm (A : F0 D) (ε : ℝ) (hε : 0 < ε) {g g' : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M))
    (hg' : g' ∈ Gal (D.kF ⊔ A.M)) : g * g' * g⁻¹ * g'⁻¹ ∈ SmallXiSubgroup A ε hε := by
  have h1 : g * g' ∈ Gal (D.kF ⊔ A.M) := mul_mem hg hg'
  have h2 : g * g' * g⁻¹ ∈ Gal (D.kF ⊔ A.M) := mul_mem h1 (inv_mem hg)
  refine ⟨mul_mem h2 (inv_mem hg'), fun t => ?_⟩
  rw [a_mul A h2 (inv_mem hg'), a_mul A h1 (inv_mem hg), a_mul A hg hg', a_inv A hg, a_inv A hg']
  have : A.a g + A.a g' + -A.a g + -A.a g' = 0 := by abel
  rw [this]; simpa using hε

end ArtinGaloisProofs.LocalArtinImage
