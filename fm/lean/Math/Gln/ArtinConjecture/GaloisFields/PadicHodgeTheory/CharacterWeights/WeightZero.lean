import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.PlacesAboveP

set_option autoImplicit false
open DworkFamily.St
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace Over IsAbelianProPQuotient₂)
open ArtinGalois.Fam.CharacterHodgeTateWeights (eX EtaSmall ComplexConjInvertsXi RotationMovesCorrectedWeights)
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CharacterHodgeTateWeights

section data
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem eX_val (g : AbsGaloisRat) : (eX A η g).val 0 0 = (η (A.xi g) : Ql B.p) := by
  simp [eX]

theorem psiEta_val (g : AbsGaloisRat) : (A.psiEta η g).val 0 0 = (A.ψ g).val 0 0 * (eX A η g).val 0 0 :=
  gl_fin_one_mul_val (A.ψ g) (eX A η g)

theorem eX_mul {u v : AbsGaloisRat} (hu : u ∈ Gal (D.kF ⊔ A.M)) (hv : v ∈ Gal (D.kF ⊔ A.M)) :
    eX A η (u * v) = eX A η u * eX A η v := by
  unfold eX
  rw [show A.xi (u * v) = A.xi u * A.xi v from congrArg Multiplicative.ofAdd (A.isW.hom u hu v hv), map_mul,
    map_mul]

theorem eX_one {g : AbsGaloisRat} (h : A.a g = 0) : eX A η g = 1 := by
  unfold eX
  rw [show A.xi g = 1 from congrArg Multiplicative.ofAdd h, map_one, map_one]

theorem eX_conj (hC : ComplexConjInvertsXi) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) :
    eX A η (c * g * c⁻¹) = (eX A η g)⁻¹ := by
  unfold eX
  rw [show A.xi (c * g * c⁻¹) = (A.xi g)⁻¹ from congrArg Multiplicative.ofAdd (hC B D A c hc g hg).2, map_inv,
    map_inv]

theorem psiEta_conj (hC : ComplexConjInvertsXi) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) :
    A.psiEta η (c * g * c⁻¹) = (A.psiEta η g)⁻¹ := by
  show A.ψ (c * g * c⁻¹) * eX A η (c * g * c⁻¹) = (A.ψ g * eX A η g)⁻¹
  rw [eX_conj A η hC hc hg, cc_inv hc, A.anti c hc g hg, mul_inv_rev, gl_fin_one_mul_comm]

theorem eX_cont (hA : A.Ari η) : ContinuousOn (fun g => (eX A η g).val) (Gal (D.kF ⊔ A.M)) := by
  have hη : Continuous fun y : Fin A.dW → ℤ_[B.p] => (η (Multiplicative.ofAdd y) : Ql B.p) := hA.1
  have h1 : ContinuousOn (fun g => (η (A.xi g) : Ql B.p)) (Gal (D.kF ⊔ A.M)) :=
    hη.comp_continuousOn A.isW.cont
  have e : (fun g => (eX A η g).val) = fun g => Matrix.of fun _ _ => (η (A.xi g) : Ql B.p) :=
    funext fun g => Matrix.ext fun i j => by fin_cases i; fin_cases j; exact eX_val A η g
  rw [e]
  exact continuousOn_pi.2 fun _ => continuousOn_pi.2 fun _ => h1

theorem eX_rep (hA : A.Ari η) : IsRep (D.kF ⊔ A.M) (eX A η) :=
  ⟨fun _ ha _ hb => eX_mul A η ha hb, eX_cont A η hA⟩

theorem eX_unr (hA : A.Ari η) {P : Ideal Zb} (hP : Over B.p P) (h1 : ¬ LieOverSamePlace A.Gv P A.Pv)
    (h2 : ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv)) {j : Qb →+* Ql B.p} (hj : Ind j P) :
    IsDeRhamLocalRep (localGaloisSubgroup j (D.kF ⊔ A.M) P) (pullbackToLocalGalois j (eX A η)) ∧
      ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j (D.kF ⊔ A.M) P) (pullbackToLocalGalois j (eX A η)) γ {0} := by
  have r := isRepL_of (ArtinGaloisProofs.InertiaFiniteIndex.fd_G A) hj (eX_rep A η hA)
  obtain ⟨c, h⟩ := (PadicHodge.local_admissibility_laws B.p).unr 1 _ _ r fun g hg hd => by
    have hi : res j g ∈ Ine P := ((PadicHodge.trans B.p).ine P j g hj).2 hd
    exact eX_one A η (A.isW.ram P hP.1 h1 h2 (res j g) ⟨hi, (mem_locR_iff.1 hg).2⟩)
  refine ⟨(PadicHodge.local_admissibility_laws B.p).cris_dR _ _ _ c, fun γ => ?_⟩
  have := h γ
  rw [Multiset.replicate_one] at this
  exact this

end data
end ArtinGaloisProofs.CharacterHodgeTateWeights
