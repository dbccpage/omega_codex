import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.SmallElements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.LocalArtinImage (GalTrans EmbSame PowNbhd LocalArtinKernel LocalGaloisImage SplitE)

theorem under_smul {k : Fld} {τ : AbsGaloisRat} (hτ : τ ∈ Gal k) (Q : Ideal Zb) : (τ • Q).under (𝓞 k) = Q.under (𝓞 k) := by
  ext z
  show algebraMap (𝓞 k) Zb z ∈ τ • Q ↔ algebraMap (𝓞 k) Zb z ∈ Q
  rw [mem_smul_iff]
  have e : τ⁻¹ • algebraMap (𝓞 k) Zb z = algebraMap (𝓞 k) Zb z := by
    apply RingOfIntegers.ext
    rw [smul_coe]
    exact (gal_iff k τ⁻¹).1 (inv_mem hτ) _ (z : k).2
  rw [e]

variable {B : Base} {D : Datum B}

theorem tau_H (hGT : GalTrans) (hSE : SplitE) (A : F0 D) {v : D.P} (r0 : Ref A v) {τ : AbsGaloisRat} (hτF : τ ∈ Gal D.F)
    {i2 : Qb →+* (LocalCorrespondence.lf v.1).Kb} (hτ : ∀ z, i2 z = r0.i (τ z)) {σ2 : Qb →+* Ql B.p} {P2 : Ideal Zb}
    (hs2 : RegularReciprocity.St.InduceSamePrime i2 σ2 P2) (hsm2 : LieOverSamePlace A.Gv P2 A.Pv) : τ ∈ Gal (D.kF ⊔ A.M) := by
  have hP2 : P2 = τ⁻¹ • r0.P := by
    ext z
    rw [hs2.2 z, hτ, mem_smul_iff, inv_inv, r0.same.2]
    rfl
  have hE : (τ⁻¹ • r0.P).under (𝓞 B.E) = r0.P.under (𝓞 B.E) := by
    rw [← hP2]
    exact under_tower (A.hE.trans A.hGv.1) (hsm2.trans r0.small.symm)
  have hτE : τ ∈ Gal B.E := by
    have := hSE B r0.P r0.max (prime_mem_refEmbedding_ideal A r0) τ⁻¹ hE
    simpa using inv_mem this
  have hτkF : τ ∈ Gal D.kF := by
    show τ ∈ (B.E ⊔ D.F).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨hτE, hτF⟩
  have hkf2 : LieOverSamePlace D.kF r0.Pw P2 := by
    rw [hP2]
    exact r0.kf.trans (under_smul (inv_mem hτkF) r0.P).symm
  have hmax2 : P2.IsMaximal := by
    have : r0.P.IsPrime := r0.max.isPrime
    have : P2.IsPrime := by rw [hP2]; infer_instance
    apply max_of_prime_under D.kF
    have hm : (r0.P.under (𝓞 D.kF)).IsMaximal := by
      have := r0.max
      exact Ideal.IsMaximal.under (𝓞 D.kF) r0.P
    rw [hP2, under_smul (inv_mem hτkF)]
    exact hm
  have hu := r0.uniq P2 hmax2 hkf2 hsm2
  obtain ⟨δ, hδ, hδP⟩ := hGT (D.kF ⊔ A.M) (finiteDimensional_kF_sup A) P2 r0.P hmax2 r0.max hu.symm
  have hdec : δ * τ⁻¹ ∈ DecompositionGroupAt r0.P := by
    show δ * τ⁻¹ ∈ MulAction.stabilizer AbsGaloisRat r0.P
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hP2, hδP]
  have hF : δ * τ⁻¹ ∈ Gal D.F := mul_mem (H_le_F A hδ) (inv_mem hτF)
  have h1 := spl_H A r0.P ⟨r0.max, prime_mem_refEmbedding_ideal A r0⟩ ⟨hdec, hF⟩
  have h2 : τ⁻¹ ∈ Gal (D.kF ⊔ A.M) := by
    have := mul_mem (inv_mem hδ) h1
    simpa using this
  simpa using inv_mem h2

end ArtinGaloisProofs.LocalArtinImage
