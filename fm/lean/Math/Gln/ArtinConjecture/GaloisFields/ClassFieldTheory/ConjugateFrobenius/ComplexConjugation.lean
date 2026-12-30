import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.RamifiedPlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)

lemma comb {ι : Type} [DecidableEq ι] {vi vj ci cj : ι} {ord : ι → ℤ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hij : vi ≠ vj) (hord : ∀ w, ord w = (if w = vi then a else 0) - (if w = vj then b else 0))
    {e1 e2 : ℕ} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0)
    (h1 : ord vi = e1 * ord ci) (h2 : ord vj = e2 * ord cj) : ci = vi ∧ cj = vj := by
  have ovi : ord vi = a := by rw [hord]; simp [hij]
  have ovj : ord vj = -b := by rw [hord]; simp [Ne.symm hij]
  have e1p : (0 : ℤ) < e1 := by exact_mod_cast Nat.pos_of_ne_zero he1
  have e2p : (0 : ℤ) < e2 := by exact_mod_cast Nat.pos_of_ne_zero he2
  constructor
  · by_contra hc
    by_cases hcj : ci = vj
    · rw [ovi, hcj, ovj] at h1; nlinarith
    · have : ord ci = 0 := by rw [hord]; simp [hc, hcj]
      rw [ovi, this] at h1; omega
  · by_contra hc
    by_cases hci : cj = vi
    · rw [ovj, hci, ovi] at h2; nlinarith
    · have : ord cj = 0 := by rw [hord]; simp [hc, hci]
      rw [ovj, this] at h2; omega

section H
variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D)

lemma conj_Mt' {g h : AbsGaloisRat} (hg : g ∈ Gal D.F) (hh : h ∈ Gal A.Mt) : g⁻¹ * h * g ∈ Gal A.Mt := by
  obtain ⟨hF, hc, hw⟩ := (A.hMt h).1 hh
  have gi : g⁻¹ ∈ Gal D.F := inv_mem hg
  have gih : g⁻¹ * h ∈ Gal D.F := mul_mem gi hF
  have w1 : A.ω g⁻¹ * A.ω g = 1 := by rw [← A.ωmul _ gi _ hg, inv_mul_cancel, ArtinGaloisProofs.F10_two.omega_one A]
  have c1 : A.cc g⁻¹ + (A.ω g⁻¹ : ZMod B.p) * A.cc g = 0 := by
    rw [← A.cocyc _ gi _ hg, inv_mul_cancel, ArtinGaloisProofs.F10_two.cc_one A]
  refine (A.hMt _).2 ⟨mul_mem gih hg, ?_, ?_⟩
  · rw [A.cocyc _ gih _ hg, A.cocyc _ gi _ hF, A.ωmul _ gi _ hF, hc, hw]
    simpa using c1
  · rw [A.ωmul _ gih _ hg, A.ωmul _ gi _ hF, hw, mul_one, w1]

lemma sup_le_extensionField : D.kF ⊔ A.M ≤ A.TildeCompositumField :=
  sup_le (ArtinGaloisProofs.LocalArtinImage.kF_le_K.trans le_sup_left) ((ArtinGaloisProofs.LocalArtinImage.field_le_largerField₂ A).trans le_sup_right)

lemma map_sup_le_of_le {L : Fld} (hKt : A.TildeCompositumField ≤ L) (a : Fin B.p) : (D.kF ⊔ A.M).map (A.t a).toAlgHom ≤ L := by
  rintro _ ⟨y, hy, rfl⟩
  apply hKt
  have hyK : y ∈ A.TildeCompositumField := sup_le_extensionField A hy
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.TildeCompositumField, IntermediateField.mem_fixedField_iff]
  intro h hh
  have ht : A.t a ∈ Gal D.K := A.cos.1 a
  have htF : A.t a ∈ Gal D.F := ArtinGaloisProofs.F10_two.gal_anti D.hFK ht
  have hsup : h ∈ Gal D.K ∧ h ∈ Gal A.Mt := ArtinGaloisProofs.F10_two.mem_sup.1 hh
  have hc : (A.t a)⁻¹ * h * A.t a ∈ Gal A.TildeCompositumField := ArtinGaloisProofs.F10_two.mem_sup.2
    ⟨mul_mem (mul_mem (inv_mem ht) hsup.1) ht, conj_Mt' A htF hsup.2⟩
  have hfix : ((A.t a)⁻¹ * h * A.t a) y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hc y hyK
  change h (A.t a y) = A.t a y
  have : h (A.t a y) = A.t a (((A.t a)⁻¹ * h * A.t a) y) := by
    simp only [AlgEquiv.mul_apply]
    rw [← AlgEquiv.mul_apply (A.t a), mul_inv_cancel, AlgEquiv.one_apply]
  rw [this, hfix]

def tau : ↥(D.kF ⊔ A.M) →+* ↥(D.kF ⊔ A.M) where
  toFun x := ⟨A.c0 x, ArtinGaloisProofs.CMFieldArtinMap.stab A le_rfl x.2⟩
  map_one' := Subtype.ext (map_one A.c0)
  map_mul' x y := Subtype.ext (map_mul A.c0 (x : DworkFamily.St.Qb) (y : DworkFamily.St.Qb))
  map_zero' := Subtype.ext (map_zero A.c0)
  map_add' x y := Subtype.ext (map_add A.c0 (x : DworkFamily.St.Qb) (y : DworkFamily.St.Qb))

abbrev pl (R : Ideal Zb) (hR : R.IsMaximal) : HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M)) :=
  (WeilDeligneTheory.ptP (D.kF ⊔ A.M) (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) R hR).v

lemma place_asIdeal_eq_under₃ (R : Ideal Zb) (hR : R.IsMaximal) : (pl A R hR).asIdeal = R.under (𝓞 ↥(D.kF ⊔ A.M)) := rfl

lemma val_conj (R : Ideal Zb) (hR : R.IsMaximal) : ∃ e : ℕ, e ≠ 0 ∧ ∀ a : ↥(D.kF ⊔ A.M),
    (pl A R hR).valuation ↥(D.kF ⊔ A.M) (tau A a) =
      ((pl A (A.c0⁻¹ • R) (smul_max _ hR)).valuation ↥(D.kF ⊔ A.M) a) ^ e :=
  WeilDeligneTheory.F.PlaceLiesOverAlong₂.val (WeilDeligneTheory.F.liesOver_of_smul_eq (x := WeilDeligneTheory.ptP (D.kF ⊔ A.M) (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) (A.c0⁻¹ • R) (smul_max _ hR))
    (y := WeilDeligneTheory.ptP (D.kF ⊔ A.M) (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) R hR) (tau A) A.c0 (fun _ => rfl) (smul_inv_smul _ _).symm)

lemma cc_c0_mem {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * A.c0 ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨φ, hφ⟩ := hc
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply φ.injective
  show φ (c (A.c0 x)) = φ x
  rw [hφ, ArtinGaloisProofs.CMFieldArtinMap.act A φ x hx, star_star]

lemma trans_c {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (R : Ideal Zb) (hR : R.IsMaximal)
    (h : (A.c0⁻¹ • R).under (𝓞 ↥(D.kF ⊔ A.M)) = R.under (𝓞 ↥(D.kF ⊔ A.M))) :
    ∃ σ ∈ Gal (D.kF ⊔ A.M), σ • (c • R) = R := by
  obtain ⟨τ, hτ, e⟩ := ArtinGalois.Fam.LocalArtinImage.galTrans_holds _ (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) _ _ (smul_max _ hR) hR h
  refine ⟨τ * (c * A.c0)⁻¹, mul_mem hτ (inv_mem (cc_c0_mem A hc)), ?_⟩
  rw [mul_smul, mul_inv_rev, mul_smul, inv_smul_smul, e]

end H
end ArtinGaloisProofs.RamifiedPrimeReciprocity
