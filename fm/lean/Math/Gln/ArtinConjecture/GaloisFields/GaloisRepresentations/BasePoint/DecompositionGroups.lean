import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InfinitelyManyPrimes

set_option autoImplicit false
open scoped Classical Pointwise NumberField
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8)
noncomputable section
namespace ArtinGaloisProofs.InducedRepresentationBreaks
open ArtinGaloisProofs.InducedHodgeTateWeightStep

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem samePl_mono {k k' : Fld} (h : k ≤ k') {P P' : Ideal Zb} (e : LieOverSamePlace k' P P') : LieOverSamePlace k P P' := by
  unfold LieOverSamePlace at e ⊢
  ext x
  have hx : algebraMap (NumberField.RingOfIntegers k') Zb
      (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x)
      = algebraMap (NumberField.RingOfIntegers k) Zb x := Subtype.ext rfl
  rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← hx, ← Ideal.mem_comap, ← Ideal.mem_comap]
  exact SetLike.ext_iff.1 e _

theorem omega_one (d3 : I3 p d1 d2) {Q : Ideal Zb} (hQ : Over p Q) {g : AbsGaloisRat} (hg : g ∈ DecompositionGroupAt Q)
    (hk : g ∈ Gal d2.k) : d2.ω g = 1 := by
  refine if_pos ?_
  set a : ℚ := (d2.l1 : ℚ) with ha
  set b : ℚ := (d2.l2 : ℚ) with hb
  obtain ⟨-, -, l, l'⟩ := d2.prime
  have gs : g (ArtinGalois.Data.sq (a * b)) = ArtinGalois.Data.sq (a * b) := mem_gal_sqrtField_iff₃.1 (gal_sup.1 hk).2
  have ne : ∀ q : ℚ, q ≠ 0 → ArtinGalois.Data.sq q ≠ 0 := fun q hq z => hq (by
    have := sq_sq q
    rw [z, zero_pow two_ne_zero] at this
    simpa using this.symm)
  have hs : ArtinGalois.Data.sq (a * b) = ArtinGalois.Data.sq a * ArtinGalois.Data.sq b ∨ ArtinGalois.Data.sq (a * b) = -(ArtinGalois.Data.sq a * ArtinGalois.Data.sq b) :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [mul_pow, sq_sq, sq_sq, sq_sq, map_mul])
  have hab : ∀ h : AbsGaloisRat, h (ArtinGalois.Data.sq (a * b)) = ArtinGalois.Data.sq (a * b) →
      h (ArtinGalois.Data.sq a) * h (ArtinGalois.Data.sq b) = ArtinGalois.Data.sq a * ArtinGalois.Data.sq b := fun h e => by
    rcases hs with z | z <;> rw [z] at e <;> simpa using e
  have hl1 : a ≠ 0 := by simpa [ha] using l.ne_zero
  have hl2 : b ≠ 0 := by simpa [hb] using l'.ne_zero
  have iA : Ine Q ≤ Gal (sqrtF a) := fun i hi => gal_iff.2 fun x hx => by
    simpa using d3.unr Q hQ.1 hQ.2 i hi 1 x ((le_sup_right.trans le_sup_right : sqrtF a ≤ d1.L ⊔ d2.k') hx)
  have iC : Ine Q ≤ Gal (sqrtF (a * b)) := fun i hi => gal_iff.2 fun x hx => by
    simpa using d3.inert.1 Q hQ.1 hQ.2 i hi 1 x hx
  have iB : Ine Q ≤ Gal (sqrtF b) := fun i hi => mem_gal_sqrtField_iff₃.2 (by
    have h1 := hab i (mem_gal_sqrtField_iff₃.1 (iC hi))
    rw [mem_gal_sqrtField_iff₃.1 (iA hi)] at h1
    exact mul_left_cancel₀ (ne a hl1) h1)
  haveI := hQ.1
  have := CharactersWithLocalConditions.nf (⊥ : Fld)
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob (⊥ : Fld) Q
  have dl : ∀ q : ℚ, Ine Q ≤ Gal (sqrtF q) → φ (ArtinGalois.Data.sq q) = ArtinGalois.Data.sq q →
      ∀ h ∈ DecompositionGroupAt Q, h (ArtinGalois.Data.sq q) = ArtinGalois.Data.sq q := fun q hI e h hh => by
    have fd : FiniteDimensional ℚ (sqrtF q) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    exact mem_gal_sqrtField_iff₃.1 (AutomorphyLiftingStatement.dec_le fd hQ.1 hI hφ (mem_gal_sqrtField_iff₃.2 e) hh)
  have mv : φ (ArtinGalois.Data.sq (a * b)) = -ArtinGalois.Data.sq (a * b) := (apply_sqrt_eq_or_eq_neg₂ _ φ).resolve_left fun e => by
    obtain ⟨σ, -, -, hσ⟩ := ArtinGaloisProofs.b1_i3inf.exists_galois_fix_sqrt_neg_sqrt_mul d2
    obtain ⟨d, hd, hx⟩ := d3.inert.2 Q hQ.1 hQ.2 σ
    have h1 := hx _ (IntermediateField.mem_adjoin_simple_self ℚ _)
    rw [dl _ iC e d hd, hσ] at h1
    exact ne (a * b) (mul_ne_zero hl1 hl2) (neg_eq_self.1 h1.symm)
  rcases apply_sqrt_eq_or_eq_neg₂ a φ with e | e
  · exact dl a iA e g hg
  · have e' : φ (ArtinGalois.Data.sq b) = ArtinGalois.Data.sq b := (apply_sqrt_eq_or_eq_neg₂ b φ).resolve_right fun e' => by
      refine ne (a * b) (mul_ne_zero hl1 hl2) (neg_eq_self.1 ?_)
      rw [← mv]
      rcases hs with z | z <;> rw [z] <;> simp [e, e']
    have h1 := hab g gs
    rw [dl b iB e' g hg] at h1
    exact mul_right_cancel₀ (ne b hl2) h1

variable {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}

theorem plusField_le_extensionField (d7 : I7 d6) : d2.kp ≤ d7.kk := (d7.st2.1.1.trans le_sup_left).trans le_sup_right

theorem mem_gal_compositum_of_mem_decomposition (d7 : I7 d6) {Q : Ideal Zb} (hQ : Over p Q) {g : AbsGaloisRat} (hd : g ∈ DecompositionGroupAt Q) (hk : g ∈ Gal d7.kk) :
    g ∈ Gal d7.frakKCompositumM := by
  have hp : g ∈ Gal d2.kp := gal_le (plusField_le_extensionField d7) hk
  refine gal_sup.2 ⟨hk, (d6.hM g).2 ⟨hp, ?_⟩⟩
  obtain ⟨m, hm⟩ := d6.triv p (Or.inr rfl) Q hQ
  rw [hm g ⟨hd, hp⟩, omega_one d3 hQ hd (gal_sup.1 hk).1, Int.cast_one, one_mul, sub_self]

theorem j_on_E (d3 : I3 p d1 d2) {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P) (h : LieOverSamePlace d2.E P d3.P) :
    ∀ x ∈ d2.E, j x = d3.j x := by
  have C := ctx p
  haveI := (ind_max C d3.hP).1
  haveI := (ind_max C hj).1
  haveI : FiniteDimensional ℚ d2.E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨g, hg, e⟩ := trans_F d2.E d3.P P h.symm
  have h0 : Ind (j.comp (g : Qb →+* Qb)) d3.P := by
    have h1 := ind_comp hj g
    rwa [e, inv_smul_smul] at h1
  obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal (ind_max C d3.hP).1 h0 d3.hP
  intro x hx
  have hd : res (j.comp (g : Qb →+* Qb)) γ ∈ DecompositionGroupAt d3.P := (C.tr.range d3.P _ h0).le ⟨γ, rfl⟩
  have fx : res (j.comp (g : Qb →+* Qb)) γ x = x := by
    simpa using d3.split d3.P (ind_max C d3.hP).1 (ind_max C d3.hP).2 _ hd 1 x (le_sup_left (b := sqrtF _) hx)
  rw [← hγ x, ← res_spec', fx]
  simp [gal_iff.1 hg x hx]

end ArtinGaloisProofs.InducedRepresentationBreaks
