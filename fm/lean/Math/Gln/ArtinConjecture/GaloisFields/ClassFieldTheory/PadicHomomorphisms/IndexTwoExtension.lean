import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.PadicRank
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.BaseFieldProperties

set_option autoImplicit false

open DworkFamily.St (Fld AbsGaloisRat Gal Qb)
open ArtinGalois.Data (sqrtF)

noncomputable section
namespace ArtinGaloisProofs.IndexTwoHomExtension

open scoped Classical

lemma isOpen_gal_sqrtField (a : ℚ) : IsOpen (Gal (sqrtF a) : Set AbsGaloisRat) :=
  IntermediateField.fixingSubgroup_isOpen (sqrtF a)

lemma sqrt_fixed_or_negated (g : AbsGaloisRat) (a : ℚ) :
    g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, ArtinGaloisProofs.DihedralCharacterConstruction.sq_sq]
  exact g.commutes a

lemma sq_ne {a : ℚ} (ha : a < 0) : ArtinGalois.Data.sq a ≠ -ArtinGalois.Data.sq a := by
  intro h
  have h0 : ArtinGalois.Data.sq a = 0 := by linear_combination h / 2
  have := ArtinGaloisProofs.DihedralCharacterConstruction.sq_sq a
  rw [h0, zero_pow two_ne_zero] at this
  exact ha.ne ((algebraMap ℚ Qb).injective (by rw [← this, map_zero]))

lemma not_mem {g : AbsGaloisRat} {a : ℚ} (ha : a < 0) :
    g ∉ Gal (sqrtF a) ↔ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  rw [ArtinGaloisProofs.DihedralCharacterConstruction.mem_Gal_sqrtF]
  exact ⟨fun h => (sqrt_fixed_or_negated g a).resolve_left h, fun h e => sq_ne ha (e.symm.trans h)⟩

lemma cc_out {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} (ha : a < 0) : c ∉ Gal (sqrtF a) :=
  (not_mem ha).2 ((ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq hc).2 ha)

lemma mul_out {g g' : AbsGaloisRat} {a : ℚ} (ha : a < 0) (h : g ∉ Gal (sqrtF a)) (h' : g' ∉ Gal (sqrtF a)) :
    g * g' ∈ Gal (sqrtF a) := by
  rw [ArtinGaloisProofs.DihedralCharacterConstruction.mem_Gal_sqrtF]
  show g (g' _) = _
  rw [(not_mem ha).1 h', map_neg, (not_mem ha).1 h, neg_neg]

lemma extend (p : ℕ) [Fact p.Prime] {a : ℚ} (ha : a < 0) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c)
    (m : AbsGaloisRat → ℚ_[p]) (hadd : ∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), m (x * y) = m x + m y)
    (hcont : ContinuousOn m (Gal (sqrtF a) : Set AbsGaloisRat))
    (hinv : ∀ x ∈ Gal (sqrtF a), m (c * x * c⁻¹) = m x) :
    ∃ M : AbsGaloisRat → ℚ_[p], (∀ x y, M (x * y) = M x + M y) ∧ Continuous M ∧
      ∀ x ∈ Gal (sqrtF a), M x = m x := by
  set H := Gal (sqrtF a) with hH
  have hcH : c ∉ H := cc_out hc ha
  have hcc : c * c = 1 := ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq_cc hc
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_left hcc
  have hconj : ∀ x ∈ H, c * x * c⁻¹ ∈ H := fun x hx => by
    rw [hci]
    exact mul_out ha (fun h => hcH (by simpa using H.mul_mem h (inv_mem hx))) hcH
  have hout : ∀ g, g ∉ H → g * c ∈ H := fun g hg => mul_out ha hg hcH
  refine ⟨fun g => if g ∈ H then m g else m (g * c), fun x y => ?_, ?_, fun x hx => if_pos hx⟩
  · show (if _ then _ else _) = (if _ then _ else _) + (if _ then _ else _)
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · rw [if_pos hx, if_pos hy, if_pos (H.mul_mem hx hy)]
      exact hadd x hx y hy
    · rw [if_pos hx, if_neg hy, if_neg (fun h => hy ((H.mul_mem_cancel_left hx).1 h)), mul_assoc]
      exact hadd x hx _ (hout y hy)
    · rw [if_neg hx, if_pos hy, if_neg (fun h => hx ((H.mul_mem_cancel_right hy).1 h)),
        show x * y * c = (x * c) * (c * y * c⁻¹) by rw [hci, ← mul_assoc, ← mul_assoc, mul_assoc x c c, hcc, mul_one],
        hadd _ (hout x hx) _ (hconj y hy), hinv y hy]
    · have e : c * y = c * (y * c) * c⁻¹ := by rw [hci, mul_assoc c (y * c), mul_assoc y c c, hcc, mul_one]
      rw [if_neg hx, if_neg hy, if_pos (mul_out ha hx hy),
        show x * y = (x * c) * (c * y) by rw [← mul_assoc, mul_assoc x c c, hcc, mul_one],
        hadd _ (hout x hx) _ (mul_out ha hcH hy), e, hinv _ (hout y hy)]
  · have ho : IsOpen (H : Set AbsGaloisRat) := isOpen_gal_sqrtField a
    have hcl : IsClosed (H : Set AbsGaloisRat) := H.isClosed_of_isOpen ho
    rw [continuous_iff_continuousAt]
    intro g
    by_cases hg : g ∈ H
    · refine (hcont.continuousAt (ho.mem_nhds hg)).congr ?_
      filter_upwards [ho.mem_nhds hg] with x hx
      exact (if_pos hx).symm
    · have h1 : ContinuousAt (fun x => m (x * c)) g :=
        ContinuousAt.comp' (g := m) (hcont.continuousAt (ho.mem_nhds (hout g hg)))
          (continuous_id.mul continuous_const).continuousAt
      refine h1.congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hg] with x hx
      exact (if_neg hx).symm

end ArtinGaloisProofs.IndexTwoHomExtension

open ArtinGaloisProofs.IndexTwoHomExtension in
theorem ArtinGalois.BNodes21.nonInvariantOfIndependent_holds : ArtinGalois.BNodes21.NonInvariantOfIndependent := by
  unfold ArtinGalois.BNodes21.NonInvariantOfIndependent
  intro hone htwo p _ a ha hsq
  obtain ⟨m1, m2, a1, a2, c1, c2, hind⟩ := htwo p a ha hsq
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.TotallyComplexNonCM.exists_cc (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb)).toRingHom
  by_contra hn
  push Not at hn
  have i1 : ∀ x ∈ Gal (sqrtF a), m1 (c * x * c⁻¹) = m1 x := fun x hx => hn m1 c x a1 c1 hc hx
  have i2 : ∀ x ∈ Gal (sqrtF a), m2 (c * x * c⁻¹) = m2 x := fun x hx => hn m2 c x a2 c2 hc hx
  obtain ⟨M1, A1, C1, E1⟩ := extend p ha hc m1 a1 c1 i1
  obtain ⟨M2, A2, C2, E2⟩ := extend p ha hc m2 a2 c2 i2
  obtain ⟨r1, r2, hr, h⟩ := hone p M1 M2 A1 A2 C1 C2
  obtain ⟨z1, z2⟩ := hind r1 r2 fun g hg => by rw [← E1 g hg, ← E2 g hg]; exact h g
  rcases hr with hr | hr
  · exact hr z1
  · exact hr z2
