import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData

set_option autoImplicit false
open scoped Classical
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.InvolutionExistence

lemma exists_cc (φ : Qb →+* ℂ) : ∃ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast φ q).symm
  exact ⟨AlgEquiv.restrictNormal (Complex.conjAe.restrictScalars ℚ) Qb, φ,
    fun z => AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb z⟩

lemma mem_Gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

lemma le_of_Gal {A B : Fld} (h : ∀ g, g ∈ Gal B → g ∈ Gal A) : A ≤ B := by
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup B]
  intro g
  exact mem_Gal.1 (h g.1 g.2) x hx

lemma mem_sup {A B : Fld} {g : AbsGaloisRat} (ha : g ∈ Gal A) (hb : g ∈ Gal B) : g ∈ Gal (A ⊔ B) := by
  show g ∈ (A ⊔ B).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  exact ⟨ha, hb⟩

lemma sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)


lemma mem_gal_sqrtField_of_fixes {a : ℚ} {g : AbsGaloisRat} (h : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a) : g ∈ Gal (sqrtF a) := by
  rw [mem_Gal]
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap q => exact g.commutes q
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

lemma cc_sq {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} (ha : 0 ≤ a) : c ∈ Gal (sqrtF a) := by
  apply mem_gal_sqrtField_of_fixes
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  have h2 : φ (ArtinGalois.Data.sq a) ^ 2 = ((Real.sqrt (a : ℝ) : ℝ) : ℂ) ^ 2 := by
    rw [← map_pow, sq_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast ha)]
    simp
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h2 with h | h <;> simp [h]

lemma agree_sup {A B : Fld} {g h : AbsGaloisRat} (ha : ∀ x ∈ A, g x = h x) (hb : ∀ x ∈ B, g x = h x) :
    ∀ x ∈ A ⊔ B, g x = h x := by
  have h1 : ∀ C : Fld, (∀ x ∈ C, g x = h x) → h⁻¹ * g ∈ Gal C := fun C hC => mem_Gal.2 fun x hx => by
    show h.symm (g x) = x
    rw [hC x hx, AlgEquiv.symm_apply_apply]
  intro x hx
  have := mem_Gal.1 (mem_sup (h1 A ha) (h1 B hb)) x hx
  exact h.symm_apply_eq.1 this

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  (d6 : I6 d5)

lemma field_le_overfield_dihedral : d6.M ≤ d6.Mt :=
  le_of_Gal fun g hg => (d6.hM g).2 ⟨((d6.hMt g).1 hg).1, ((d6.hMt g).1 hg).2.1⟩

lemma sqrt_mem_overfield_dihedral : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d6.Mt := by
  refine le_of_Gal (A := sqrtF (d2.l1 : ℚ)) (fun g hg => mem_gal_sqrtField_of_fixes ?_)
    (IntermediateField.subset_adjoin ℚ _ rfl)
  have hw : quad (d2.l1 : ℚ) g = 1 := ((d6.hMt g).1 hg).2.2
  unfold quad at hw
  split_ifs at hw with h
  exact h

end ArtinGaloisProofs.InvolutionExistence

namespace ArtinGalois.AutomorphyLiftingGlobalData

open ArtinGaloisProofs.InvolutionExistence in
theorem conjugationExistsOfOnto_holds : ArtinGalois.AutomorphyLiftingGlobalData.ConjugationExistsOfOnto := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.ConjugationExistsOfOnto
  intro H p _ d1 d2 d3 d4 d5 d6 d7 d8 d9
  obtain ⟨c', hc'⟩ := exists_cc ((d3.ι.toRingHom).comp d3.j)
  have hkp : c' ∈ Gal d2.kp := mem_sup (cc_sq hc' (by positivity)) (cc_sq hc' (by positivity))
  obtain ⟨σ, hσ, hσc, hσω⟩ := d6.onto 0 (-1) (Or.inr rfl)
  obtain ⟨g, hgF, hgL, hgk, hgcyc, hgMt⟩ :=
    H p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) c' c' hkp σ hσ
  have hσM : σ ∈ Gal d6.M := (d6.hM σ).2 ⟨hσ, hσc⟩
  have hgM : g ∈ Gal d6.M := mem_Gal.2 fun x hx =>
    (hgMt x (field_le_overfield_dihedral d6 hx)).trans (mem_Gal.1 hσM x hx)
  have hgL' : g ∈ Gal d1.L := mem_Gal.2 fun x hx => hgL x hx
  refine ⟨g, hgF, mem_Gal.1 (mem_sup (mem_sup hgL' hgF) hgM), ⟨c', hc', agree_sup hgk hgcyc⟩, ?_⟩
  rw [← hσω]
  show quad _ g = quad _ σ
  unfold quad
  rw [hgMt _ (sqrt_mem_overfield_dihedral d6)]

end ArtinGalois.AutomorphyLiftingGlobalData
