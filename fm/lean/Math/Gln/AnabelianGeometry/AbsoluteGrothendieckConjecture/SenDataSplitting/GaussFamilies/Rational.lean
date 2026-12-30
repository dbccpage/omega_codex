import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.GaussElementClosure
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {σ : Type}

section KP
variable (K : Subfield CC)

theorem gaussFamilies_lemma3 {a b : MvPolynomial σ CC} (ha : hasCoeffsInSubfield K a) (hb : hasCoeffsInSubfield K b) : hasCoeffsInSubfield K (a + b) :=
  fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_add]; exact add_mem (ha m) (hb m)

theorem gaussFamilies_lemma5 {a : MvPolynomial σ CC} (ha : hasCoeffsInSubfield K a) : hasCoeffsInSubfield K (-a) :=
  fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_neg]; exact neg_mem (ha m)

theorem gaussFamilies_lemma4 {a b : MvPolynomial σ CC} (ha : hasCoeffsInSubfield K a) (hb : hasCoeffsInSubfield K b) : hasCoeffsInSubfield K (a * b) :=
  fun m => by
    classical
    rw [CompatibilityTheory.MvPolynomial.coeff_mul]; exact sum_mem fun x _ => mul_mem (ha _) (hb _)

theorem gaussFamilies_lemma1 {k : CC} (hk : k ∈ K) : hasCoeffsInSubfield K (MvPolynomial.C k : MvPolynomial σ CC) := fun m => by
  classical
  rw [CompatibilityTheory.MvPolynomial.coeff_C]; split_ifs
  · exact hk
  · exact zero_mem K

theorem gaussFamilies_lemma2 (i : σ) : hasCoeffsInSubfield K (MvPolynomial.X i : MvPolynomial σ CC) := fun m => by
  classical
  rw [CompatibilityTheory.MvPolynomial.coeff_X']; split_ifs
  · exact one_mem K
  · exact zero_mem K

theorem gaussFamilies_lemma7 : hasCoeffsInSubfield K (0 : MvPolynomial σ CC) := fun m => by simp

theorem gaussFamilies_lemma6 : hasCoeffsInSubfield K (1 : MvPolynomial σ CC) := by
  simpa using gaussFamilies_lemma1 (σ := σ) K (one_mem K)

end KP

def gh_Rat (K : Subfield CC) (s : σ → CC) : Subfield CC where
  carrier := {x | ∃ a d : MvPolynomial σ CC, hasCoeffsInSubfield K a ∧ hasCoeffsInSubfield K d ∧ MvPolynomial.eval s d ≠ 0 ∧
    x * MvPolynomial.eval s d = MvPolynomial.eval s a}
  mul_mem' := by
    rintro x y ⟨a, d, ha, hd, hd0, hx⟩ ⟨b, e, hb, he, he0, hy⟩
    refine ⟨a * b, d * e, gaussFamilies_lemma4 K ha hb, gaussFamilies_lemma4 K hd he, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hd0 he0
    · rw [map_mul, map_mul, ← hx, ← hy]; ring
  one_mem' := ⟨1, 1, gaussFamilies_lemma6 K, gaussFamilies_lemma6 K, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, d, ha, hd, hd0, hx⟩ ⟨b, e, hb, he, he0, hy⟩
    refine ⟨a * e + b * d, d * e, gaussFamilies_lemma3 K (gaussFamilies_lemma4 K ha he) (gaussFamilies_lemma4 K hb hd),
      gaussFamilies_lemma4 K hd he, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hd0 he0
    · rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]; ring
  zero_mem' := ⟨0, 1, gaussFamilies_lemma7 K, gaussFamilies_lemma6 K, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨a, d, ha, hd, hd0, hx⟩
    exact ⟨-a, d, gaussFamilies_lemma5 K ha, hd, hd0, by rw [map_neg, ← hx]; ring⟩
  inv_mem' := by
    rintro x ⟨a, d, ha, hd, hd0, hx⟩
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, 1, gaussFamilies_lemma7 K, gaussFamilies_lemma6 K, by simp, by simp⟩
    · have ha0 : MvPolynomial.eval s a ≠ 0 := by rw [← hx]; exact mul_ne_zero hx0 hd0
      refine ⟨d, a, hd, ha, ha0, ?_⟩
      rw [← hx]; field_simp

theorem gh_closure_le_Rat (K : Subfield CC) (s : σ → CC) :
    Subfield.closure ((K : Set CC) ∪ Set.range s) ≤ gh_Rat K s := by
  rw [Subfield.closure_le]
  rintro x (hx | ⟨i, rfl⟩)
  · exact ⟨MvPolynomial.C x, 1, gaussFamilies_lemma1 K hx, gaussFamilies_lemma6 K, by simp, by simp⟩
  · exact ⟨MvPolynomial.X i, 1, gaussFamilies_lemma2 K i, gaussFamilies_lemma6 K, by simp, by simp⟩

theorem gh_common (K : Subfield CC) (s : σ → CC) (T : Finset CC) (hT : ∀ x ∈ T, x ∈ gh_Rat K s) :
    ∃ d : MvPolynomial σ CC, hasCoeffsInSubfield K d ∧ MvPolynomial.eval s d ≠ 0 ∧
      ∀ x ∈ T, ∃ a : MvPolynomial σ CC, hasCoeffsInSubfield K a ∧ x * MvPolynomial.eval s d = MvPolynomial.eval s a := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, gaussFamilies_lemma6 K, by simp, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert y T hy ih =>
    obtain ⟨d, hd, hd0, hT'⟩ := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
    obtain ⟨b, e, hb, he, he0, hye⟩ := hT y (Finset.mem_insert_self y T)
    refine ⟨d * e, gaussFamilies_lemma4 K hd he, by rw [map_mul]; exact mul_ne_zero hd0 he0, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨b * d, gaussFamilies_lemma4 K hb hd, by rw [map_mul, map_mul, ← hye]; ring⟩
    · obtain ⟨a, ha, hxa⟩ := hT' x hx
      exact ⟨a * e, gaussFamilies_lemma4 K ha he, by rw [map_mul, map_mul, ← hxa]; ring⟩

end AbsoluteGrothendieck.W71.GaussFamilies
