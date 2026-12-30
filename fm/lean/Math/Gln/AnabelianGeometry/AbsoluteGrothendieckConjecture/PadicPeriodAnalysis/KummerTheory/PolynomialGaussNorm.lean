import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open MvPolynomial

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] {g : ℕ} (rh : Fin g → ℝ)

def gaussTermPoly (f : MvPolynomial (Fin g) F) (t : Fin g →₀ ℕ) : ℝ :=
  ‖coeff t f‖ * t.prod (fun i n => rh i ^ n)

lemma polyGaussNorm_eq (f : MvPolynomial (Fin g) F) :
    polyGaussNorm rh f = ⨆ t, gaussTermPoly rh f t := by
  simp only [polyGaussNorm, AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm, MvPowerSeries.gaussNorm, gaussTermPoly,
    MvPolynomial.coeff_coe]

variable {rh}

lemma gaussTermPoly_nonneg (hrh : ∀ i, 0 < rh i) (f : MvPolynomial (Fin g) F) (t : Fin g →₀ ℕ) :
    0 ≤ gaussTermPoly rh f t := by
  unfold gaussTermPoly
  refine mul_nonneg (norm_nonneg _) ?_
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hrh i).le _

lemma gaussTermPoly_of_not_mem (f : MvPolynomial (Fin g) F) {t : Fin g →₀ ℕ} (ht : t ∉ f.support) :
    gaussTermPoly rh f t = 0 := by
  unfold gaussTermPoly
  rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp ht]; simp

lemma gaussTermPoly_bdd (hrh : ∀ i, 0 < rh i) (f : MvPolynomial (Fin g) F) :
    BddAbove (Set.range (gaussTermPoly rh f)) := by
  refine ⟨∑ s ∈ f.support, gaussTermPoly rh f s, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ∈ f.support
  · exact Finset.single_le_sum (fun s _ => gaussTermPoly_nonneg hrh f s) ht
  · rw [gaussTermPoly_of_not_mem f ht]
    exact Finset.sum_nonneg fun s _ => gaussTermPoly_nonneg hrh f s

lemma gaussTermPoly_le (hrh : ∀ i, 0 < rh i) (f : MvPolynomial (Fin g) F) (t : Fin g →₀ ℕ) :
    gaussTermPoly rh f t ≤ polyGaussNorm rh f := by
  rw [polyGaussNorm_eq]; exact le_ciSup (gaussTermPoly_bdd hrh f) t

lemma polyGaussNorm_le (f : MvPolynomial (Fin g) F) {C : ℝ} (h : ∀ t, gaussTermPoly rh f t ≤ C) :
    polyGaussNorm rh f ≤ C := by
  rw [polyGaussNorm_eq]; exact ciSup_le h

lemma polyGaussNorm_C₂ (hrh : ∀ i, 0 < rh i) (a : F) :
    polyGaussNorm rh (C a : MvPolynomial (Fin g) F) = ‖a‖ := by
  apply le_antisymm
  · apply polyGaussNorm_le
    intro t
    unfold gaussTermPoly
    rw [CompatibilityTheory.MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  · have := gaussTermPoly_le hrh (C a : MvPolynomial (Fin g) F) 0
    unfold gaussTermPoly at this
    simpa using this

lemma prod_add_single (t : Fin g →₀ ℕ) (i : Fin g) :
    (t + Finsupp.single i 1).prod (fun j n => rh j ^ n) = t.prod (fun j n => rh j ^ n) * rh i := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  rw [Finsupp.prod_single_index] <;> simp

lemma gauss_pderiv_le (hrh : ∀ i, 0 < rh i) (hnat : ∀ n : ℕ, ‖(n : F)‖ ≤ 1)
    (f : MvPolynomial (Fin g) F) (i : Fin g) :
    rh i * polyGaussNorm rh (pderiv i f) ≤ polyGaussNorm rh f := by
  rw [mul_comm, ← le_div_iff₀ (hrh i)]
  apply polyGaussNorm_le
  intro m
  rw [le_div_iff₀ (hrh i)]
  unfold gaussTermPoly
  rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, norm_mul]
  have h1 : ‖((m i : F) + 1)‖ ≤ 1 := by
    have := hnat (m i + 1); push_cast at this; exact this
  have h2 := gaussTermPoly_le hrh f (m + Finsupp.single i 1)
  unfold gaussTermPoly at h2
  rw [prod_add_single] at h2
  have hp0 : 0 ≤ m.prod (fun j n => rh j ^ n) :=
    Finset.prod_nonneg fun j _ => pow_nonneg (hrh j).le _
  calc ‖coeff (m + Finsupp.single i 1) f‖ * ‖((m i : F) + 1)‖ * m.prod (fun j n => rh j ^ n) * rh i
      ≤ ‖coeff (m + Finsupp.single i 1) f‖ * 1 * m.prod (fun j n => rh j ^ n) * rh i := by
        gcongr
        exact (hrh i).le
    _ = ‖coeff (m + Finsupp.single i 1) f‖ * (m.prod (fun j n => rh j ^ n) * rh i) := by ring
    _ ≤ polyGaussNorm rh f := h2

lemma gaussTermPoly_le_pderiv (hrh : ∀ i, 0 < rh i) (f : MvPolynomial (Fin g) F)
    (I : Fin g →₀ ℕ) (i : Fin g) (hI : I i = 1) :
    gaussTermPoly rh f I ≤ rh i * polyGaussNorm rh (pderiv i f) := by
  set m := I - Finsupp.single i 1 with hm
  have hle : Finsupp.single i 1 ≤ I := Finsupp.single_le_iff.mpr (by omega)
  have hI' : m + Finsupp.single i 1 = I := tsub_add_cancel_of_le hle
  have hmi : m i = 0 := by
    rw [hm, Finsupp.tsub_apply, Finsupp.single_eq_same, hI]
  have h2 := gaussTermPoly_le hrh (pderiv i f) m
  unfold gaussTermPoly at h2 ⊢
  rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, hI', hmi] at h2
  simp only [Nat.cast_zero, zero_add, mul_one] at h2
  rw [← hI', prod_add_single, hI']
  calc ‖coeff I f‖ * (m.prod (fun j n => rh j ^ n) * rh i)
      = rh i * (‖coeff I f‖ * m.prod (fun j n => rh j ^ n)) := by ring
    _ ≤ rh i * polyGaussNorm rh (pderiv i f) := mul_le_mul_of_nonneg_left h2 (hrh i).le

lemma exists_polyGaussNorm_le_mul_pderiv (hrh : ∀ i, 0 < rh i) (f : MvPolynomial (Fin g) F) (hf : isMultiaffineNoConst f)
    (hf0 : f ≠ 0) : ∃ i, polyGaussNorm rh f ≤ rh i * polyGaussNorm rh (pderiv i f) := by
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hf0 (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image f.support (gaussTermPoly rh f) hne
  have hle : polyGaussNorm rh f ≤ gaussTermPoly rh f I := by
    apply polyGaussNorm_le
    intro t
    by_cases ht : t ∈ f.support
    · exact hmax t ht
    · rw [gaussTermPoly_of_not_mem f ht]; exact gaussTermPoly_nonneg hrh f I
  have hI0 : I ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hI) hf.2
  obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
    by_contra h
    push Not at h
    exact hI0 (Finsupp.ext h)
  have hi1 : I i = 1 := by have := hf.1 I hI i; omega
  exact ⟨i, hle.trans (gaussTermPoly_le_pderiv hrh f I i hi1)⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
