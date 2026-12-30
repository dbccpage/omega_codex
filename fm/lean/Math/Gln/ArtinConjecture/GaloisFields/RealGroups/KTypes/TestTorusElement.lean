import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypes.CompactAtInfinity
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.KTypeCochainVanishing
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.PositiveRootIndex
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem prod_zpow_sum {α : Type} (s : Finset α) (t : ℂ) (ht : t ≠ 0) (n : α → ℤ) :
    ∏ m ∈ s, t ^ n m = t ^ (∑ m ∈ s, n m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ht]

def dd (ι0 : D.K →+* ℂ) (a0 : Fin D.N) (t : ℂ) : (D.K →+* ℂ) → Fin D.N → ℂ :=
  fun ι a => if (ι = ι0 ∨ ι = cj D ι0) ∧ a = a0 then t else 1

theorem testDiagonal_ne_zero (ι0 : D.K →+* ℂ) (a0 : Fin D.N) (t : ℂ) (ht : t ≠ 0) (ι : D.K →+* ℂ) (a : Fin D.N) :
    dd D ι0 a0 t ι a ≠ 0 := by
  unfold dd; split_ifs <;> simp [ht]

theorem testDiagonal_conjEmbedding (ι0 : D.K →+* ℂ) (a0 : Fin D.N) (t : ℂ) (ι : D.K →+* ℂ) :
    dd D ι0 a0 t (cj D ι) = dd D ι0 a0 t ι := by
  funext a
  unfold dd
  have : (cj D ι = ι0 ∨ cj D ι = cj D ι0) ↔ (ι = ι0 ∨ ι = cj D ι0) := by
    constructor
    · rintro (h | h)
      · right; rw [← h, conjEmbedding_conjEmbedding₄]
      · left; rw [← conjEmbedding_conjEmbedding₄ D ι, h, conjEmbedding_conjEmbedding₄]
    · rintro (h | h)
      · right; rw [h]
      · left; rw [h, conjEmbedding_conjEmbedding₄]
  simp only [this]

def testTorusElement (ι0 : D.K →+* ℂ) (a0 : Fin D.N) (t : ℂ) (ht : t ≠ 0) : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι =>
  ⟨Matrix.diagonal (dd D ι0 a0 t ι), Matrix.diagonal (fun a => (dd D ι0 a0 t ι a)⁻¹),
    by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; rw [mul_inv_cancel₀ (testDiagonal_ne_zero D ι0 a0 t ht ι _)],
    by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; rw [inv_mul_cancel₀ (testDiagonal_ne_zero D ι0 a0 t ht ι _)]⟩

theorem inCompactTorus_kT (ι0 : D.K →+* ℂ) (a0 : Fin D.N) (t : ℂ) (ht : ‖t‖ = 1) :
    InCompactTorus D (testTorusElement D ι0 a0 t (by intro h; simp [h] at ht)) := by
  refine ⟨fun ι => ⟨?_, ?_⟩, fun ι a b hab => ?_⟩
  · apply Units.ext
    show Matrix.diagonal (dd D ι0 a0 t (cj D ι)) = Matrix.diagonal (dd D ι0 a0 t ι)
    rw [testDiagonal_conjEmbedding]
  · rw [Matrix.mem_unitaryGroup_iff]
    show Matrix.diagonal (dd D ι0 a0 t ι) * star (Matrix.diagonal (dd D ι0 a0 t ι)) = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have htt : t * (starRingEnd ℂ) t = 1 := by
      have h1 := Complex.mul_conj t
      rw [Complex.normSq_eq_norm_sq, ht] at h1
      simpa using h1
    have : (fun i => dd D ι0 a0 t ι i * star (dd D ι0 a0 t ι) i) = fun _ => (1 : ℂ) := by
      funext a
      simp only [Pi.star_apply, dd]
      split_ifs
      · exact htt
      · simp
    rw [this]
    exact Matrix.diagonal_one
  · show Matrix.diagonal (dd D ι0 a0 t ι) a b = 0
    exact Matrix.diagonal_apply_ne _ hab

theorem compactTorusCharacter_kT (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a0 : Fin D.N) (t : ℂ) (ht : t ≠ 0)
    (e : (D.K →+* ℂ) → Fin D.N → ℤ) : CompactTorusCharacter D j e (testTorusElement D ι0 a0 t ht) = t ^ (e ι0 a0) := by
  unfold CompactTorusCharacter
  have hd : ∀ ι a, ((testTorusElement D ι0 a0 t ht ι : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a a = dd D ι0 a0 t ι a :=
    fun ι a => Matrix.diagonal_apply_eq _ _
  simp only [hd]
  rw [Finset.prod_eq_single ι0]
  · rw [Finset.prod_eq_single a0]
    · simp [dd]
    · intro a _ ha; simp [dd, ha]
    · intro h; exact absurd (Finset.mem_univ a0) h
  · intro ι hι hne
    have hp : Phi D j ι := (Finset.mem_filter.1 hι).2
    have hc : ι ≠ cj D ι0 := fun e => not_phi_conjEmbedding_of_phi D j h0 (e ▸ hp)
    apply Finset.prod_eq_one
    intro a _
    simp [dd, hne, hc]
  · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩) h

theorem ad_testTorus_weightVector (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a0 : Fin D.N) (t : ℂ) (ht : t ≠ 0) (p : WeightBasisIndex₂ D j) :
    ad D (testTorusElement D ι0 a0 t ht) (pv D j p) = CompactTorusCharacter D j (rootWeightOfIndex D j p) (testTorusElement D ι0 a0 t ht) • pv D j p := by
  have hr : dd D ι0 a0 t p.1.1 p.2.1 * (dd D ι0 a0 t p.1.1 p.2.2)⁻¹ = t ^ (rootWeightOfIndex D j p ι0 a0) := by
    unfold rootWeightOfIndex dd
    by_cases h1 : ι0 = p.1.1
    · rw [← h1]
      simp only [true_or, true_and, if_true]
      by_cases hA : p.2.1 = a0
      · by_cases hB : p.2.2 = a0
        · simp [hA, hB, ht]
        · simp [hA, hB, Ne.symm hB]
      · by_cases hB : p.2.2 = a0
        · simp [hA, hB, Ne.symm hA]
        · simp [hA, hB, Ne.symm hA, Ne.symm hB]
    · have hc : p.1.1 ≠ cj D ι0 := fun e => not_phi_conjEmbedding_of_phi D j h0 (e ▸ p.1.2)
      simp [h1, Ne.symm h1, hc]
  rw [compactTorusCharacter_kT D j ι0 h0 a0 t ht, ← hr]
  funext ι
  ext a b
  show (Matrix.diagonal (dd D ι0 a0 t ι) * pv D j p ι * Matrix.diagonal (fun a => (dd D ι0 a0 t ι a)⁻¹)) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  unfold pv
  split_ifs with hι hι2
  · rw [hι]
    by_cases hab : p.2.1 = a ∧ p.2.2 = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · simp [hab]
  · rw [hι2, testDiagonal_conjEmbedding]
    by_cases hab : p.2.1 = a ∧ p.2.2 = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · simp [hab]
  · simp

theorem t_choice (n : ℤ) (hn : n ≠ 0) : ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ m : ℤ, t ^ (m + n) ≠ t ^ m := by
  refine ⟨Complex.exp ((Real.pi / n : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, fun m h => ?_⟩
  have ht : Complex.exp ((Real.pi / n : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hn' : Complex.exp ((Real.pi / n : ℝ) * Complex.I) ^ n = -1 := by
    rw [← Complex.exp_int_mul]
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℂ) * (((Real.pi / n : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; field_simp
    rw [e, Complex.exp_pi_mul_I]
  rw [zpow_add₀ ht, hn'] at h
  have hm : Complex.exp ((Real.pi / n : ℝ) * Complex.I) ^ m ≠ 0 := zpow_ne_zero _ ht
  apply hm
  linear_combination (-1 / 2 : ℂ) * h

end ArtinGaloisProofs.KTypeCochainVanishing
