import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem exists_det_ne_zero_zero_one_columns (M : Matrix (Fin k) (Fin k) K) (hM : M.det ≠ 0) (S : Finset (Fin k)) :
    ∃ A : Matrix (Fin k) (Fin k) K, A.det ≠ 0 ∧ ∀ r c, (c ∉ S → A r c = M r c) ∧ (c ∈ S → A r c = 0 ∨ A r c = 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨M, hM, fun r c => ⟨fun _ => rfl, fun h => absurd h (by simp)⟩⟩
  | insert c S hc ih =>
    obtain ⟨A, hA, h⟩ := ih
    have : ∃ r, (A.updateCol c (Pi.single r 1)).det ≠ 0 := by
      by_contra! H
      apply hA
      have e : A.cramer (fun i => A i c) c = A.det := by rw [Matrix.cramer_apply, Matrix.updateCol_eq_self]
      rw [← e, pi_eq_sum_univ' (fun i => A i c), map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_smul, Pi.smul_apply, Matrix.cramer_apply, H r, smul_zero]
    obtain ⟨r, hr⟩ := this
    refine ⟨_, hr, fun a b => ?_⟩
    rw [Matrix.updateCol_apply, Finset.mem_insert]
    by_cases e : b = c
    · rw [if_pos e, Pi.single_apply]
      exact ⟨fun q => absurd (Or.inl e) q, fun _ => by split_ifs <;> simp⟩
    · rw [if_neg e]
      exact ⟨fun q => (h a b).1 fun s => q (Or.inr s), fun q => (h a b).2 (q.resolve_left e)⟩

theorem valuation_det_le_pow {V : P ka K} {a} {M : Matrix (Fin k) (Fin k) K} (h : ∀ i j, V.1.valuation (M i j) ≤ a) :
    V.1.valuation M.det ≤ a ^ k := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  have : V.1.valuation (∏ i, M (σ i) i) ≤ a ^ k := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ _ a fun i _ => h (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, Valuation.map_neg]

theorem prod_zpow_eq_zpow_sum₅ {G : Type*} [CommGroupWithZero G] {x : G} (hx : x ≠ 0) (f : Fin k → ℤ) (S : Finset (Fin k)) :
    ∏ i ∈ S, x ^ f i = x ^ ∑ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih => rw [Finset.prod_insert hc, Finset.sum_insert hc, zpow_add₀ hx, ih]

theorem reductionTheory_one_holds : T1 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr g hg
  have := fr.1
  have hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  obtain ⟨E, E0, -, hE⟩ := exists_divisor_bounding_entries hB hg
  refine ⟨(k • E).deg, fun γ D j hT => ?_⟩
  obtain ⟨A, hA, h⟩ := exists_det_ne_zero_zero_one_columns γ⁻¹.val γ⁻¹.det_ne_zero (Finset.univ.filter fun c => ¬ (c : ℕ) < j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
  obtain ⟨F, hF⟩ := hB.2.2.2.2.1 _ hA
  have F0 := hB.2.2.2.2.2.1 _ F hA hF
  have key : ∀ V, 0 ≤ (k • E + F + ∑ i : Fin k, if (i : ℕ) < j then D i else 0) V := fun V => by
    obtain ⟨t, ht⟩ := hB.1 V
    obtain ⟨b, hb, up, dg⟩ := hT.2 V
    have t0 := B.Voc_unif_ne_zero V ht
    let b' : Matrix (Fin k) (Fin k) K := Matrix.of fun r c => if (c : ℕ) < j then b.val r c else if r = c then 1 else 0
    have tr : b'.BlockTriangular id := fun r c q => by
      have q' : c < r := q
      simp only [b', Matrix.of_apply, up r c q', if_neg q'.ne', ite_self]
    have e1 : γ⁻¹ * b = g V * (b⁻¹ * (cst γ * g : Fam ka K k) V)⁻¹ := by
      change _ = g V * (b⁻¹ * (γ * g V))⁻¹
      group
    have bd : ∀ r c, V.1.valuation ((A * b') r c) ≤ V.1.valuation t ^ (-E V) := fun r c => by
      by_cases q : (c : ℕ) < j
      · have : (A * b') r c = (γ⁻¹ * b).val r c := by
          rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [b', Matrix.of_apply, if_pos q]
          by_cases p : (l : ℕ) < j
          · rw [(h r l).1 p]
          · rw [up l c (by change (c : ℕ) < l; omega), mul_zero, mul_zero]
        rw [this, e1, Units.val_mul]
        simpa only [mul_one] using valuation_matrix_mul_le (hE V t ht).1 (valuation_entry_le_one_of_mem_Kx (inv_mem hb)) r c
      · have : (A * b') r c = A r c := by simp [Matrix.mul_apply, b', if_neg q]
        rw [this]
        have o := (strictAnti_valuation_zpow_of_isUnif ht).antitone (neg_nonpos.2 (E0 V : (0 : ℤ) ≤ E V))
        simp only [zpow_zero] at o
        rcases (h r c).2 q with p | p <;> rw [p]
        · simp
        · rwa [map_one]
    have d := valuation_det_le_pow bd
    have e2 : V.1.valuation b'.det = V.1.valuation t ^ ∑ i : Fin k, (if (i : ℕ) < j then D i else 0) V := by
      rw [Matrix.det_of_upperTriangular tr, map_prod, ← prod_zpow_eq_zpow_sum₅ t0]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases q : (i : ℕ) < j
      · simp only [b', Matrix.of_apply, if_pos q, dg i t ht]
      · simp [b', if_neg q]
    rw [Matrix.det_mul, map_mul, hF V t ht, e2, ← zpow_add₀ t0, ← zpow_natCast, ← zpow_mul] at d
    have d' := (strictAnti_valuation_zpow_of_isUnif ht).le_iff_ge.1 d
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul]
    linarith
  have n : 0 ≤ B.degHom ka K (k • E + F + ∑ i : Fin k, if (i : ℕ) < j then D i else 0) :=
    Finset.sum_nonneg fun V _ => mul_nonneg (key V) (Nat.cast_nonneg _)
  rw [map_add, map_add, map_sum] at n
  simp only [apply_ite (B.degHom ka K), map_zero] at n
  change 0 ≤ (k • E).deg + F.deg + hd D j at n
  linarith
end PadicSections.G.FunctionFieldLanglands.B2
