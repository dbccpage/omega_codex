import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part02
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
variable {R : Type} [Ring R] {co : R →+ ℕ → K}

private theorem c0 (T : IsSkewTateAlgebra si co) (f g : R) : co (f * g) 0 = co f 0 * co g 0 := by
  rw [T.2.2.2]; simp

private theorem norm_coeff_mul_le₃ [IsUltrametricDist K] (hs : ∀ x, ‖si x‖ = ‖x‖) (T : IsSkewTateAlgebra si co) (f g : R) (A B : ℝ)
    (hf : ∀ n, ‖co f n‖ ≤ A) (hg : ∀ n, ‖co g n‖ ≤ B) (n : ℕ) : ‖co (f * g) n‖ ≤ A * B := by
  have hA := (norm_nonneg _).trans (hf 0)
  have hB := (norm_nonneg _).trans (hg 0)
  rw [T.2.2.2]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul, norm_iterate_eq hs]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA

private theorem mv {h : ℕ} (S : Matrix (Fin h) (Fin h) R) (v : Fin h → R) (c : R) (j : Fin h) :
    S.mulVec (fun i => v i * c) j = S.mulVec v j * c := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private theorem tri (T : IsSkewTateAlgebra si co) (dg : R → ℕ)
    (hd : ∀ g, g ≠ 0 → co g (dg g) ≠ 0 ∧ ∀ f, ∃ q r, f = g * q + r ∧ ∀ n, dg g ≤ n → co r n = 0)
    {h : ℕ} (S : Matrix (Fin h) (Fin h) R) (hS : ∀ i j, co (S i j) 0 = if i = j then 1 else 0) (k : ℕ) :
    ∀ x : Fin h → K, (∀ j : Fin h, j.1 < k → x j = 0) →
      ∃ q, (∀ j : Fin h, j.1 < k → S.mulVec q j = 0) ∧ ∀ j, co (S.mulVec q j) 0 = x j := by
  induction k with
  | zero =>
    intro x _
    choose q hq using fun j => (T.2.1 _).2 (isNullSequence_single 0 (x j))
    refine ⟨q, by simp, fun j => ?_⟩
    simp [Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, c0 T, hS, hq]
  | succ k ih =>
    intro x hx
    obtain ⟨w, hw, hw'⟩ := ih x fun j hj => hx j (by omega)
    by_cases hk : k < h
    swap
    · exact ⟨w, fun j _ => hw j (by omega), hw'⟩
    set i : Fin h := ⟨k, hk⟩ with hi
    obtain ⟨w1, h1, h1'⟩ := ih (Pi.single i 1) fun j hj =>
      Pi.single_eq_of_ne (fun e => by rw [e] at hj; exact lt_irrefl _ hj) _
    have h2 : co (S.mulVec w1 i) 0 = 1 := by rw [h1']; simp
    have ex : ∃ n, ∃ v, (∀ j : Fin h, j.1 < k → S.mulVec v j = 0) ∧ S.mulVec v i ≠ 0 ∧ dg (S.mulVec v i) = n :=
      ⟨_, w1, h1, fun e => by simp [e] at h2, rfl⟩
    obtain ⟨v, hv, hv0, hvn⟩ := Nat.find_spec ex
    have dvd : ∀ w, (∀ j : Fin h, j.1 < k → S.mulVec w j = 0) → ∃ c, S.mulVec w i = S.mulVec v i * c := by
      intro w hw
      obtain ⟨c, r, e, hr⟩ := (hd _ hv0).2 (S.mulVec w i)
      refine ⟨c, ?_⟩
      by_cases r0 : r = 0
      · rw [e, r0, add_zero]
      exfalso
      have e' : S.mulVec (w - fun j => v j * c) i = r := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, mv, e, add_sub_cancel_left]
      have := Nat.find_min' ex ⟨w - fun j => v j * c, fun j hj => by
        rw [Matrix.mulVec_sub, Pi.sub_apply, mv, hw j hj, hv j hj, zero_mul, sub_zero], e' ▸ r0, rfl⟩
      rw [e', ← hvn] at this
      exact (hd r r0).1 (hr _ this)
    obtain ⟨c1, e1⟩ := dvd w1 h1
    obtain ⟨c, e⟩ := dvd w hw
    have g0 : co (S.mulVec v i) 0 ≠ 0 := fun z => by
      rw [e1, c0 T, z, zero_mul] at h2; exact zero_ne_one h2
    have cz : co c 0 = 0 := by
      have := hw' i
      rw [e, c0 T, hx i (Nat.lt_succ_self k)] at this
      exact (mul_eq_zero.1 this).resolve_left g0
    refine ⟨w - fun j => v j * c, fun j hj => ?_, fun j => ?_⟩
    · rw [Matrix.mulVec_sub, Pi.sub_apply, mv]
      by_cases hj' : j.1 < k
      · rw [hw j hj', hv j hj', zero_mul, sub_zero]
      · rw [show j = i from Fin.ext (by simp only [hi]; omega), e, sub_self]
    · rw [Matrix.mulVec_sub, Pi.sub_apply, mv, map_sub, Pi.sub_apply, c0 T, cz, mul_zero, sub_zero, hw']

theorem s3_holds : S3 := by
  intro K _ _ _ si hs R _ co h S T hS
  obtain ⟨dg, hd⟩ := s2_holds K si hs R co T
  have tr := tri T dg (fun g hg => ⟨(hd g hg).1, fun f => by
    obtain ⟨C, hC⟩ := (hd g hg).2
    obtain ⟨q, r, a, b, -⟩ := hC f
    exact ⟨q, r, a, b⟩⟩) S hS
  have bd : ∀ v : Fin h → R, ∃ A, ∀ i n, ‖co (v i) n‖ ≤ A := by
    intro v
    choose A hA hA' using fun i => exists_norm_le_of_isNullSequence (Nul_coeff_of_isSkewTateAlgebra T (v i))
    exact ⟨∑ i, A i, fun i n => (hA' i n).trans
      (Finset.single_le_sum (fun j _ => (hA j).le) (Finset.mem_univ i))⟩
  have main : ∀ k : ℕ, ∃ (N : ℕ) (C : ℝ), ∀ f : Fin h → R, ∃ q r : Fin h → R, f = S.mulVec q + r ∧
      (∀ i : Fin h, i.1 < k → ∀ n, N ≤ n → co (r i) n = 0) ∧
      ∀ B, (∀ i n, ‖co (f i) n‖ ≤ B) → ∀ i n, ‖co (q i) n‖ ≤ C * B ∧ ‖co (r i) n‖ ≤ C * B := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 1, fun f => ⟨0, f, by simp, by simp, fun B hB i n => ?_⟩⟩
      rw [one_mul]
      exact ⟨by simpa using (norm_nonneg _).trans (hB i n), hB i n⟩
    | succ k ih =>
      obtain ⟨N, C, ih⟩ := ih
      by_cases hk : k < h
      swap
      · refine ⟨N, C, fun f => ?_⟩
        obtain ⟨q, r, a, b, c⟩ := ih f
        exact ⟨q, r, a, fun i _ => b i (by omega), c⟩
      set i : Fin h := ⟨k, hk⟩ with hi
      obtain ⟨v, h1, h1'⟩ := tr k (Pi.single i 1) fun j hj =>
        Pi.single_eq_of_ne (fun e => by rw [e] at hj; exact lt_irrefl _ hj) _
      have h2 : co (S.mulVec v i) 0 = 1 := by rw [h1']; simp
      obtain ⟨-, C2, hC⟩ := hd (S.mulVec v i) fun e => by simp [e] at h2
      obtain ⟨A1, hA1⟩ := bd v
      obtain ⟨A2, hA2⟩ := bd (S.mulVec v)
      refine ⟨N + dg (S.mulVec v i), C + max A1 A2 * (C2 * C), fun f => ?_⟩
      obtain ⟨q, r, a, b, c⟩ := ih f
      obtain ⟨y, s, e, hs0, hb⟩ := hC (r i)
      refine ⟨q + fun j => v j * y, r - fun j => S.mulVec v j * y, ?_, fun j hj n hn => ?_, fun B hB j n => ?_⟩
      · funext j
        rw [a, Matrix.mulVec_add]
        simp only [Pi.add_apply, Pi.sub_apply, mv]; abel
      · rw [Pi.sub_apply]
        by_cases hj' : j.1 < k
        · rw [h1 j hj', zero_mul, sub_zero]; exact b j hj' n (by omega)
        · rw [show j = i from Fin.ext (by simp only [hi]; omega), e, add_sub_cancel_left]
          exact hs0 n (by omega)
      · have hy := fun n => (hb _ (fun n => (c B hB i n).2) n).1
        have e : (C + max A1 A2 * (C2 * C)) * B = C * B + max A1 A2 * (C2 * (C * B)) := by ring
        rw [e]
        simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub]
        exact ⟨(norm_add_le _ _).trans (add_le_add (c B hB j n).1
            (norm_coeff_mul_le₃ hs T _ _ _ _ (fun n => le_max_of_le_left (hA1 j n)) hy n)),
          (norm_sub_le _ _).trans (add_le_add (c B hB j n).2
            (norm_coeff_mul_le₃ hs T _ _ _ _ (fun n => le_max_of_le_right (hA2 j n)) hy n))⟩
  obtain ⟨N, C, m⟩ := main h
  refine ⟨N, C, fun f => ?_⟩
  obtain ⟨q, r, a, b, c⟩ := m f
  exact ⟨q, r, a, fun i => b i i.2, c⟩

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
