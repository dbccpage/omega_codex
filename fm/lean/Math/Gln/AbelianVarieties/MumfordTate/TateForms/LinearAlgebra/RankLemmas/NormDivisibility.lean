import Mathlib

open MvPolynomial
namespace MumfordTateTateForms.LU
theorem norm_dvd {k S V β τ : Type} [Field k] [CommRing S] [IsDomain S] [Fintype β] [Nonempty β] [Fintype τ] (y : MvPolynomial V k →+* S) (fr : β → S)
    (ind : ∀ p : β → MvPolynomial V k, ∑ i, y (p i) * fr i = 0 → p = 0)
    (sp : ∀ f, ∃ q ≠ 0, ∃ p : β → MvPolynomial V k, y q * f = ∑ i, y (p i) * fr i) (t : τ → S) :
    ∃ D : ℕ, ∀ c : τ → k, ∑ s, y (C (c s)) * t s ≠ 0 → ∃ q ≠ 0, q.totalDegree < D ∧ ∑ s, y (C (c s)) * t s ∣ y q := by
  classical
  have hinj : ∀ q : MvPolynomial V k, y q = 0 → q = 0 := by
    intro q hq
    obtain ⟨i⟩ := ‹Nonempty β›
    have h := ind (Pi.single i q) (by
      rw [Finset.sum_eq_single i]
      · simp [hq]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp)
    simpa using congrFun h i
  choose qf hqf pf hpf using sp
  obtain ⟨Q, hQ0, hdvd⟩ : ∃ Q : MvPolynomial V k, Q ≠ 0 ∧ ∀ s i, qf (t s * fr i) ∣ Q :=
    ⟨∏ s, ∏ i, qf (t s * fr i),
      Finset.prod_ne_zero_iff.mpr fun s _ => Finset.prod_ne_zero_iff.mpr fun i _ => hqf _,
      fun s i => (Finset.dvd_prod_of_mem (fun i => qf (t s * fr i)) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun s => ∏ i, qf (t s * fr i)) (Finset.mem_univ s))⟩
  choose R hR using hdvd
  obtain ⟨Am, hAm⟩ : ∃ Am : τ → Matrix β β (MvPolynomial V k),
      ∀ s i' i, Am s i' i = R s i * pf (t s * fr i) i' := ⟨fun s i' i => R s i * pf (t s * fr i) i', fun _ _ _ => rfl⟩
  have key : ∀ s i, y Q * (t s * fr i) = ∑ i', y (Am s i' i) * fr i' := by
    intro s i
    rw [hR s i, map_mul, mul_comm (y (qf (t s * fr i))), mul_assoc, hpf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [hAm, map_mul]; ring
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ s i' i, (Am s i' i).totalDegree ≤ M :=
    ⟨_, fun s i' i => Finset.le_sup (f := fun x : τ × β × β => (Am x.1 x.2.1 x.2.2).totalDegree)
      (Finset.mem_univ (s, i', i))⟩
  refine ⟨Fintype.card β * M + (qf 1).totalDegree + 1, fun c hf => ?_⟩
  generalize hfdef : (∑ s, y (C (c s)) * t s) = f at hf ⊢
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix β β (MvPolynomial V k), ∀ i' i, A i' i = ∑ s, C (c s) * Am s i' i :=
    ⟨fun i' i => ∑ s, C (c s) * Am s i' i, fun _ _ => rfl⟩
  have key2 : ∀ i, y Q * f * fr i = ∑ i', y (A i' i) * fr i' := by
    intro i
    calc y Q * f * fr i = ∑ s, y (C (c s)) * (y Q * (t s * fr i)) := by
          rw [← hfdef, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, y (C (c s)) * ∑ i', y (Am s i' i) * fr i' :=
          Finset.sum_congr rfl fun s _ => by rw [key]
      _ = ∑ i', y (A i' i) * fr i' := by
          simp only [hAdef, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun s _ => by ring
  have key3 : ∀ p : β → MvPolynomial V k,
      y Q * f * ∑ i, y (p i) * fr i = ∑ i', y ((A.mulVec p) i') * fr i' := by
    intro p
    calc y Q * f * ∑ i, y (p i) * fr i = ∑ i, y (p i) * (y Q * f * fr i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, y (p i) * ∑ i', y (A i' i) * fr i' :=
          Finset.sum_congr rfl fun i _ => by rw [key2 i]
      _ = ∑ i', y ((A.mulVec p) i') * fr i' := by
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨p, hp0, hp⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hp0
    apply ind
    have h1 : y Q * f * ∑ i, y (p i) * fr i = 0 := by
      rw [key3, hp]; simp
    rcases mul_eq_zero.mp h1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd (hinj _ h) hQ0
      · exact absurd h hf
    · exact h
  have hj : ∀ j, f ∣ y A.det * fr j := by
    intro j
    have h := key3 (A.adjugate.mulVec (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    have h2 : ∑ i', y ((A.det • (Pi.single j 1 : β → MvPolynomial V k)) i') * fr i' =
        y A.det * fr j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    exact ⟨y Q * ∑ i, y ((A.adjugate.mulVec (Pi.single j 1)) i) * fr i, by rw [← h2, ← h]; ring⟩
  have hA : ∀ i' i, (A i' i).totalDegree ≤ M := by
    intro i' i
    rw [hAdef]
    apply totalDegree_finsetSum_le
    intro s _
    calc (C (c s) * Am s i' i).totalDegree ≤ (C (c s)).totalDegree + (Am s i' i).totalDegree :=
          totalDegree_mul _ _
      _ ≤ M := by rw [totalDegree_C, zero_add]; exact hM s i' i
  have hdeg : A.det.totalDegree ≤ Fintype.card β * M := by
    rw [Matrix.det_apply]
    refine totalDegree_finsetSum_le fun σ _ => ?_
    have hp : (∏ i, A (σ i) i).totalDegree ≤ Fintype.card β * M := by
      refine (totalDegree_finsetProd _ _).trans ?_
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => (A (σ i) i).totalDegree) M
        (fun i _ => hA _ _)
      simpa [smul_eq_mul, Finset.card_univ] using this
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact hp
    · rw [h, Units.neg_smul, one_smul, totalDegree_neg]; exact hp
  refine ⟨A.det * qf 1, mul_ne_zero hdet (hqf 1), ?_, ?_⟩
  · have := totalDegree_mul A.det (qf 1)
    omega
  · have h1 := hpf 1
    rw [mul_one] at h1
    rw [map_mul, h1, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by rw [mul_left_comm]; exact Dvd.dvd.mul_left (hj i) _
end MumfordTateTateForms.LU
