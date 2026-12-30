import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.FaceConeRelation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeBoundarySplit
open ArtinGalois.Z ArtinGalois.ConeIntegralRelativeDegree

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)

theorem uniq (x : Fin (Fintype.card X.ι + 1) → X.H) (μ : Fin (Fintype.card X.ι + 1) → ℝ)
    (hker : ∀ δ : Fin (Fintype.card X.ι + 1) → ℝ, ∑ i, δ i • x i = 0 → ∃ s : ℝ, δ = s • μ) {y : X.H}
    {k1 k2 : Fin (Fintype.card X.ι + 1)} (h1 : y ∈ cone' X x k1) (h2 : y ∈ cone' X x k2) (hμ1 : 0 < μ k1)
    (hμ2 : 0 < μ k2) : k1 = k2 := by
  by_contra hne
  obtain ⟨c1, hc1k, hc1, he1⟩ := (rep X x k1 y).1 h1
  obtain ⟨c2, hc2k, hc2, he2⟩ := (rep X x k2 y).1 h2
  obtain ⟨s, hs⟩ := hker (c1 - c2) (by simp [sub_smul, Finset.sum_sub_distrib, ← he1, ← he2])
  have e2 := congrFun hs k2
  have e1 := congrFun hs k1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
  rw [hc2k] at e2
  rw [hc1k] at e1
  have p2 := hc1 k2 (Ne.symm hne)
  have p1 := hc2 k1 hne
  have hs0 : 0 < s := by
    by_contra hh
    push Not at hh
    nlinarith
  nlinarith [mul_pos hs0 hμ1]

theorem partner (x : Fin (Fintype.card X.ι + 1) → X.H) (ℓ : X.H →ₗ[ℝ] ℝ) (hpt : ∀ i, 0 < ℓ (x i))
    (μ : Fin (Fintype.card X.ι + 1) → ℝ) (hμ : ∑ i, μ i • x i = 0) {y : X.H}
    (hgen : ∀ i j, i ≠ j → ∀ c : Fin (Fintype.card X.ι + 1) → ℝ, c i = 0 → c j = 0 → y ≠ ∑ l, c l • x l)
    {k : Fin (Fintype.card X.ι + 1)} (hk : y ∈ cone' X x k) (hμk : 0 < μ k) :
    ∃ j, y ∈ cone' X x j ∧ μ j < 0 := by
  obtain ⟨c, hck, hc, hy⟩ := (rep X x k y).1 hk
  have hsum : ∑ i, μ i * ℓ (x i) = 0 := by
    have := congrArg ℓ hμ
    simpa [map_sum, map_smul] using this
  have hJ : (Finset.univ.filter fun i => μ i < 0).Nonempty := by
    by_contra hJ
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hJ
    have : 0 < ∑ i, μ i * ℓ (x i) := by
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (not_lt.1 (hJ (Finset.mem_univ i))) (hpt i).le
      · exact ⟨k, Finset.mem_univ _, mul_pos hμk (hpt k)⟩
    linarith
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun i => c i / (-μ i)) hJ
  have hjneg : μ j < 0 := (Finset.mem_filter.1 hj).2
  have hjk : j ≠ k := by
    rintro rfl
    linarith
  set t := c j / (-μ j) with ht_def
  have ht : 0 < t := div_pos (hc j hjk) (by linarith)
  set c' : Fin (Fintype.card X.ι + 1) → ℝ := c + t • μ with hc'_def
  have hy' : y = ∑ l, c' l • x l := by
    have : ∑ l, c' l • x l = ∑ l, c l • x l + t • ∑ l, μ l • x l := by
      simp only [hc'_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        Finset.smul_sum, mul_smul]
    rw [this, hμ, smul_zero, add_zero, hy]
  have hc'j : c' j = 0 := by
    have hμj : μ j ≠ 0 := hjneg.ne
    simp only [hc'_def, ht_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hc'nn : ∀ i, 0 ≤ c' i := by
    intro i
    simp only [hc'_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : μ i < 0
    · have h1 := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      have h2 := (le_div_iff₀ (by linarith : 0 < -μ i)).1 h1
      linarith
    · push Not at hi
      have hci : 0 ≤ c i := by
        by_cases h : i = k
        · rw [h, hck]
        · exact (hc i h).le
      nlinarith
  refine ⟨j, (rep X x j y).2 ⟨c', hc'j, fun i hi => ?_, hy'⟩, hjneg⟩
  rcases (hc'nn i).lt_or_eq with h | h
  · exact h
  · exact absurd hy' (hgen i j hi c' h.symm hc'j)

theorem pointwise (x : Fin (Fintype.card X.ι + 1) → X.H) (ℓ : X.H →ₗ[ℝ] ℝ) (hpt : ∀ i, 0 < ℓ (x i)) {y : X.H}
    (hgen : ∀ i j, i ≠ j → ∀ c : Fin (Fintype.card X.ι + 1) → ℝ, c i = 0 → c j = 0 → y ≠ ∑ l, c l • x l) :
    ∑ k, (if y ∈ cone' X x k then ((SignType.sign (lam X o x k) : SignType) : ℤ) else 0) = 0 := by
  by_cases hall : ∀ k, (FaceMatrix X o x k).det = 0
  · refine Finset.sum_eq_zero fun k _ => ?_
    simp [lam, hall k]
  push Not at hall
  obtain ⟨k0, hk0⟩ := hall
  have hker : ∀ δ : Fin (Fintype.card X.ι + 1) → ℝ, ∑ i, δ i • x i = 0 → ∃ s : ℝ, δ = s • lam X o x :=
    fun δ h => ⟨_, ker X o x k0 hk0 δ h⟩
  have hker' : ∀ δ : Fin (Fintype.card X.ι + 1) → ℝ, ∑ i, δ i • x i = 0 → ∃ s : ℝ, δ = s • (-lam X o x) :=
    fun δ h => by
      obtain ⟨s, hs⟩ := hker δ h
      exact ⟨-s, by rw [hs, neg_smul_neg]⟩
  have hcr := cramer X o x
  have hcr' : ∑ i, (-lam X o x) i • x i = 0 := by
    simp [neg_smul, Finset.sum_neg_distrib, hcr]
  by_cases hP : ∃ p, y ∈ cone' X x p ∧ 0 < lam X o x p
  · obtain ⟨p, hp, hpl⟩ := hP
    obtain ⟨q, hq, hql⟩ := partner X x ℓ hpt _ hcr hgen hp hpl
    have hpq : p ≠ q := by
      rintro rfl
      linarith
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq (fun k _ hk => ?_)]
    · simp [hp, hq, sign_pos hpl, sign_neg hql]
    · by_cases hyk : y ∈ cone' X x k
      · rcases lt_trichotomy (lam X o x k) 0 with h | h | h
        · exact absurd (uniq X x _ hker' hyk hq (by simpa using h) (by simpa using hql)) hk.2
        · simp [hyk, h]
        · exact absurd (uniq X x _ hker hyk hp h hpl) hk.1
      · simp [hyk]
  · push Not at hP
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hyk : y ∈ cone' X x k
    · rcases lt_trichotomy (lam X o x k) 0 with h | h | h
      · obtain ⟨p, hp, hpl⟩ := partner X x ℓ hpt _ hcr' hgen hyk (by simpa using h)
        have := hP p hp
        simp only [Pi.neg_apply, neg_lt_zero] at hpl
        linarith
      · simp [hyk, h]
      · exact absurd (hP k hyk) (not_le.2 h)
    · simp [hyk]

end ArtinGaloisProofs.RelativeBoundarySplit
