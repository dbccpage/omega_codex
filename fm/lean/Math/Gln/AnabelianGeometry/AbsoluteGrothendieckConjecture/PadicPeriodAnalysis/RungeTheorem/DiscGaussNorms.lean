import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem isNonarchimedean_toAbsoluteValue : IsNonarchimedean (NormedField.toAbsoluteValue K) := by
  intro x y
  exact IsUltrametricDist.norm_add_le_max x y

section gauss

variable {μ : ℝ} (hμ : 0 < μ)
include hμ

theorem discGaussNorm_nonneg₃ (c : K) (P : K[X]) : 0 ≤ discGaussNorm c μ P :=
  gaussNorm_nonneg _ _ hμ.le

theorem discGaussNorm_mul₂ (c : K) (P Q : K[X]) :
    discGaussNorm c μ (P * Q) = discGaussNorm c μ P * discGaussNorm c μ Q := by
  unfold discGaussNorm
  rw [mul_comp]
  exact gaussNorm_mul isNonarchimedean_toAbsoluteValue hμ _ _

theorem discGaussNorm_add (c : K) (P Q : K[X]) :
    discGaussNorm c μ (P + Q) ≤ max (discGaussNorm c μ P) (discGaussNorm c μ Q) := by
  unfold discGaussNorm
  rw [add_comp]
  exact isNonarchimedean_gaussNorm _ isNonarchimedean_toAbsoluteValue hμ.le _ _

theorem discGaussNorm_C (c a : K) : discGaussNorm c μ (C a) = ‖a‖ := by
  unfold discGaussNorm
  rw [C_comp]
  exact Polynomial.gaussNorm_C _ _ a

theorem discGaussNorm_one (c : K) : discGaussNorm c μ 1 = 1 := by
  rw [← C_1, discGaussNorm_C hμ, norm_one]

theorem discGaussNorm_zero₂ (c : K) : discGaussNorm c μ 0 = 0 := by
  rw [← C_0, discGaussNorm_C hμ, norm_zero]

theorem discGaussNorm_neg₂ (c : K) (P : K[X]) : discGaussNorm c μ (-P) = discGaussNorm c μ P := by
  rw [show -P = C (-1) * P by simp, discGaussNorm_mul₂ hμ, discGaussNorm_C hμ, norm_neg, norm_one,
    one_mul]

theorem discGaussNorm_sub (c : K) (P Q : K[X]) :
    discGaussNorm c μ (P - Q) ≤ max (discGaussNorm c μ P) (discGaussNorm c μ Q) := by
  rw [sub_eq_add_neg, ← discGaussNorm_neg₂ hμ c Q]
  exact discGaussNorm_add hμ _ _ _

theorem discGaussNorm_pow (c : K) (P : K[X]) (n : ℕ) :
    discGaussNorm c μ (P ^ n) = discGaussNorm c μ P ^ n := by
  induction n with
  | zero => simp [discGaussNorm_one hμ]
  | succ n ih => rw [pow_succ, discGaussNorm_mul₂ hμ, ih, pow_succ]

theorem discGaussNorm_X_sub_self (c : K) : discGaussNorm c μ (X - C c) = μ := by
  unfold discGaussNorm
  rw [sub_comp, X_comp, C_comp, add_sub_cancel_right, ← monomial_one_one_eq_X,
    Polynomial.gaussNorm_monomial]
  simp

theorem discGaussNorm_X_sub (c b : K) : discGaussNorm c μ (X - C b) ≤ max ‖c - b‖ μ := by
  rw [show X - C b = (X - C c) + C (c - b) by simp [C_sub]]
  refine (discGaussNorm_add hμ _ _ _).trans ?_
  rw [discGaussNorm_X_sub_self hμ, discGaussNorm_C hμ, max_comm]

theorem discGaussNorm_le_of_sub (c : K) (P Q : K[X]) :
    discGaussNorm c μ P ≤ max (discGaussNorm c μ (P - Q)) (discGaussNorm c μ Q) := by
  have := discGaussNorm_add hμ c (P - Q) Q
  rwa [sub_add_cancel] at this

theorem discGaussNorm_sum {ι : Type*} (c : K) (s : Finset ι) (f : ι → K[X]) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, discGaussNorm c μ (f i) ≤ B) : discGaussNorm c μ (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [discGaussNorm_zero₂ hμ] using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (discGaussNorm_add hμ _ _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem discGaussNorm_pow_sub_one (c : K) (Q : K[X]) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hQ : discGaussNorm c μ (Q - 1) ≤ q) (n : ℕ) : discGaussNorm c μ (Q ^ n - 1) ≤ q := by
  have hQ1 : discGaussNorm c μ Q ≤ 1 :=
    (discGaussNorm_le_of_sub hμ c Q 1).trans (max_le (hQ.trans hq1) (discGaussNorm_one hμ c).le)
  induction n with
  | zero => simpa [discGaussNorm_zero₂ hμ] using hq0
  | succ n ih =>
    rw [show Q ^ (n + 1) - 1 = (Q ^ n - 1) * Q + (Q - 1) by ring]
    refine (discGaussNorm_add hμ _ _ _).trans (max_le ?_ hQ)
    rw [discGaussNorm_mul₂ hμ]
    calc discGaussNorm c μ (Q ^ n - 1) * discGaussNorm c μ Q ≤ q * 1 :=
          mul_le_mul ih hQ1 (discGaussNorm_nonneg₃ hμ _ _) hq0
      _ = q := mul_one q

end gauss

section run

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ι → K) {μ : ℝ} (hμ : 0 < μ)
  (hdisj : ∀ i j, i ≠ j → μ < ‖γ i - γ j‖)
include hμ hdisj

theorem exists_separating_polynomial_discGaussNorm (i₀ : ι) : ∃ Q : K[X], ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    discGaussNorm (γ i₀) μ (Q - 1) ≤ q ∧ ∀ k, k ≠ i₀ → discGaussNorm (γ k) μ Q ≤ q := by
  set d : ι → ℝ := fun k => ‖γ i₀ - γ k‖ with hd
  set F : ι → K[X] := fun j => C ((γ i₀ - γ j)⁻¹) * (X - C (γ j)) with hF
  have hdpos : ∀ j, j ≠ i₀ → μ < d j := fun j hj => hdisj i₀ j (Ne.symm hj)
  have hFi₀ : ∀ j, j ≠ i₀ → discGaussNorm (γ i₀) μ (F j - 1) ≤ μ / d j := by
    intro j hj
    have hne : γ i₀ - γ j ≠ 0 := by
      intro h; have := hdpos j hj; simp [hd, h] at this; linarith
    have : F j - 1 = C ((γ i₀ - γ j)⁻¹) * (X - C (γ i₀)) := by
      simp only [hF]
      rw [show (1 : K[X]) = C ((γ i₀ - γ j)⁻¹) * C (γ i₀ - γ j) by
        rw [← C_mul, inv_mul_cancel₀ hne, C_1]]
      rw [← mul_sub, C_sub]
      ring
    rw [this, discGaussNorm_mul₂ hμ, discGaussNorm_C hμ, discGaussNorm_X_sub_self hμ, norm_inv]
    simp only [hd]
    rw [inv_mul_eq_div]
  have hFk : ∀ j k, j ≠ i₀ → k ≠ i₀ → d k ≤ d j → discGaussNorm (γ k) μ (F j) ≤ 1 := by
    intro j k hj hk hkj
    have hdj := hdpos j hj
    simp only [hF]
    rw [discGaussNorm_mul₂ hμ, discGaussNorm_C hμ, norm_inv]
    have h1 : discGaussNorm (γ k) μ (X - C (γ j)) ≤ d j := by
      refine (discGaussNorm_X_sub hμ _ _).trans (max_le ?_ hdj.le)
      calc ‖γ k - γ j‖ = ‖(γ k - γ i₀) + (γ i₀ - γ j)‖ := by ring_nf
        _ ≤ max ‖γ k - γ i₀‖ ‖γ i₀ - γ j‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ d j := by
          refine max_le ?_ le_rfl
          rw [norm_sub_rev]; exact hkj
    have hdj0 : 0 < d j := hμ.trans hdj
    calc (d j)⁻¹ * discGaussNorm (γ k) μ (X - C (γ j)) ≤ (d j)⁻¹ * d j := by gcongr
      _ = 1 := inv_mul_cancel₀ hdj0.ne'
  have hFj : ∀ j, j ≠ i₀ → discGaussNorm (γ j) μ (F j) ≤ μ / d j := by
    intro j hj
    simp only [hF]
    rw [discGaussNorm_mul₂ hμ, discGaussNorm_C hμ, norm_inv, discGaussNorm_X_sub_self hμ, inv_mul_eq_div]
  have key : ∀ s : Finset ι, i₀ ∉ s → ∃ Q : K[X], ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      discGaussNorm (γ i₀) μ (Q - 1) ≤ q ∧ (∀ k ∈ s, discGaussNorm (γ k) μ Q ≤ q) ∧
      (∀ k, k ≠ i₀ → k ∉ s → (∀ m ∈ s, d k ≤ d m) → discGaussNorm (γ k) μ Q ≤ 1) := by
    intro s
    induction s using Finset.induction_on_min_value d with
    | empty =>
      intro _
      refine ⟨1, 0, le_rfl, one_pos, ?_, by simp, fun k _ _ _ => ?_⟩
      · simp [discGaussNorm_zero₂ hμ]
      · rw [discGaussNorm_one hμ]
    | insert a s has hmin ih =>
      intro hi₀
      have hai₀ : a ≠ i₀ := fun h => hi₀ (h ▸ Finset.mem_insert_self a s)
      obtain ⟨Q, q, hq0, hq1, hQi₀, hQs, hQo⟩ := ih (fun h => hi₀ (Finset.mem_insert_of_mem h))
      set M : ℝ := 1 + ∑ k, discGaussNorm (γ k) μ (F a) with hM
      have hM1 : 1 ≤ M := by
        have : 0 ≤ ∑ k, discGaussNorm (γ k) μ (F a) :=
          Finset.sum_nonneg fun k _ => discGaussNorm_nonneg₃ hμ _ _
        linarith
      have hMk : ∀ k, discGaussNorm (γ k) μ (F a) ≤ M := by
        intro k
        have := Finset.single_le_sum (f := fun k => discGaussNorm (γ k) μ (F a))
          (fun k _ => discGaussNorm_nonneg₃ hμ _ _) (Finset.mem_univ k)
        linarith
      obtain ⟨n, hn⟩ : ∃ n : ℕ, q ^ n * M < 1 := by
        have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const M
        rw [zero_mul] at ht
        exact (ht.eventually (gt_mem_nhds one_pos)).exists
      have hda := hdpos a hai₀
      have hda0 : 0 < d a := hμ.trans hda
      have hμd : μ / d a < 1 := (div_lt_one hda0).2 hda
      refine ⟨Q ^ n * F a, max (max q (μ / d a)) (q ^ n * M), ?_, ?_, ?_, ?_, ?_⟩
      · exact le_max_of_le_left (le_max_of_le_left hq0)
      · exact max_lt (max_lt hq1 hμd) hn
      ·
        rw [show Q ^ n * F a - 1 = (Q ^ n - 1) * F a + (F a - 1) by ring]
        refine (discGaussNorm_add hμ _ _ _).trans (max_le ?_ ?_)
        · rw [discGaussNorm_mul₂ hμ]
          have h1 := discGaussNorm_pow_sub_one hμ (γ i₀) Q hq0 hq1.le hQi₀ n
          have h2 : discGaussNorm (γ i₀) μ (F a) ≤ 1 :=
            (discGaussNorm_le_of_sub hμ _ (F a) 1).trans
              (max_le ((hFi₀ a hai₀).trans hμd.le) (discGaussNorm_one hμ _).le)
          calc discGaussNorm (γ i₀) μ (Q ^ n - 1) * discGaussNorm (γ i₀) μ (F a) ≤ q * 1 :=
                mul_le_mul h1 h2 (discGaussNorm_nonneg₃ hμ _ _) hq0
            _ ≤ _ := by rw [mul_one]; exact le_max_of_le_left (le_max_left _ _)
        · exact (hFi₀ a hai₀).trans (le_max_of_le_left (le_max_right _ _))
      · intro k hk
        rw [discGaussNorm_mul₂ hμ, discGaussNorm_pow hμ]
        rcases Finset.mem_insert.1 hk with rfl | hks
        ·
          have hQa : discGaussNorm (γ k) μ Q ≤ 1 := hQo k hai₀ has hmin
          calc discGaussNorm (γ k) μ Q ^ n * discGaussNorm (γ k) μ (F k) ≤ 1 * (μ / d k) := by
                gcongr
                · exact discGaussNorm_nonneg₃ hμ _ _
                · exact pow_le_one₀ (discGaussNorm_nonneg₃ hμ _ _) hQa
                · exact hFj k hai₀
            _ ≤ _ := by rw [one_mul]; exact le_max_of_le_left (le_max_right _ _)
        · calc discGaussNorm (γ k) μ Q ^ n * discGaussNorm (γ k) μ (F a) ≤ q ^ n * M :=
                mul_le_mul (pow_le_pow_left₀ (discGaussNorm_nonneg₃ hμ _ _) (hQs k hks) n) (hMk k)
                  (discGaussNorm_nonneg₃ hμ _ _) (pow_nonneg hq0 n)
            _ ≤ _ := le_max_right _ _
      · intro k hk hks hkm
        have hka : k ≠ a := fun h => hks (h ▸ Finset.mem_insert_self a s)
        have hks' : k ∉ s := fun h => hks (Finset.mem_insert_of_mem h)
        rw [discGaussNorm_mul₂ hμ, discGaussNorm_pow hμ]
        have hQk : discGaussNorm (γ k) μ Q ≤ 1 :=
          hQo k hk hks' fun m hm => hkm m (Finset.mem_insert_of_mem hm)
        have hFk' : discGaussNorm (γ k) μ (F a) ≤ 1 :=
          hFk a k hai₀ hk (hkm a (Finset.mem_insert_self a s))
        calc discGaussNorm (γ k) μ Q ^ n * discGaussNorm (γ k) μ (F a) ≤ 1 * 1 := by
              gcongr
              · exact discGaussNorm_nonneg₃ hμ _ _
              · exact pow_le_one₀ (discGaussNorm_nonneg₃ hμ _ _) hQk
          _ = 1 := one_mul 1
  obtain ⟨Q, q, hq0, hq1, hQi₀, hQs, -⟩ := key (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _)
  exact ⟨Q, q, hq0, hq1, hQi₀, fun k hk => hQs k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)⟩

end run

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
