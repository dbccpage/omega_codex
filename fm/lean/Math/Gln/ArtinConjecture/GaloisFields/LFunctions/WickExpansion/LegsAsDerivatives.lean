import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.MeanDerivative
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Wick
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.A6Poly

section comb
variable {α : Type} {B : Base}

def pk (l : List α) (g : α → List α → ℂ) : ℂ := ∑ k : Fin l.length, g (l.get k) (l.eraseIdx k)

lemma pk_nil_eq_zero (g : α → List α → ℂ) : pk [] g = 0 := by simp [pk]

lemma pk_cons_eq_add (a : α) (l : List α) (g : α → List α → ℂ) :
    pk (a :: l) g = g a l + pk l (fun x r => g x (a :: r)) := by
  simp only [pk]
  exact Fin.sum_univ_succ (fun k : Fin (l.length + 1) => g ((a :: l).get k) ((a :: l).eraseIdx k))

lemma pk_add_eq_add (l : List α) (g h : α → List α → ℂ) : pk l (fun x r => g x r + h x r) = pk l g + pk l h :=
  Finset.sum_add_distrib

lemma pk_const_mul (l : List α) (c : ℂ) (g : α → List α → ℂ) : pk l (fun x r => c * g x r) = c * pk l g :=
  (Finset.mul_sum ..).symm

lemma pickSum_congr {l : List α} {g h : α → List α → ℂ}
    (H : ∀ x r, x ∈ l → r.length + 1 = l.length → (∀ y ∈ r, y ∈ l) → g x r = h x r) : pk l g = pk l h :=
  Finset.sum_congr rfl fun k _ => H _ _ (List.get_mem l k)
    (by rw [List.length_eraseIdx_of_lt k.2]; have := k.2; omega) fun _ hy => List.mem_of_mem_eraseIdx hy

lemma norm_pk_le {l : List α} {g : α → List α → ℂ} {b : ℝ}
    (H : ∀ x r, x ∈ l → r.length + 1 = l.length → (∀ y ∈ r, y ∈ l) → ‖g x r‖ ≤ b) : ‖pk l g‖ ≤ l.length * b := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => H _ _ (List.get_mem l k)
    (by rw [List.length_eraseIdx_of_lt k.2]; have := k.2; omega) fun _ hy => List.mem_of_mem_eraseIdx hy).trans ?_)
  simp

lemma pk_pk_swap : ∀ (l : List α) (f : α → α → List α → ℂ),
    pk l (fun x r => pk r (f x)) = pk l (fun x r => pk r (fun y r' => f y x r'))
  | [], f => by simp [pk_nil_eq_zero]
  | a :: l, f => by
    rw [pk_cons_eq_add, pk_cons_eq_add]
    simp only [pk_cons_eq_add, pk_add_eq_add]
    rw [pk_pk_swap l fun x y r => f x y (a :: r)]
    ring

def wk (Θ : B.P → ℂ) (l : List (B.P → ℂ)) : ℂ := LabelledConfigurationBounds.wick Θ l.length l

lemma wick_eq (Θ : B.P → ℂ) : ∀ (n : ℕ) (l : List (B.P → ℂ)), l.length ≤ n → LabelledConfigurationBounds.wick Θ n l = wk Θ l
  | 0, l, h => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
  | n + 1, [], _ => rfl
  | n + 1, a :: l, h => by
    have h' : l.length ≤ n := by simpa using h
    simp only [wk, LabelledConfigurationBounds.wick, List.length_cons]
    rw [wick_eq Θ n l h']
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hl : (l.eraseIdx k).length ≤ l.length := List.length_eraseIdx_le _ _
    rw [wick_eq Θ n _ (hl.trans h'), wick_eq Θ l.length _ hl]
termination_by n l => n + l.length

lemma wk_nil_eq_one (Θ : B.P → ℂ) : wk Θ [] = 1 := rfl

lemma wk_cons_eq_add_pk (Θ a : B.P → ℂ) (l : List (B.P → ℂ)) :
    wk Θ (a :: l) = pr a Θ * wk Θ l + pk l (fun x r => pr a x * wk Θ r) := by
  simp only [wk, LabelledConfigurationBounds.wick, List.length_cons, pk]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [wick_eq Θ l.length _ (List.length_eraseIdx_le _ _)]; rfl

lemma wk_congr_of_pr_eq {Θ Θ' : B.P → ℂ} : ∀ (l : List (B.P → ℂ)), (∀ a ∈ l, pr a Θ = pr a Θ') → wk Θ l = wk Θ' l
  | [], _ => rfl
  | a :: l, h => by
    rw [wk_cons_eq_add_pk, wk_cons_eq_add_pk, h a List.mem_cons_self, wk_congr_of_pr_eq l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    refine congrArg _ (pickSum_congr fun x r _ hr hsub => ?_)
    rw [wk_congr_of_pr_eq r fun b hb => h b (List.mem_cons_of_mem _ (hsub b hb))]
termination_by l => l.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

lemma norm_wk_le {Θ : B.P → ℂ} {L : ℝ} (hL : 1 ≤ L) : ∀ (l : List (B.P → ℂ)),
    (∀ a ∈ l, ‖pr a Θ‖ ≤ L ∧ ∀ b ∈ l, ‖pr a b‖ ≤ L) → ‖wk Θ l‖ ≤ l.length.factorial * L ^ l.length
  | [], _ => by simp [wk_nil_eq_one]
  | a :: l, h => by
    have h1 := norm_wk_le hL l fun b hb => ⟨(h b (List.mem_cons_of_mem _ hb)).1,
      fun c hc => (h b (List.mem_cons_of_mem _ hb)).2 c (List.mem_cons_of_mem _ hc)⟩
    have h2 : ∀ x r, x ∈ l → r.length + 1 = l.length → (∀ y ∈ r, y ∈ l) →
        ‖pr a x * wk Θ r‖ ≤ L * (l.length.factorial * L ^ l.length) := by
      intro x r hx hr hsub
      have h3 := norm_wk_le hL r fun b hb => ⟨(h b (List.mem_cons_of_mem _ (hsub b hb))).1,
        fun c hc => (h b (List.mem_cons_of_mem _ (hsub b hb))).2 c (List.mem_cons_of_mem _ (hsub c hc))⟩
      rw [norm_mul]
      refine mul_le_mul ((h a List.mem_cons_self).2 x (List.mem_cons_of_mem _ hx)) (h3.trans ?_) (norm_nonneg _) (by linarith)
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le (show r.length ≤ l.length by omega))
        (pow_le_pow_right₀ hL (by omega)) (by positivity) (by positivity)
    rw [wk_cons_eq_add_pk]
    refine (norm_add_le _ _).trans ((add_le_add (?_ : _ ≤ L * (l.length.factorial * L ^ l.length)) (norm_pk_le h2)).trans_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul (h a List.mem_cons_self).1 h1 (norm_nonneg _) (by linarith)
    · simp only [List.length_cons, Nat.factorial_succ]; push_cast; ring
termination_by l => l.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

end comb

variable {B : Base} (W : TowerWithFamilies B)

lemma hasDerivAt_wk (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Θ b : B.P → ℂ) :
    ∀ (l : List (B.P → ℂ)), (∀ a ∈ l, Fin' a) →
      HasDerivAt (fun s : ℂ => wk (Θ + s • b) l) (pk l (fun x r => pr b x * wk Θ r)) 0
  | [], _ => by simpa [wk_nil_eq_one, pk_nil_eq_zero] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hl : ∀ x ∈ l, Fin' x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [wk_cons_eq_add_pk]
    have d1 : HasDerivAt (fun s : ℂ => pr a (Θ + s • b)) (pr a b) 0 := by
      simp only [pr_add_right₂ ha, pr_smul_right₂]
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (pr a b)).const_add (pr a Θ)
    have d3 : HasDerivAt (fun s : ℂ => pk l (fun x r => pr a x * wk (Θ + s • b) r))
        (pk l fun x r => pr a x * pk r (fun y r' => pr b y * wk Θ r')) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hk : (l.eraseIdx k).length < (a :: l).length :=
        Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)
      exact (hasDerivAt_wk hM hB Θ b _ fun x hx => hl x (List.mem_of_mem_eraseIdx hx)).const_mul _
    refine ((d1.mul (hasDerivAt_wk hM hB Θ b l hl)).add d3).congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [pk_cons_eq_add]
    simp only [wk_cons_eq_add_pk, mul_add, pk_add_eq_add, ← pk_const_mul]
    rw [pk_pk_swap l fun x y r => pr a x * (pr b y * wk Θ r), pr_comm₃ hM hB b a]
    simp only [mul_left_comm]
    ring
termination_by l => l.length
decreasing_by all_goals (simp only [List.length_cons] at *; omega)

lemma wick_fin (hM : MeanValueSeriesProperties.Mono) (hP : MeanValueSeriesProperties.Poly) (hMe : MeanValueSeriesProperties.Mean) (c : Consts) (hW : W.A3 c) (hB : B.toPlaces.HasBoundedNormMultiplicity) :
    ∀ (r : ℕ) (M : ℝ), ∃ K, 0 ≤ K ∧ ∀ i (Y L : ℝ) (Θ : B.P → ℂ) (l : List (B.P → ℂ)), 1 ≤ Y → 1 ≤ L → l.length ≤ r →
      Fin' Θ → (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      (∀ a ∈ l, Fin' a ∧ (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ) ∧ (a p ≠ 0 → Y < nm p ∧ pl p ∉ W.S)) ∧
        ‖pr a Θ‖ ≤ L ∧ ∀ a' ∈ l, ‖pr a a'‖ ≤ L) →
      ‖G W i (fun g => (l.map fun a => lf W i a g).prod) Θ - G W i 1 Θ * wk Θ l‖ ≤ K * L ^ r * Y ^ (-c.ϑ / 2) := by
  intro r
  induction r with
  | zero =>
    intro M
    refine ⟨0, le_rfl, fun i Y L Θ l _ _ hl _ _ _ => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
    simp [wk_nil_eq_one, Pi.one_def]
  | succ r ih =>
    intro M
    obtain ⟨hμ, hPi⟩ := hP B c W hB hW
    obtain ⟨hϑ, hmean⟩ := hMe B c W hB hW
    obtain ⟨K, hK0, hK⟩ := ih (2 * |M|)
    obtain ⟨K1, hK1⟩ := hW.l32 (2 * |M|)
    refine ⟨3 * K * 2 ^ r + |K1| * r.factorial, by positivity, fun i Y L Θ l hY hL hlen hΘ hΘb hl => ?_⟩
    have hY0 : (0 : ℝ) < Y ^ (-c.ϑ / 2) := Real.rpow_pos_of_pos (by linarith) _
    have hLp : L ^ r ≤ L ^ (r + 1) := pow_le_pow_right₀ hL r.le_succ
    cases l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, wk_nil_eq_one, mul_one]
      rw [← Pi.one_def, sub_self, norm_zero]
      positivity
    | cons a l =>
    have hlr : l.length ≤ r := by simpa using hlen
    obtain ⟨ha, hab, haΘ, haa⟩ := hl a List.mem_cons_self
    have hl' := fun x hx => hl x (List.mem_cons_of_mem a hx)
    let F : W.K → ℂ := fun g => (l.map fun a => lf W i a g).prod
    obtain ⟨n, hn, hFn⟩ := prod_mem W i hM hB l fun x hx => ⟨(hl' x hx).1, fun p hp => ((hl' x hx).2.1 p).2 hp |>.2⟩
    have hFb : IsMeasurableBounded F := measurableBounded_of_mem_compactLengthSpace W i hFn
    have hb2 : ∀ x ∈ l, ∀ p, ‖x p‖ ≤ 2 * |M| * (nm p : ℝ) ^ (-c.ϑ) := fun x hx p =>
      ((hl' x hx).2.1 p).1.trans (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self M, abs_nonneg M]) (by positivity))
    have hball : ∀ s : ℂ, ‖s‖ ≤ Y ^ (c.ϑ / 2) → ∀ p, ‖(Θ + s • a) p‖ ≤ 2 * |M| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
      intro s hs p
      have hn2 : (2 : ℝ) ≤ nm p := by exact_mod_cast ((hM B.toPlaces hB).1 p).2.2.2
      have hq : 0 ≤ (nm p : ℝ) ^ (-c.ϑ / 2) := by positivity
      have h1 : ‖Θ p‖ ≤ |M| * (nm p : ℝ) ^ (-c.ϑ / 2) := (hΘb p).trans (mul_le_mul_of_nonneg_right (le_abs_self M) hq)
      have h2 : ‖s • a p‖ ≤ |M| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
        by_cases hp : a p = 0
        · simp only [hp, smul_zero, norm_zero]; positivity
        rw [norm_smul]
        calc ‖s‖ * ‖a p‖ ≤ (nm p : ℝ) ^ (c.ϑ / 2) * (|M| * (nm p : ℝ) ^ (-c.ϑ)) := by
              refine mul_le_mul (hs.trans (Real.rpow_le_rpow (by linarith) ((hab p).2 hp).1.le (by linarith)))
                ((hab p).1.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))) (norm_nonneg _) (by positivity)
          _ = _ := by
              rw [mul_left_comm, ← Real.rpow_add (by linarith)]; congr 2; ring
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      ring
    have hnear : ∀ s : ℂ, ‖s‖ ≤ 1 →
        ‖G W i F (Θ + s • a) - G W i 1 (Θ + s • a) * wk (Θ + s • a) l‖ ≤ K * (2 * L) ^ r * Y ^ (-c.ϑ / 2) := by
      intro s hs
      refine hK i Y (2 * L) _ l hY (by linarith) hlr (fin_add hΘ (fin_smul s ha))
        (hball s (hs.trans (Real.one_le_rpow hY (by linarith)))) fun x hx =>
          ⟨(hl' x hx).1, fun p => ⟨hb2 x hx p, ((hl' x hx).2.1 p).2⟩, ?_,
            fun x' hx' => ((hl' x hx).2.2.2 x' (List.mem_cons_of_mem _ hx')).trans (by linarith)⟩
      rw [pr_add_right₂ (hl' x hx).1, pr_smul_right₂]
      refine (norm_add_le _ _).trans ((add_le_add (hl' x hx).2.2.1 ?_).trans_eq (two_mul L).symm)
      rw [norm_mul]
      exact (mul_le_mul hs ((hl' x hx).2.2.2 a List.mem_cons_self) (norm_nonneg _) zero_le_one).trans_eq (one_mul L)
    obtain ⟨dF, eF⟩ := G_deriv W i hM hB hFb hΘ ha
    obtain ⟨d1, -⟩ := G_deriv W i hM hB (IsMeasurableBounded.const (1 : ℂ)) hΘ ha
    change Differentiable ℂ fun s : ℂ => G W i 1 (Θ + s • a) at d1
    have dw : Differentiable ℂ fun s : ℂ => wk (Θ + s • a) l := by
      intro s₀
      have := (hasDerivAt_wk hM hB (Θ + s₀ • a) a l fun x hx => (hl' x hx).1).differentiableAt
      have h2 : DifferentiableAt ℂ (fun s : ℂ => wk (Θ + s₀ • a + (s - s₀) • a) l) s₀ := by
        exact DifferentiableAt.comp (f := fun s : ℂ => s - s₀) s₀ (by simpa using this) (by fun_prop)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [sub_smul]; congr 1; abel
    let E : ℂ → ℂ := fun s => G W i F (Θ + s • a) - G W i 1 (Θ + s • a) * wk (Θ + s • a) l
    have dE : ‖deriv E 0‖ ≤ K * (2 * L) ^ r * Y ^ (-c.ϑ / 2) := by
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (dF.sub (d1.mul dw)).diffContOnCl
        fun s hs => hnear s ?_).trans_eq (div_one _)
      simpa using (mem_sphere_iff_norm.1 hs).le
    have hR : 0 < Y ^ (c.ϑ / 2) := Real.rpow_pos_of_pos (by linarith) _
    have hG1 : ∀ s : ℂ, ‖s‖ ≤ Y ^ (c.ϑ / 2) → ‖G W i 1 (Θ + s • a)‖ ≤ |K1| := fun s hs => by
      have := (hK1 i).1 (Θ + s • a) (hball s hs)
      rw [(hmean i 1 le_rfl 1 (one_mem W i)).1 _ (fin_add hΘ (fin_smul s ha))] at this
      exact this.trans (le_abs_self _)
    have dd1 : ‖deriv (fun s : ℂ => G W i 1 (Θ + s • a)) 0‖ ≤ |K1| * Y ^ (-c.ϑ / 2) := by
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR d1.diffContOnCl
        fun s hs => hG1 s ?_).trans_eq ?_
      · simpa using (mem_sphere_iff_norm.1 hs).le
      · rw [neg_div, Real.rpow_neg (by linarith)]; exact div_eq_mul_inv _ _
    have hwk : HasDerivAt (fun s : ℂ => wk (Θ + s • a) l) (pk l fun x r => pr a x * wk Θ r) 0 :=
      hasDerivAt_wk hM hB Θ a l fun x hx => (hl' x hx).1
    have hwl : ‖wk Θ l‖ ≤ r.factorial * L ^ r := (norm_wk_le hL l fun x hx => ⟨(hl' x hx).2.2.1,
      fun y hy => (hl' x hx).2.2.2 y (List.mem_cons_of_mem _ hy)⟩).trans
        (mul_le_mul (by exact_mod_cast Nat.factorial_le hlr) (pow_le_pow_right₀ hL hlr) (by positivity) (by positivity))
    have key : G W i (fun g => lf W i a g * F g) Θ - G W i 1 Θ * wk Θ (a :: l) =
        pr a Θ * E 0 + deriv E 0 + deriv (fun s : ℂ => G W i 1 (Θ + s • a)) 0 * wk Θ l := by
      have h2 : deriv E 0 = deriv (fun s : ℂ => G W i F (Θ + s • a)) 0 -
          (deriv (fun s : ℂ => G W i 1 (Θ + s • a)) 0 * wk Θ l +
            G W i 1 Θ * pk l fun x r => pr a x * wk Θ r) := by
        have hh : HasDerivAt E _ 0 := ((dF 0).hasDerivAt).sub ((d1 0).hasDerivAt.mul hwk)
        rw [hh.deriv]; simp
      rw [h2, eF, wk_cons_eq_add_pk]
      simp only [E, zero_smul, add_zero]
      ring
    simp only [List.map_cons, List.prod_cons]
    change ‖G W i (fun g => lf W i a g * F g) Θ - _‖ ≤ _
    rw [key]
    refine (norm_add₃_le ..).trans ((add_le_add (add_le_add (?_ : _ ≤ L * (K * (2 * L) ^ r * Y ^ (-c.ϑ / 2))) dE)
      (?_ : _ ≤ |K1| * Y ^ (-c.ϑ / 2) * (r.factorial * L ^ r))).trans ?_)
    · rw [norm_mul]
      exact mul_le_mul haΘ (hnear 0 (by simp)) (norm_nonneg _) (by linarith)
    · rw [norm_mul]
      exact mul_le_mul dd1 hwl (norm_nonneg _) (by positivity)
    · rw [mul_pow]
      have e1 : L * (K * (2 ^ r * L ^ r) * Y ^ (-c.ϑ / 2)) = K * 2 ^ r * L ^ (r + 1) * Y ^ (-c.ϑ / 2) := by ring
      have e2 : K * (2 ^ r * L ^ r) * Y ^ (-c.ϑ / 2) ≤ K * 2 ^ r * L ^ (r + 1) * Y ^ (-c.ϑ / 2) := by
        rw [← mul_assoc K]; gcongr
      have e3 : |K1| * Y ^ (-c.ϑ / 2) * (r.factorial * L ^ r) ≤ |K1| * r.factorial * L ^ (r + 1) * Y ^ (-c.ϑ / 2) := by
        calc _ = |K1| * r.factorial * L ^ r * Y ^ (-c.ϑ / 2) := by ring
          _ ≤ _ := by gcongr
      have : 0 ≤ K * 2 ^ r * L ^ (r + 1) * Y ^ (-c.ϑ / 2) := by positivity
      linarith

theorem wick_main : MeanValueTheory.Wick := by
  rintro ⟨⟨hM, -, hP, -, hMe, -, -⟩, -⟩ B c W hW hB M r
  obtain ⟨K, hK0, hK⟩ := wick_fin W hM hP hMe c hW hB r M
  refine ⟨K, fun i Y L Θ l hY hL hlen hΘ hl => ?_⟩
  obtain ⟨hϑ, hmean⟩ := hMe B c W hB hW
  obtain ⟨K1, hK1⟩ := hW.l32 M
  obtain ⟨n, hn, hFn⟩ := prod_mem W i hM hB l fun x hx => ⟨(hl x hx).1, fun p hp => ((hl x hx).2.1 p).2 hp |>.2⟩
  have t1 := (((hK1 i).2 n hn _ hFn).1.tendsto_at (x := Θ) hΘ)
  have t2 := (((hK1 i).2 1 le_rfl 1 (one_mem W i)).1.tendsto_at (x := Θ) hΘ)
  rw [wick_eq Θ r l hlen]
  refine le_of_tendsto ((t1.sub (t2.mul_const (wk Θ l))).norm) ?_
  have hev : ∀ᶠ t : ℕ in atTop, ∀ a ∈ l, pr a (part 0 (t : ℝ) Θ) = pr a Θ := by
    have := (l.toFinset.eventually_all).2 fun a ha => eventually_pr_part_eq hM hB (hl a (List.mem_toFinset.1 ha)).1 Θ
    filter_upwards [this] with t ht a ha using ht a (List.mem_toFinset.2 ha)
  filter_upwards [hev] with t ht
  have := hK i Y L (part 0 (t : ℝ) Θ) l hY hL hlen (fin_part hM hB _ Θ)
    (fun p => (part_norm _ Θ p).trans (hΘ p)) fun a ha =>
      ⟨(hl a ha).1, (hl a ha).2.1, (ht a ha).symm ▸ (hl a ha).2.2.1, (hl a ha).2.2.2⟩
  rw [wk_congr_of_pr_eq l ht] at this
  exact this

end ArtinGaloisProofs.A6Wick
