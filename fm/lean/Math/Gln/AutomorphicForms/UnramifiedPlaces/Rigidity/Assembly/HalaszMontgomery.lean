import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.ElementaryStatements

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.End
variable {P ι : Type} {d : ℕ} {Q : P → ℝ} {s B : ℝ}

theorem wt_nonneg (h1 : ∀ v, 1 ≤ Q v) (s : ℝ) (v : P) : 0 ≤ Q v ^ (-s) :=
  Real.rpow_nonneg (by linarith [h1 v]) _

theorem re_le {x y : ℂ} {a c : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ c) : |(x * conj y).re| ≤ a * c := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem pair_hasSum (h1 : ∀ v, 1 ≤ Q v) (hs : Summable fun v => Q v ^ (-s)) {f g : P → ℂ}
    (hf : ∀ v, ‖f v‖ ≤ B) (hg : ∀ v, ‖g v‖ ≤ B) :
    HasSum (fun v => (f v * conj (g v)).re * Q v ^ (-s)) (pair Q s f g) := by
  refine Summable.hasSum (Summable.of_norm_bounded (hs.mul_left (B * B)) fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (wt_nonneg h1 s v)]
  exact mul_le_mul_of_nonneg_right (re_le (hf v) (hg v)) (wt_nonneg h1 s v)

theorem pair_le (h1 : ∀ v, 1 ≤ Q v) (hs : Summable fun v => Q v ^ (-s)) {f g : P → ℂ}
    (hf : ∀ v, ‖f v‖ ≤ B) (hg : ∀ v, ‖g v‖ ≤ B) : pair Q s f g ≤ B * B * ∑' v, Q v ^ (-s) :=
  hasSum_le (fun v => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (re_le (hf v) (hg v))) (wt_nonneg h1 s v))
    (pair_hasSum h1 hs hf hg) (hs.hasSum.mul_left (B * B))

theorem halasz_montgomery_inequality (h1 : ∀ v, 1 ≤ Q v) (hs : Summable fun v => Q v ^ (-s)) {b : P → ℂ} {t : ι → P → ℂ}
    (hb : ∀ v, ‖b v‖ ≤ B) (ht : ∀ σ v, ‖t σ v‖ ≤ B) (F : Finset ι) (l : ℝ) :
    2 * l * ∑ σ ∈ F, pair Q s b (t σ) ≤ l ^ 2 * (B * B * ∑' v, Q v ^ (-s)) + ∑ σ ∈ F, ∑ τ ∈ F, pair Q s (t σ) (t τ) := by
  refine hasSum_le (fun v => ?_) ((hasSum_sum fun σ _ => pair_hasSum h1 hs hb (ht σ)).mul_left (2 * l))
    (((hs.hasSum.mul_left (B * B)).mul_left (l ^ 2)).add
      (hasSum_sum fun σ _ => hasSum_sum fun τ _ => pair_hasSum h1 hs (ht σ) (ht τ)))
  have e1 : ∑ σ ∈ F, (b v * conj (t σ v)).re * Q v ^ (-s) = (b v * conj (∑ σ ∈ F, t σ v)).re * Q v ^ (-s) := by
    rw [map_sum, Finset.mul_sum, Complex.re_sum, Finset.sum_mul]
  have e2 : ∑ σ ∈ F, ∑ τ ∈ F, (t σ v * conj (t τ v)).re * Q v ^ (-s)
      = ((∑ σ ∈ F, t σ v) * conj (∑ σ ∈ F, t σ v)).re * Q v ^ (-s) := by
    rw [map_sum, Finset.sum_mul_sum, Complex.re_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by rw [Complex.re_sum, Finset.sum_mul]
  rw [e1, e2]
  generalize (∑ σ ∈ F, t σ v) = y
  have hbb := (le_abs_self _).trans (re_le (hb v) (hb v))
  have hw := wt_nonneg h1 s v
  generalize Q v ^ (-s) = p at hw
  have : 2 * l * (b v * conj y).re ≤ l ^ 2 * (B * B) + (y * conj y).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hbb ⊢
    nlinarith [sq_nonneg (l * (b v).re - y.re), sq_nonneg (l * (b v).im - y.im),
      mul_le_mul_of_nonneg_left hbb (sq_nonneg l)]
  nlinarith [mul_le_mul_of_nonneg_right this hw]

theorem card_correlating_classes_le (h1 : ∀ v, 1 ≤ Q v) (hs : Summable fun v => Q v ^ (-s)) {b : P → ℂ} {t : ι → P → ℂ}
    (hb : ∀ v, ‖b v‖ ≤ B) (ht : ∀ σ v, ‖t σ v‖ ≤ B) {D δ L : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hL : 0 < L)
    (hP : B * B * ∑' v, Q v ^ (-s) ≤ D * L) (F : Finset ι) (hF : ∀ σ ∈ F, δ / 2 * L ≤ pair Q s b (t σ))
    (hFF : ∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → pair Q s (t σ) (t τ) ≤ δ ^ 2 / (8 * D) * L) : (F.card : ℝ) ≤ 8 * D ^ 2 / δ ^ 2 := by
  set n : ℝ := (F.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h := halasz_montgomery_inequality h1 hs hb ht F (δ * n / (2 * D))
  have hk : 0 ≤ δ ^ 2 / (8 * D) * L := by positivity
  have a1 : n * (δ / 2 * L) ≤ ∑ σ ∈ F, pair Q s b (t σ) := by
    simpa using Finset.card_nsmul_le_sum F _ _ hF
  have a2 : ∑ σ ∈ F, ∑ τ ∈ F, pair Q s (t σ) (t τ) ≤ n * (D * L + n * (δ ^ 2 / (8 * D) * L)) := by
    have : ∀ σ ∈ F, ∑ τ ∈ F, pair Q s (t σ) (t τ) ≤ D * L + n * (δ ^ 2 / (8 * D) * L) := by
      intro σ hσ
      calc _ ≤ ∑ τ ∈ F, ((if σ = τ then D * L else 0) + δ ^ 2 / (8 * D) * L) := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            split_ifs with e
            · linarith [pair_le h1 hs (ht σ) (ht τ)]
            · linarith [hFF σ hσ τ hτ e]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hσ]; simp [hn]
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul F _ _ this
  have l0 : 0 ≤ δ * n / (2 * D) := by positivity
  have a3 : 2 * (δ * n / (2 * D)) * (n * (δ / 2 * L)) ≤ (δ * n / (2 * D)) ^ 2 * (D * L) + n * (D * L + n * (δ ^ 2 / (8 * D) * L)) := by
    have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * (δ * n / (2 * D)) by positivity)
    have := mul_le_mul_of_nonneg_left hP (sq_nonneg (δ * n / (2 * D)))
    linarith
  rcases hn0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have a4 : (n * L / (8 * D)) * (n * δ ^ 2) ≤ (n * L / (8 * D)) * (8 * D ^ 2) := by
    have e : (n * L / (8 * D)) * (8 * D ^ 2) - (n * L / (8 * D)) * (n * δ ^ 2) =
      (δ * n / (2 * D)) ^ 2 * (D * L) + n * (D * L + n * (δ ^ 2 / (8 * D) * L)) - 2 * (δ * n / (2 * D)) * (n * (δ / 2 * L)) := by
      field_simp; ring
    linarith
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left a4 (by positivity)

theorem one_le_size (z : Fin d → ℂ) : 1 ≤ size z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem le_size (z : Fin d → ℂ) (i : Fin d) : ‖z i‖ ≤ size z := by
  have := Finset.single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  unfold size; linarith

theorem separate (h1 : ∀ v, 1 ≤ Q v) (hs0 : 0 ≤ s) (hs : Summable fun v => Q v ^ (-s)) (hB : 0 < B) {f : P → ℂ}
    (hf : ∀ v, ‖f v‖ ≤ B) (T : Finset P) : ∃ V : Finset P, (∀ v ∈ V, v ∉ T) ∧ ∃ η > (0 : ℝ), ∀ g : P → ℂ, (∀ v, ‖g v‖ ≤ B) →
      pair Q s g f + 2 * (B * B) * (T.card + 1) + 1 < pair Q s f f → ∃ v ∈ V, η ≤ ‖f v - g v‖ := by
  set S := ∑' v, Q v ^ (-s) with hS
  have hS0 : 0 ≤ S := tsum_nonneg (wt_nonneg h1 s)
  obtain ⟨V, hV⟩ : ∃ V : Finset P, S - 1 < ∑ v ∈ V, Q v ^ (-s) := by
    by_contra hc
    push Not at hc
    have := hs.tsum_le_of_sum_le hc
    linarith
  have hVT : S - ∑ v ∈ V \ T, Q v ^ (-s) ≤ T.card + 1 := by
    have e := Finset.sum_inter_add_sum_sdiff V T (fun v => Q v ^ (-s))
    have : ∑ v ∈ V ∩ T, Q v ^ (-s) ≤ T.card := by
      calc _ ≤ ∑ v ∈ T, Q v ^ (-s) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ => wt_nonneg h1 s v
        _ ≤ ∑ v ∈ T, (1 : ℝ) := Finset.sum_le_sum fun v _ => Real.rpow_le_one_of_one_le_of_nonpos (h1 v) (by linarith)
        _ = _ := by simp
    linarith
  refine ⟨V \ T, fun v hv => (Finset.mem_sdiff.1 hv).2, 1 / (B * (S + 1)), by positivity, fun g hg hlt => ?_⟩
  by_contra hc
  push Not at hc
  have hV0 : HasSum (fun v => if v ∈ V \ T then Q v ^ (-s) else 0) (∑ v ∈ V \ T, Q v ^ (-s)) := by
    have := hasSum_sum_of_ne_finset_zero (f := fun v => if v ∈ V \ T then Q v ^ (-s) else 0) (s := V \ T)
      (L := SummationFilter.unconditional P) (fun v hv => if_neg hv)
    rwa [Finset.sum_congr rfl fun v hv => if_pos hv] at this
  have key := hasSum_le (fun v => ?_) ((pair_hasSum h1 hs hf hf).sub (pair_hasSum h1 hs hg hf))
    ((hs.hasSum.mul_left (1 / (S + 1))).add ((hs.hasSum.sub hV0).mul_left (2 * (B * B))))
  · have : 1 / (S + 1) * S ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left hVT (show 0 ≤ 2 * (B * B) by positivity)
    linarith
  have hw := wt_nonneg h1 s v
  have e : (f v * conj (f v)).re * Q v ^ (-s) - (g v * conj (f v)).re * Q v ^ (-s) = ((f v - g v) * conj (f v)).re * Q v ^ (-s) := by
    rw [sub_mul, Complex.sub_re, sub_mul]
  rw [e]
  split_ifs with hv
  · have := (le_abs_self _).trans (re_le (hc v hv).le (hf v))
    have e2 : 1 / (B * (S + 1)) * B = 1 / (S + 1) := by field_simp
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this hw
    linarith
  · have := (le_abs_self _).trans (re_le ((norm_sub_le _ _).trans (add_le_add (hf v) (hg v))) (hf v))
    have := mul_le_mul_of_nonneg_right this hw
    have : 0 ≤ 1 / (S + 1) * Q v ^ (-s) := by positivity
    linarith

theorem factors {α : Type} [Finite α] (X : α → ι → ℂ) (E : ℕ → ℝ → ι → ℂ) (G : ℕ → ℝ → ℝ) (S : Set ℝ)
    (h : ∀ M : List α, ∀ᶠ j : ℕ in atTop, ∀ s ∈ S, Summable (fun σ => (M.map (X · σ)).prod * E j s σ) ∧
      ‖∑' σ, (M.map (X · σ)).prod * E j s σ‖ ≤ G j s) (n : ℕ) :
    ∀ M : List α, ∀ᶠ j : ℕ in atTop, ∀ s ∈ S, ∀ R ≥ (0 : ℝ), ∀ F : List (α × ℂ), F.length ≤ n → (∀ p ∈ F, ‖p.2‖ ≤ R) →
      Summable (fun σ => (F.map fun p => X p.1 σ - p.2).prod * ((M.map (X · σ)).prod * E j s σ)) ∧
      ‖∑' σ, (F.map fun p => X p.1 σ - p.2).prod * ((M.map (X · σ)).prod * E j s σ)‖ ≤ (1 + R) ^ n * G j s := by
  induction n with
  | zero =>
    intro M
    filter_upwards [h M] with j hj s hs R _ F hF _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hF)
    simpa using hj s hs
  | succ n ih =>
    intro M
    filter_upwards [h M, ih M, eventually_all.2 fun a => ih (a :: M)] with j h0 hj hj' s hs R hR F hF hFR
    have hG : 0 ≤ G j s := (norm_nonneg _).trans (h0 s hs).2
    rcases F with _ | ⟨p, F⟩
    · have := one_le_pow₀ (show 1 ≤ 1 + R by linarith) (n := n + 1)
      refine ⟨by simpa using (h0 s hs).1, ?_⟩
      have h2 := (h0 s hs).2
      simp only [List.map_nil, List.prod_nil, one_mul]
      nlinarith
    · have hF' : F.length ≤ n := by simpa using hF
      have hR' : ∀ q ∈ F, ‖q.2‖ ≤ R := fun q hq => hFR q (List.mem_cons_of_mem _ hq)
      obtain ⟨s1, b1⟩ := hj s hs R hR F hF' hR'
      obtain ⟨s2, b2⟩ := hj' p.1 s hs R hR F hF' hR'
      have e : (fun σ => ((p :: F).map fun p => X p.1 σ - p.2).prod * ((M.map (X · σ)).prod * E j s σ)) = fun σ =>
          (F.map fun p => X p.1 σ - p.2).prod * (((p.1 :: M).map (X · σ)).prod * E j s σ) -
            p.2 * ((F.map fun p => X p.1 σ - p.2).prod * ((M.map (X · σ)).prod * E j s σ)) := by
        funext σ; simp only [List.map_cons, List.prod_cons]; ring
      rw [e]
      refine ⟨s2.sub (s1.mul_left _), ?_⟩
      rw [s2.tsum_sub (s1.mul_left _), tsum_mul_left]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul (hFR p List.mem_cons_self) b1 (norm_nonneg _) hR
      rw [pow_succ]; linarith

theorem prod_le {β : Type} (f : β → ℂ) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) (F : List β) (hn : F.length ≤ n) (h : ∀ p ∈ F, ‖f p‖ ≤ R) :
    ‖(F.map f).prod‖ ≤ R ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ hR hn)
  clear hn
  induction F with
  | nil => simp
  | cons p F ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)) (norm_nonneg _) (by linarith)

theorem le_prod {β : Type} (f : β → ℂ) {η : ℝ} (h0 : 0 ≤ η) (hη : η ≤ 1) (n : ℕ) (F : List β) (hn : F.length ≤ n)
    (h : ∀ p ∈ F, η ≤ ‖f p‖) : η ^ n ≤ ‖(F.map f).prod‖ := by
  refine le_trans (pow_le_pow_of_le_one h0 hη hn) ?_
  clear hn
  induction F with
  | nil => simp
  | cons p F ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)) (by positivity) (norm_nonneg _)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.End
