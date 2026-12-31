import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.PairQuotient
set_option autoImplicit false
open Complex Filter Topology Metric Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContinuationQuotient
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation

variable {B : Base}

theorem some_mem_of_rank_le {R : ℕ} {π : B.Form} (h : B.rank π ≤ R) : some π ∈ BoundedRankForms B R := ⟨π, rfl, h⟩

theorem sumAt {R : ℕ} (hB : BaseHypotheses B R) {ψ : Option B.Form} (h : ψ ∈ BoundedRankForms B R ∪ Yφ B) : SumAt (dt B ψ) :=
  hB.2.2.2 ψ h

theorem testFormSet_subset_union {R : ℕ} {Y : Set (Option B.Form)} (hY : IsFormClass₂ B R Y) : Y ⊆ BoundedRankForms B R ∪ Yφ B := by
  rcases hY with rfl | rfl
  · exact Set.subset_union_left
  · exact Set.subset_union_right

theorem cont_of (hb : ∀ p : B.P, bar (bar p) = p) {R : ℕ} (hB : BaseHypotheses B R) {p : ℂ[X]} {Y Y' : Set (Option B.Form)}
    (hY : IsFormClass₂ B R Y) (hY' : IsFormClass₂ B R Y') (hc : Clears p Y Y') {ψ ψ' : Option B.Form} (hψ : ψ ∈ Y) (hψ' : ψ' ∈ Y') :
    ∃ G, Cont (dt B ψ) (dt B ψ') G := by
  obtain ⟨hp, γ, hγ, C, hS⟩ := hc
  obtain ⟨K, h0⟩ := hS ∅
  obtain ⟨G, hG, hGe, -⟩ := h0 ψ hψ ψ' hψ'
  simp only [off_empty] at hGe
  exact ⟨_, fn_cont ⟨hB.1, hb, hp, hγ, sumAt hB (testFormSet_subset_union hY hψ), sumAt hB (testFormSet_subset_union hY' hψ'), hG, hGe⟩⟩

theorem diag_bd (hb : ∀ p : B.P, bar (bar p) = p) {R : ℕ} (hB : BaseHypotheses B R)
    (hL : Clears (B := B) (X - 1) (BoundedRankForms B R) (BoundedRankForms B R)) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ π, B.rank π ≤ R → Real.exp (∑' p, sq2 (B.dat π) x p) ≤ K * B.cond π ^ C := by
  obtain ⟨-, γ, hγ, C, hS⟩ := hL
  obtain ⟨K, h0⟩ := hS ∅
  refine ⟨max K 0 * 2 ^ max C 0 / x, 2 * max C 0, div_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) hx.le,
    by positivity, fun π hπ => ?_⟩
  obtain ⟨G, -, hGe, hGb⟩ := h0 _ (some_mem_of_rank_le hπ) _ (some_mem_of_rank_le hπ)
  simp only [off_empty] at hGe
  have h1 : 1 ≤ B.cond π := hB.2.1 π
  have hb1 := hGb x (by simp; linarith) (by simpa using hx1)
  rw [hGe x (by simpa using hx) (by simpa using hx1), norm_mul] at hb1
  simp only [dt, cd, norm_D_diag hB.1 hb, eval_sub, eval_X, eval_one, Complex.norm_real, Real.norm_of_nonneg hx.le] at hb1
  have hx2 : x ≤ ‖exp (x : ℂ) - 1‖ := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact le_trans (by linarith [Real.add_one_le_exp x]) (le_abs_self _)
  have hbase : 1 ≤ B.cond π * B.cond π * (1 + x) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h1) (by linarith)
  have hle : B.cond π * B.cond π * (1 + x) ≤ 2 * B.cond π ^ 2 := by nlinarith
  have h2 : (B.cond π * B.cond π * (1 + x)) ^ C ≤ 2 ^ max C 0 * B.cond π ^ (2 * max C 0) := by
    refine (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left C 0)).trans ?_
    refine (Real.rpow_le_rpow (by linarith) hle (le_max_right _ _)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (B.cond π) 2, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hx, mul_comm]
  refine (mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le).trans (hb1.trans ?_)
  refine (mul_le_mul (le_max_left K 0) h2 (by positivity) (le_max_right _ _)).trans_eq ?_
  ring

theorem clears_one (hb : ∀ p : B.P, bar (bar p) = p) (hI : ClearsIndep) {R : ℕ} (hB : BaseHypotheses B R)
    (hL : Clears (B := B) (X - 1) (BoundedRankForms B R) (BoundedRankForms B R)) {p : ℂ[X]} (hc : Clears p (Yφ B) (BoundedRankForms B R))
    (ho : ∀ π G (t : ℝ), Cont B.φ (B.dat π) G → 0 ≤ meromorphicOrderAt G (t * I)) :
    Clears (1 : ℂ[X]) (Yφ B) (BoundedRankForms B R) := by
  obtain ⟨hp, γ, hγ, C, hS⟩ := hc
  obtain ⟨K, h0⟩ := hS ∅
  obtain ⟨g, hg0, hgγ, hg1, hgz⟩ := gap hp hγ
  set δ := g / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  set n := p.roots.card with hn
  set r := δ / (2 * ((n : ℝ) + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hrn : 2 * r * ((n : ℝ) + 1) = δ := by rw [hr]; field_simp
  have hrn' : 2 * r * (n : ℝ) ≤ δ := by linarith
  obtain ⟨k, hk, hkb⟩ := div_many p.roots hr0 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨K₁, C₁, hK₁, hC₁, hdiag⟩ := diag_bd hb hB hL hδ0 (by linarith)
  set Kφ := Real.exp (∑' q, sq2 B.φ δ q) with hKφ
  have hlc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hp)
  set K₂ := k * (max K 0 * 2 ^ max C 0) / ‖p.leadingCoeff‖ with hK₂
  refine (hI B R _ _ hB (Or.inr rfl) (Or.inl rfl) 1 ∅ δ (max (max C 0) C₁) one_ne_zero hδ0 ⟨K₂ + Kφ + K₁, ?_⟩).1
  rintro ψ rfl ψ' ⟨π, rfl, hπ⟩
  obtain ⟨G, hG, hGe, hGb⟩ := h0 none rfl _ (some_mem_of_rank_le hπ)
  simp only [off_empty, dt, cd, one_mul] at hGe hGb ⊢
  have hsa : SumAt B.φ := sumAt hB (ψ := none) (Or.inr rfl)
  have hsa' : SumAt (B.dat π) := sumAt hB (ψ := some π) (Or.inl (some_mem_of_rank_le hπ))
  have hP : Pair p γ B.φ (B.dat π) G := ⟨hB.1, hb, hp, hγ, hsa, hsa', hG, hGe⟩
  obtain ⟨Q, hQ, hQD, hQG⟩ := quot hP hg0 hgγ hgz fun t => ho π _ t (fn_cont hP)
  refine ⟨Q, fun z hz => hQ z (show -g < z.re by linarith [hz.1]), fun z h1 _ => by rw [hQD z h1, eval_one, one_mul],
    fun z h1 h2 => ?_⟩
  have hc1 : 1 ≤ B.cond π := hB.2.1 π
  have hb0 : 1 ≤ B.cond π * (1 + ‖z‖) := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg z])
  set b := B.cond π * (1 + ‖z‖) with hbdef
  set E := max (max C 0) C₁ with hE
  have hE0 : 0 ≤ E := hC₁.trans (le_max_right _ _)
  have hbE : 1 ≤ b ^ E := Real.one_le_rpow hb0 hE0
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hKφ0 : 0 ≤ Kφ := (Real.exp_pos _).le
  rcases le_total z.re δ with hle | hle
  · have hball : ∀ x ∈ closedBall z (2 * r * (n : ℝ)), (-g < x.re ∧ x.re < 1) ∧ ‖x‖ ≤ ‖z‖ + 1 := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have h3 := (Complex.abs_re_le_norm (x - z)).trans (hx.trans hrn')
      rw [Complex.sub_re, abs_le] at h3
      exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by linarith [norm_sub_norm_le x z]⟩
    have hmain := hkb (fun x => p.leadingCoeff * Q x) z (max K 0 * 2 ^ max C 0 * b ^ max C 0)
      (by linarith) (fun x hx => analyticAt_const.mul (hQ x (hball x hx).1.1)) fun x hx => by
        obtain ⟨⟨h3, h4⟩, h5⟩ := hball x hx
        have e : p.leadingCoeff * Q x * (p.roots.map fun ζ => exp x - ζ).prod = G x := by
          rw [← hQG x h3 h4, (IsAlgClosed.splits p).eval_eq_prod_roots]
          ring
        rw [e]
        have hbx : 1 ≤ B.cond π * (1 + ‖x‖) := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg x])
        refine (hGb x (by linarith) h4.le).trans ?_
        rw [mul_assoc]
        refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
        refine (Real.rpow_le_rpow_of_exponent_le hbx (le_max_left C 0)).trans ?_
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        refine Real.rpow_le_rpow (by linarith) ?_ (le_max_right _ _)
        rw [hbdef]; nlinarith [norm_nonneg z]
    rw [norm_mul, mul_comm, ← le_div_iff₀ hlc] at hmain
    refine hmain.trans (le_trans (b := K₂ * b ^ E) ?_ ?_)
    · calc _ = K₂ * b ^ max C 0 := by rw [hK₂]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb0 (le_max_left _ _)) hK₂0
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [hQD z (by linarith)]
    refine (norm_D hB.1 hb hsa hsa' hδ0 hle).trans ?_
    have h3 : Real.exp (∑' q, sq2 (B.dat π) δ q) ≤ K₁ * b ^ E := by
      refine (hdiag π hπ).trans (mul_le_mul_of_nonneg_left ?_ hK₁)
      refine (Real.rpow_le_rpow (by linarith) ?_ hC₁).trans (Real.rpow_le_rpow_of_exponent_le hb0 (le_max_right _ _))
      rw [hbdef]; nlinarith [norm_nonneg z]
    rw [add_mul, add_mul, ← hKφ]
    have h4 : Kφ ≤ Kφ * b ^ E := le_mul_of_one_le_right hKφ0 hbE
    linarith [mul_nonneg hK₂0 (le_trans zero_le_one hbE)]

theorem clears_phi (hLast : Last) {R : ℕ} (hB : BaseHypotheses B R) (hE : HankelTransformEstimate B (Yφ B) 0) :
    Clears (1 : ℂ[X]) (Yφ B) (Yφ B) := by
  obtain ⟨S, r, γ, K, hγ, -, hprod⟩ := hE
  set h := hh B 0 with hhdef
  have h1 : 1 ≤ h := by rw [hhdef, hh]; omega
  have hne : h ≠ 0 := by omega
  have key := hLast B R r (Yφ B) S (γ / h) (max K 1) 1 hB (Or.inr rfl) (by positivity) (by simp) ?_
  · simpa [Polynomial.reverse] using key
  rintro ψ rfl η b j ⟨hη1, hη2, hη3⟩
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) (hη3 0 (Nat.zero_le _) 0)
  have hcast : (1 : ℝ) ≤ (h : ℕ) := by exact_mod_cast h1
  have h2 := hprod false (fun _ => none) (fun _ => η) (fun _ => b) j (fun _ => rfl)
    fun _ => ⟨rfl, hη1, hη2.trans (Set.Icc_subset_Icc (by linarith) hcast), hη3⟩
  simp only [ss, Bool.false_eq_true, if_false, dt, cd, one_mul, Int.cast_natCast, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, norm_pow] at h2
  have hp1 : pmul 1 (fun j : ℕ => SmoothedCoefficientSum (off S B.φ) (off S B.φ) η (j : ℝ)) j = SmoothedCoefficientSum (off S B.φ) (off S B.φ) η (j : ℝ) := by
    simp [pmul, Polynomial.coeff_one]
  simp only [dt, cd, one_mul]
  rw [hp1]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hne).1 (h2.trans ?_)
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (h : ℝ) * (-(γ / h) * j) = -γ * j by field_simp]
  exact mul_le_mul_of_nonneg_right ((le_max_left K 1).trans (le_self_pow₀ (le_max_right _ _) hne)) (Real.exp_pos _).le

theorem order_zero {p : ℂ[X]} (hc : Clears p (Yφ B) (Yφ B)) (hp : p = 1) {G : ℂ → ℂ} (hG : Cont B.φ B.φ G) :
    0 ≤ meromorphicOrderAt G 0 := by
  subst hp
  obtain ⟨-, γ, hγ, C, hS⟩ := hc
  obtain ⟨K, h0⟩ := hS ∅
  obtain ⟨G₁, hG₁, hG₁e, -⟩ := h0 none rfl none rfl
  simp only [off_empty, dt, eval_one, one_mul] at hG₁e
  obtain ⟨⟨U, -, hU, hmU⟩, hGe⟩ := hG
  have ha : AnalyticAt ℂ G₁ 0 := hG₁ 0 (by simp; linarith)
  have hm : MeromorphicAt (G - G₁) 0 := (hmU 0 (hU (by simp))).sub ha.meromorphicAt
  rcases hm.eventually_eq_zero_or_eventually_ne_zero with h | h
  · rw [meromorphicOrderAt_congr (h.mono fun x hx => sub_eq_zero.1 hx)]
    exact ha.meromorphicOrderAt_nonneg
  · exfalso
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
      · exact (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun x hx => by simpa using (ne_of_gt (show (0 : ℝ) < x from hx))
    obtain ⟨x, hx1, hx2, hx3⟩ := ((ht.eventually h).and ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
      ((eventually_le_nhds (one_pos (α := ℝ))).filter_mono nhdsWithin_le_nhds))).exists
    have hx2' : (0 : ℝ) < x := hx2
    exact hx1 (by simp [Pi.sub_apply, hGe _ (show 0 < ((x : ℝ) : ℂ).re by simpa using hx2'), hG₁e _ (show 0 < ((x : ℝ) : ℂ).re by simpa using hx2') (by simpa using hx3)])

end ArtinGaloisProofs.ContinuationQuotient

open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.ContinuationQuotient in
theorem ArtinGalois.MeanValueTheory.orderZeroContinuation_holds : ArtinGalois.MeanValueTheory.ClearingConclusionReduction := by
  intro hT hI hLast hLin hHankelEstimateOfClears hyp199 B hOG
  have hMono : ArtinGalois.MeanValueSeriesProperties.Mono := hT.1.1
  have main : ∀ A₀ : ℕ, ∃ c : Consts, A₀ ≤ c.A ∧ HasArbitrarilyLargeRank B c ∧ (∀ p : B.P, bar (bar p) = p) ∧ BaseHypotheses B c.R ∧
      Clears (B := B) (Polynomial.X - 1) (BoundedRankForms B c.R) (BoundedRankForms B c.R) ∧ ∃ p, Clears p (Yφ B) (BoundedRankForms B c.R) := by
    intro A₀
    obtain ⟨c, hc, hW⟩ := hOG (max A₀ ⌈2 * A₁ B / ε₁ B + 1⌉₊)
    have hTall : HasArbitrarilyLargeRank B c :=
      ⟨le_trans (Nat.le_ceil _) (Nat.cast_le.2 ((le_max_right _ _).trans hc)), hW⟩
    obtain ⟨W, -, hA, -⟩ := hW 0
    obtain ⟨hB, hL⟩ := hLin B c W hA
    exact ⟨c, (le_max_left _ _).trans hc, hTall, fun p => ((hMono B.toPlaces hA.pl).1 p).1, hB, hL,
      hyp199 B c _ _ hTall (Or.inl rfl) hL⟩
  refine ⟨?_, fun π => ?_, fun ho G hG => ?_⟩
  · obtain ⟨c, -, hTall, hb, hB, -, p, hp⟩ := main 0
    obtain ⟨p', hp'⟩ := hyp199 B c _ p hTall (Or.inr rfl) hp
    exact cont_of hb hB (Or.inr rfl) (Or.inr rfl) hp' (ψ := none) (ψ' := none) rfl rfl
  · obtain ⟨c, hA, -, hb, hB, -, p, hp⟩ := main (B.rank π)
    exact cont_of hb hB (Or.inr rfl) (Or.inl rfl) hp (ψ := none) rfl (some_mem_of_rank_le (π := π) (by unfold Consts.R; omega))
  · obtain ⟨c, -, hTall, hb, hB, hL, p, hp⟩ := main 0
    have h1 := clears_one hb hI hB hL hp ho
    have hE := hHankelEstimateOfClears B c _ 1 hTall (Or.inr rfl) h1
    rw [Polynomial.natDegree_one] at hE
    exact order_zero (clears_phi hLast hB hE) rfl hG
