import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.AbsoluteConvergence
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorAbsoluteConvergence
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

section world
variable {B : Base} {c : Consts} {W : TowerWithFamilies B} (M : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c)
include M hW

lemma pairingSummableBounded_shift_dat {q F η : ℝ} (hq : 0 ≤ q) (hF : 0 ≤ F)
    (a : B.P → ℂ) (ha : Summable (fun p => ‖a p‖ ^ 2) ∧ nsq a ≤ q)
    (π : B.Form) (hd : Summable (fun p => ‖sh (W.dat π) (η : ℂ) p‖ ^ 2) ∧ nsq (sh (W.dat π) (η : ℂ)) ≤ q)
    (w : ℂ) (d : ℝ) (hw : η - d ≤ w.re) (hsupp : ∀ p, a p ≠ 0 → (nm p : ℝ) ^ d ≤ F) :
    PairingSummableBounded a (sh (W.dat π) w) (F * q) := by
  have hle : ∀ p, ‖sh a (w - η) p‖ ^ 2 ≤ F ^ 2 * ‖a p‖ ^ 2 := by
    intro p
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_sh M hW.pl]
    by_cases h : a p = 0
    · simp [h]
    · rw [mul_comm F]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hsupp p h)) (norm_nonneg _)
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_nm₂ M hW.pl p]) ?_
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
  have hs : Summable fun p => ‖sh a (w - η) p‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun p => by positivity) hle (ha.1.mul_left _)
  have hn : nsq (sh a (w - η)) ≤ F ^ 2 * q := by
    refine le_trans (hs.tsum_le_tsum hle (ha.1.mul_left _)) ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ha.2 (sq_nonneg F)
  obtain ⟨hsum, hbd⟩ := (M B.toPlaces hW.pl).2.2.2.2.2.2.1 _ _ hs hd.1
  constructor
  · have h1 := hsum.of_norm
    simp only [term_split M hW.pl, sub_add_cancel] at h1
    simp only [sh_bar M hW.pl, ← mul_assoc]
    exact h1
  · have e : pr a (sh (W.dat π) w) = pr (sh a (w - η)) (sh (W.dat π) (η : ℂ)) := by
      have h0 := pairing_shift_shift_eq_of_add_eq M hW.pl a (W.dat π) (z₁ := 0) (z₂ := w) (z₁' := w - η) (z₂' := (η : ℂ)) (by ring)
      rwa [sh_zero] at h0
    rw [e]
    have h2 : nsq (sh a (w - η)) * nsq (sh (W.dat π) (η : ℂ)) ≤ (F ^ 2 * q) * q :=
      mul_le_mul hn hd.2 (tsum_nonneg fun p => by positivity) (by positivity)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hF hq) (two_ne_zero)).1 (by nlinarith [hbd, h2])

lemma pairingSummableBounded_shift_J {i : W.Fam} {q F η : ℝ} (hq : 0 ≤ q) (hF : 0 ≤ F)
    (a : B.P → ℂ) (ha : Summable (fun p => ‖a p‖ ^ 2) ∧ nsq a ≤ q)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (η : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (η : ℂ)) ≤ q)
    (α : ℂ) (d : ℝ) (hsupp : ∀ p, a p ≠ 0 → (nm p : ℝ) ^ d ≤ F) (l : List (Ptc B))
    (hl : ∀ b ∈ l, W.Pool c i b.1 ∧ η - d + |b.2.re| ≤ α.re) :
    PairingSummableBounded a (sh (W.J l) α) (l.length * (2 * (F * q))) := by
  induction l with
  | nil =>
    have e : sh (W.J []) α = (0 : B.P → ℂ) := by
      funext p
      simp [sh, J_nil]
    rw [e]
    simpa using (pairingSummableBounded_zero_right a).1
  | cons x l ih =>
    obtain ⟨hx, hx'⟩ := hl x (List.mem_cons_self ..)
    have b1 := neg_abs_le x.2.re
    have b2 := le_abs_self x.2.re
    have P1 := pairingSummableBounded_shift_dat (η := η) M hW hq hF a ha _ (hd _ (pool_star hW hx)) (α + -x.2) d
      (by simp; linarith) hsupp
    have P2 := pairingSummableBounded_shift_dat (η := η) M hW hq hF a ha _ (hd _ hx) (α + x.2) d (by simp; linarith) hsupp
    have Q := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have R := (pairingSummableBounded_add_right (pairingSummableBounded_sub_right P1 P2).1 Q).1
    have e : sh (W.chg x) α = sh (W.dat (B.star x.1)) (α + -x.2) - sh (W.dat x.1) (α + x.2) := by
      rw [← sh_sh M hW.pl, ← sh_sh M hW.pl, ← sh_sub']
      rfl
    rw [J_cons, sh_add', e]
    refine ⟨R.1, R.2.trans ?_⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

lemma chg_bound {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ))
    (α : ℂ) (p : B.P) (l : List (Ptc B))
    (hl : ∀ b ∈ l, B.rank b.1 ≤ c.R ∧ |b.2.re| ≤ α.re + c.ϑ / 2) :
    ‖sh (W.J l) α p‖ ≤ l.length * (2 * K) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  have hn : (1 : ℝ) ≤ (nm p : ℝ) := by linarith [two_le_nm₂ M hW.pl p]
  have one : ∀ π, B.rank π ≤ c.R → ∀ w : ℂ, -(c.ϑ / 2) ≤ w.re →
      ‖sh (W.dat π) w p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro π hπ w hw
    rw [norm_sh M hW.pl]
    have h1 : ‖W.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) := by
      simp only [TowerWithFamilies.dat, off]
      split_ifs
      · rw [norm_zero]
        positivity
      · exact hb π hπ p
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [mul_assoc, ← Real.rpow_add (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hK
  induction l with
  | nil => simp [sh, J_nil]
  | cons x l ih =>
    obtain ⟨hx, hx'⟩ := hl x (List.mem_cons_self ..)
    have b1 := neg_abs_le x.2.re
    have b2 := le_abs_self x.2.re
    have Q := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have h1 := one (B.star x.1) (by rw [(hW.a4.star x.1).2.1]; exact hx) (α + -x.2) (by simp; linarith)
    have h2 := one x.1 hx (α + x.2) (by simp; linarith)
    have e : sh (W.chg x) α = sh (W.dat (B.star x.1)) (α + -x.2) - sh (W.dat x.1) (α + x.2) := by
      rw [← sh_sh M hW.pl, ← sh_sh M hW.pl, ← sh_sub']
      rfl
    rw [J_cons, sh_add', e, Pi.add_apply, Pi.sub_apply]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) Q).trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end world

theorem fLeg_proof : ArtinGalois.FactorConvergenceClaims.LegSizeBounds := by
  intro hT B c W hW nB
  have M : ArtinGalois.MeanValueSeriesProperties.Mono := hT.1.1
  obtain ⟨⟨K₁, hK₁⟩, hsm, -⟩ := hT.2.2.2.2.2.1 B c W hW nB
  have hA : (1 : ℝ) ≤ c.A := by exact_mod_cast hW.A1.1
  refine ⟨fun ε hε => ?_, ?_⟩
  · set F₀ : ℝ := Real.exp (3 * c.A * W.N) with hF₀
    have hF₀p : 0 < F₀ := Real.exp_pos _
    obtain ⟨T₁, hT₁⟩ := dat_small hW (δ := ε / (4 * F₀)) (by positivity)
    obtain ⟨K₀, T₂, hK₀, hT₂⟩ := hsm (ε / (4 * F₀)) (by positivity)
    refine ⟨1, max T₁ T₂, one_pos, fun i hi a ha hsupp α ξ x hx => ?_⟩
    obtain ⟨hL, hd⟩ := hT₁ i ((le_max_left _ _).trans hi)
    obtain ⟨-, -, hn⟩ := hT₂ i ((le_max_right _ _).trans hi) a ha
    have hT0 : 0 < W.T i := by linarith [hW.T1 i]
    have hι : 0 < W.ι i := div_pos one_pos (by linarith)
    have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith [hW.T1 i])
    have hpart : part 0 (W.X i ^ c.A) a = a := by
      funext p
      simp only [part]
      split_ifs with h
      · rfl
      · refine (hsupp p ?_).symm
        by_contra h'
        exact h ⟨by linarith [two_le_nm₂ M hW.pl p], not_lt.1 h'⟩
    rw [hpart] at hn
    have hfin : (Function.support a).Finite := by
      refine ((M B.toPlaces hW.pl).2.1 (W.X i ^ c.A)).1.subset fun p hp => ?_
      by_contra h'
      exact hp (hsupp p (not_le.1 h'))
    have hs : Summable fun p => ‖a p‖ ^ 2 := by
      refine summable_of_hasFiniteSupport ?_
      refine hfin.subset fun p hp => ?_
      intro h0
      simp [h0] at hp
    have hF : ∀ p, a p ≠ 0 → (nm p : ℝ) ^ (3 * W.ι i) ≤ F₀ := by
      intro p hp
      have h' : (nm p : ℝ) ≤ W.X i ^ c.A := by
        by_contra h'
        exact hp (hsupp p (not_le.1 h'))
      refine (Real.rpow_le_rpow (by positivity) h' (by positivity)).trans (le_of_eq ?_)
      rw [Real.rpow_def_of_pos (by positivity), hF₀, TowerWithFamilies.X, Real.log_pow, Real.log_pow]
      congr 1
      change (c.A : ℝ) * ((W.N : ℝ) * W.𝓛 i) * (3 * (1 / W.𝓛 i)) = _
      field_simp
    set q : ℝ := ε / (4 * F₀) * W.𝓛 i with hqdef
    have hq : 0 ≤ q := by positivity
    have hlen : ((kindPointMembers ξ).length : ℝ) ≤ 2 := by exact_mod_cast length_members_le_two ξ
    have hqF : 4 * (F₀ * q) = ε * W.𝓛 i := by
      rw [hqdef]
      field_simp
    have hTe : W.T i ^ ε = Real.exp (ε * W.𝓛 i) := by
      rw [Real.rpow_def_of_pos hT0, mul_comm]
      rfl
    have hmain : ∀ y : ℝ, 0 ≤ y → x ≤ α.re + 2 * W.ι i + y → ∀ G : ℝ, 0 ≤ G →
        (∀ p, a p ≠ 0 → (nm p : ℝ) ^ y ≤ G) →
        PairingSummableBounded a (sh (chG W ξ) α) (ε * W.𝓛 i * G) := by
      intro y hy hxy G hG hyG
      have h := pairingSummableBounded_shift_J M hW (q := q) (F := F₀ * G) (η := W.ι i) hq (by positivity) a ⟨hs, hn⟩
        (fun π hπ => hd π hπ _ (by linarith)) α (3 * W.ι i + y)
        (fun p hp => by
          rw [Real.rpow_add (by linarith [two_le_nm₂ M hW.pl p])]
          exact mul_le_mul (hF p hp) (hyG p hp) (by positivity) hF₀p.le)
        (kindPointMembers ξ) (fun b hb => ⟨(hx b hb).1, by linarith [(hx b hb).2]⟩)
      refine ⟨h.1, h.2.trans ?_⟩
      refine (mul_le_mul_of_nonneg_right hlen (by positivity)).trans (le_of_eq ?_)
      rw [← hqF]
      ring
    have hle : ε * W.𝓛 i ≤ W.T i ^ ε := by
      rw [hTe]
      linarith [Real.add_one_le_exp (ε * W.𝓛 i)]
    refine ⟨fun hx0 => ?_, fun y hy hxy hsupp2 => ?_⟩
    · have P := hmain 0 le_rfl (by linarith) 1 zero_le_one (fun p _ => by simp)
      rw [mul_one] at P
      refine ⟨by linarith [P.2], ?_⟩
      have e : pr (sh a α) (chG W ξ) = pr a (sh (chG W ξ) α) := by
        simp only [pr, sh_bar M hW.pl]
        simp only [sh]
        congr 1
        funext p
        ring
      rw [src, D, e, Complex.norm_exp, one_mul, hTe, Real.exp_le_exp]
      exact (Complex.re_le_norm _).trans P.2
    · have P := hmain y hy hxy (W.X i ^ (y / 2)) (by positivity) fun p hp => by
        have h' : (nm p : ℝ) ≤ W.X i ^ (1 / 2 : ℝ) := by
          by_contra h'
          exact hp (hsupp2 p (not_le.1 h'))
        refine (Real.rpow_le_rpow (by positivity) h' hy).trans (le_of_eq ?_)
        rw [← Real.rpow_mul (by linarith)]
        ring_nf
      rw [one_mul]
      exact P.2.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · obtain ⟨K₂, hb, -⟩ := hW.a4.b41
    refine ⟨|K₁| + c.R * (4 * |K₂|), fun i m ξ α a hm ha hin p => ?_⟩
    have hn : (1 : ℝ) ≤ (nm p : ℝ) := by linarith [two_le_nm₂ M hW.pl p]
    have hϑ : (0 : ℝ) < c.ϑ := div_pos one_pos (by positivity)
    have hpow : (nm p : ℝ) ^ (-c.ϑ) ≤ (nm p : ℝ) ^ (-c.ϑ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have h1 : ‖a p‖ ≤ |K₁| * (nm p : ℝ) ^ (-c.ϑ / 2) :=
      (hK₁ i a ha p).trans (mul_le_mul (le_abs_self _) hpow (by positivity) (abs_nonneg _))
    have h2 : ∀ k, ‖sh (chG W (ξ k)) (α k) p‖ ≤ 4 * |K₂| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
      intro k
      obtain ⟨x, hx, hx'⟩ := hin k
      refine (chg_bound M hW (abs_nonneg K₂)
        (fun π hπ q => (hb π hπ q).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (α k) p (kindPointMembers (ξ k)) (fun b hb' => ⟨(hx b hb').1.1, by linarith [(hx b hb').2]⟩)).trans ?_
      have hlen : ((kindPointMembers (ξ k)).length : ℝ) ≤ 2 := by exact_mod_cast length_members_le_two (ξ k)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [abs_nonneg K₂]
    rw [Pi.add_apply, Finset.sum_apply]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add h1 ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => h2 k).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm' : (m : ℝ) ≤ c.R := by exact_mod_cast hm
    have h0 : 0 ≤ 4 * |K₂| * (nm p : ℝ) ^ (-c.ϑ / 2) := by positivity
    nlinarith

end ArtinGaloisProofs.FactorAbsoluteConvergence
