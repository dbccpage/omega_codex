import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.TailPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.SourceFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base}

lemma rpow_pair {x a e : ℝ} (hx : 1 ≤ x) (ha : a ≤ e) : x ^ a ≤ x ^ e := Real.rpow_le_rpow_of_exponent_le hx ha

lemma couple_re (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (hAx : W.Ax c) {π π' : B.Form} {z : ℂ}
    (h : Couple W c i π π' z) : z.re ≤ 0 := by
  by_contra hz
  obtain ⟨hne, h1, h2, h0, -⟩ := h
  have := hAx.a4.eq π π' h1.1 h2.1 z (lt_of_not_ge hz)
  rw [DL, if_neg hne, h0] at this
  exact exp_ne_zero _ this.symm

def GoodList (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (l : List (Ptc B)) : Prop :=
  l.length ≤ 2 ∧ ∀ e ∈ l, W.Pool c i e.1 ∧ -2 * W.ι i ≤ e.2.re

lemma star_pool (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (hAx : W.Ax c) {π : B.Form} (h : W.Pool c i π) :
    W.Pool c i (B.star π) := by
  obtain ⟨-, h1, h2, -⟩ := hAx.a4.star π
  exact ⟨h1 ▸ h.1, h2 ▸ h.2⟩

lemma good_half (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (hAx : W.Ax c) (hL : 1 ≤ W.𝓛 i) {M : Set B.Form}
    {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) {h : KindPoint B → List (Ptc B)} (hh : IsHalf h) (τ : ℝ) :
    GoodList W c i (h (pt W i M κ τ)) := by
  have hι : 0 ≤ W.ι i := by unfold TowerWithFamilies.ι; positivity
  have hp : ∀ k : ℕ, 1 ≤ k → W.𝓛 i ^ (-(k : ℝ)) ≤ W.ι i := by
    intro k hk
    refine le_trans (rpow_pair hL (e := -1) (by simpa using hk)) (le_of_eq ?_)
    rw [Real.rpow_neg_one, TowerWithFamilies.ι, one_div]
  have h4 : W.𝓛 i ^ (-4 : ℝ) ≤ W.ι i := by simpa using hp 4 (by norm_num)
  have h5 : W.𝓛 i ^ (-5 : ℝ) ≤ W.ι i := by simpa using hp 5 (by norm_num)
  have p4 : 0 ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have q4 : (W.𝓛 i ^ 4)⁻¹ ≤ W.ι i := by simpa using h4
  have q0 : 0 ≤ (W.𝓛 i ^ 4)⁻¹ := by positivity
  rcases κ with π | ⟨π, π', z⟩
  · have hs := star_pool W c i hAx (show W.Pool c i π from hκ)
    rcases hh with rfl | rfl
    · refine ⟨by simp [kindPointMembers, pt], fun e he => ?_⟩
      simp [kindPointMembers, pt] at he
      subst he
      refine ⟨hκ, ?_⟩
      simp; split_ifs <;> linarith
    · refine ⟨by simp [hmL, kindPointMembers, pt], fun e he => ?_⟩
      simp [hmL, kindPointMembers, pt] at he
      subst he
      refine ⟨hs, ?_⟩
      simp; split_ifs <;> linarith
  · obtain ⟨hc, -⟩ := hκ
    have hz := couple_re W c i hAx hc
    obtain ⟨-, h1, h2, -, hz', -⟩ := hc
    have hs := star_pool W c i hAx h1
    have hs' := star_pool W c i hAx h2
    rcases hh with rfl | rfl
    · refine ⟨by simp [kindPointMembers, pt], fun e he => ?_⟩
      simp [kindPointMembers, pt] at he
      rcases he with rfl | rfl
      · exact ⟨h1, by simp; linarith⟩
      · exact ⟨h2, by simp; linarith⟩
    · refine ⟨by simp [hmL, kindPointMembers, pt], fun e he => ?_⟩
      simp [hmL, kindPointMembers, pt] at he
      rcases he with rfl | rfl
      · exact ⟨hs, by simp; linarith⟩
      · exact ⟨hs', by simp; linarith⟩

lemma shiftedDataSum_cons (W : TowerWithFamilies B) (e : Ptc B) (r : List (Ptc B)) (q : B.P) :
    hv W (e :: r) q = sh (W.dat e.1) e.2 q + hv W r q := by simp [hv]

lemma cont_half (W : TowerWithFamilies B) (hq : ∀ p : B.P, nm p ≠ 0) (i : W.Fam) (M : Set B.Form) (κ : Kind B)
    {h : KindPoint B → List (Ptc B)} (hh : IsHalf h) (q : B.P) :
    Continuous fun τ : ℝ => hv W (h (pt W i M κ τ)) q := by
  have hc : ∀ (d : B.P → ℂ) (f : ℝ → ℂ), Continuous f → Continuous fun τ => sh d (f τ) q := by
    intro d f hf
    exact continuous_const.mul (hf.neg.const_cpow (Or.inl (by exact_mod_cast hq q)))
  rcases κ with π | ⟨π, π', z⟩ <;> rcases hh with rfl | rfl <;> simp [hv, hmL, kindPointMembers, pt] <;>
    first
      | exact hc _ _ (by fun_prop)
      | exact (hc _ _ (by fun_prop)).add (hc _ _ (by fun_prop))

lemma norm_sh (d : B.P → ℂ) (u : ℂ) {p : B.P} (hp : 0 < nm p) :
    ‖sh d u p‖ = ‖d p‖ * (nm p : ℝ) ^ (-u.re) := by
  rw [sh, norm_mul, Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re]

lemma L1_le (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (E : Env B) {e₁ : ℝ} (hY : E.Y = W.T i ^ e₁)
    (hT : 0 < W.T i) (hL : 0 < W.𝓛 i) {a : B.P → ℂ} {η : ℝ} (α : ℂ) (hα : 0 ≤ α.re)
    (hsum : Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) (hn : nsq (sh a (W.ι i / 2 : ℝ)) ≤ η)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (W.ι i / 2 : ℝ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (W.ι i / 2 : ℝ)) ≤ η) :
    ∀ r : List (Ptc B), (∀ e ∈ r, W.Pool c i e.1 ∧ -2 * W.ι i ≤ e.2.re) →
      ∑ p ∈ E.P, ‖sh a α p‖ * ‖hv W r (bar p)‖ ≤ r.length * (Real.exp (3 * e₁) * η) := by
  intro r
  induction r with
  | nil => intro; simp [hv]
  | cons e r ih =>
    intro hr
    obtain ⟨hπ, hu⟩ := hr e (by simp)
    have ih' := ih fun e' he' => hr e' (by simp [he'])
    set ι := W.ι i with hι
    have hι0 : 0 ≤ ι := by rw [hι, TowerWithFamilies.ι]; positivity
    have hM := E.hM B.toPlaces E.hB
    have hpt : ∀ p ∈ E.P, ‖sh a α p‖ * ‖sh (W.dat e.1) e.2 (bar p)‖ ≤ Real.exp (3 * e₁) *
        ((‖sh a (ι / 2 : ℝ) p‖ ^ 2 + ‖sh (W.dat e.1) (ι / 2 : ℝ) (bar p)‖ ^ 2) / 2) := by
      intro p hp
      have hpos : 0 < nm p := lt_of_lt_of_le (by norm_num) (hM.1 p).2.2.2
      have hn1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hpos
      have hnb := (hM.1 p).2.1
      have hY' : (nm p : ℝ) ^ (3 * ι) ≤ Real.exp (3 * e₁) := by
        refine le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) ((E.mem_iff_norm_le_cutoff).1 hp) (by positivity)) (le_of_eq ?_)
        rw [hY, ← Real.rpow_mul hT.le, Real.rpow_def_of_pos hT]
        congr 1
        rw [hι, TowerWithFamilies.ι]
        unfold TowerWithFamilies.𝓛 at hL ⊢
        field_simp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (show ‖sh a (ι / 2 : ℝ) p‖ * ‖sh (W.dat e.1) (ι / 2 : ℝ) (bar p)‖ ≤ _ by
          nlinarith [sq_nonneg (‖sh a (ι / 2 : ℝ) p‖ - ‖sh (W.dat e.1) (ι / 2 : ℝ) (bar p)‖)]) (Real.exp_nonneg _))
      rw [norm_sh _ _ hpos, norm_sh _ _ hpos, norm_sh _ _ (hnb.symm ▸ hpos), norm_sh _ _ (hnb.symm ▸ hpos), hnb]
      have key : (nm p : ℝ) ^ (-α.re) * (nm p : ℝ) ^ (-e.2.re) ≤
          Real.exp (3 * e₁) * ((nm p : ℝ) ^ (-(ι / 2)) * (nm p : ℝ) ^ (-(ι / 2))) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        refine le_trans (rpow_pair hn1 (e := 3 * ι + (-(ι / 2) + -(ι / 2))) (by linarith)) ?_
        rw [Real.rpow_add (by linarith : (0 : ℝ) < nm p)]
        exact mul_le_mul_of_nonneg_right hY' (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      simp only [Complex.ofReal_re]
      have := mul_le_mul_of_nonneg_left key (mul_nonneg (norm_nonneg (a p)) (norm_nonneg (W.dat e.1 (bar p))))
      nlinarith [this]
    obtain ⟨hs2, hn2⟩ := hd e.1 hπ
    have h1 : ∑ p ∈ E.P, ‖sh a (ι / 2 : ℝ) p‖ ^ 2 ≤ η :=
      le_trans (hsum.sum_le_tsum _ fun _ _ => sq_nonneg _) hn
    have h2 : ∑ p ∈ E.P, ‖sh (W.dat e.1) (ι / 2 : ℝ) (bar p)‖ ^ 2 ≤ η := by
      rw [← Finset.sum_image (f := fun q => ‖sh (W.dat e.1) (ι / 2 : ℝ) q‖ ^ 2) fun _ _ _ _ h => E.bar_inj h]
      exact le_trans (hs2.sum_le_tsum _ fun _ _ => sq_nonneg _) hn2
    have h3 : ∑ p ∈ E.P, ‖sh a α p‖ * ‖sh (W.dat e.1) e.2 (bar p)‖ ≤ Real.exp (3 * e₁) * η := by
      refine le_trans (Finset.sum_le_sum hpt) ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    refine le_trans (Finset.sum_le_sum (g := fun p =>
      ‖sh a α p‖ * ‖sh (W.dat e.1) e.2 (bar p)‖ + ‖sh a α p‖ * ‖hv W r (bar p)‖) fun p _ => ?_) ?_
    · rw [shiftedDataSum_cons, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    · rw [Finset.sum_add_distrib]
      simp only [List.length_cons, Nat.cast_succ]
      linarith

lemma ofReal_int {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) :
    ENNReal.ofReal (∫ u in (0 : ℝ)..1, f u) = ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (f u) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc (ae_of_all _ h0)

lemma meas_rng (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (κ : Kind B) : MeasurableSet (rng W c i κ) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact measurableSet_Icc
  · exact ((isClosed_le continuous_abs continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun t : ℝ => |t - z.im|) continuous_const)).measurableSet

lemma im_le (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) (d : KindPoint B → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (q : ℝ → KindPoint B → ℝ) (hq0 : ∀ u ξ, 0 ≤ q u ξ) (hd0 : ∀ ξ, 0 ≤ d ξ)
    (hqc : ∀ κ : Kind B, Continuous fun x : ℝ × ℝ => q x.1 (pt W i M κ x.2))
    (hle : ∀ κ, IsAdmissibleKind W c i M κ → ∀ τ, d (pt W i M κ τ) ≤ C * ∫ u in (0 : ℝ)..1, q u (pt W i M κ τ))
    (b : ℝ≥0∞) (hb : ∀ u ∈ Set.Ioc (0 : ℝ) 1, A6.im W c i M (q u) ≤ b) :
    A6.im W c i M d ≤ ENNReal.ofReal C * b := by
  have sp : ∀ (x : ℝ) (κ : Kind B), 0 ≤ x →
      ENNReal.ofReal (x / rho W κ) = ENNReal.ofReal x * ENNReal.ofReal (rho W κ)⁻¹ := fun x κ hx => by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hx]
  unfold A6.im
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hm : ∀ κ : Kind B, Measurable fun x : ℝ × ℝ =>
      ENNReal.ofReal (q x.1 (pt W i M κ x.2) / rho W κ) := fun κ =>
    ((hqc κ).div_const _).measurable.ennreal_ofReal
  have step : ∀ κ : {κ // IsAdmissibleKind W c i M κ}, ∫⁻ τ in rng W c i κ.1, ENNReal.ofReal (d (pt W i M κ.1 τ) / rho W κ.1) ≤
      ENNReal.ofReal C * ∫⁻ u in Set.Ioc (0 : ℝ) 1, ∫⁻ τ in rng W c i κ.1,
        ENNReal.ofReal (q u (pt W i M κ.1 τ) / rho W κ.1) := by
    intro κ
    rw [lintegral_lintegral_swap (hm κ.1).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (meas_rng W c i κ.1) fun τ _ => ?_
    have hcu : Continuous fun u => q u (pt W i M κ.1 τ) := (hqc κ.1).comp (continuous_id.prodMk continuous_const)
    simp only [sp _ _ (hq0 _ _), sp _ _ (hd0 _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_int hcu (fun u => hq0 u _), ← mul_assoc,
      ← ENNReal.ofReal_mul hC]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hle κ.1 κ.2 τ)) le_rfl
  refine le_trans (Finset.sum_le_sum fun κ _ => step κ) ?_
  rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun κ _ => (hm κ.1).lintegral_prod_right']
  refine mul_le_mul' le_rfl ?_
  refine le_trans (setLIntegral_mono' measurableSet_Ioc fun u hu =>
    le_trans (ENNReal.sum_le_tsum s) (hb u hu)) ?_
  simp

end ArtinGaloisProofs.SourceFactorBound

namespace ArtinGalois.MeanValueTheory
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGaloisProofs.SourceFactorBound

theorem sourceFactorApproximation_holds : ArtinGalois.MeanValueTheory.SourceFactorReduction := by
  intro hT hL62 c
  obtain ⟨hApi, -, -, -, -, hE61, -⟩ := hT
  have hM := hApi.1
  obtain ⟨e₀, he₀⟩ := hL62 c
  refine ⟨0, max e₀ 0, fun e₁ he₁ => ⟨⌈2 * e₁⌉₊, fun B W hN hAx nB ε hε => ?_⟩⟩
  have he : 0 ≤ e₁ := le_trans (le_max_right _ _) he₁
  set δ : ℝ := ε / (16 * Real.exp (3 * e₁)) with hδd
  have hδ : 0 < δ := by positivity
  obtain ⟨Ks, Ts, -, hs⟩ := (hE61 B c W hAx nB).2.1 δ hδ
  obtain ⟨T4, h4⟩ := hAx.a4.b43 c.C₁ δ hδ
  obtain ⟨K₂, T₂, hK₂, h62⟩ := he₀ e₁ (le_trans (le_max_left _ _) he₁) B W hAx (ε / 2) (by positivity)
  refine ⟨K₂ + 2, max (max Ts T4) (max T₂ (Real.exp 2)), by linarith, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hiS, hi4⟩, hi2, hie⟩ := hi
  have hT2 := hAx.T1 i
  have hT0 : 0 < W.T i := by linarith
  have hLL : (2 : ℝ) ≤ W.𝓛 i := by
    have := Real.log_le_log (Real.exp_pos 2) hie
    rwa [Real.log_exp] at this
  have hι : 0 < W.ι i := by rw [TowerWithFamilies.ι]; positivity
  let E : Env B := ⟨hM, hAx.pl, W.T i ^ e₁, Real.one_le_rpow (by linarith) he⟩
  have hnm : ∀ p : B.P, nm p ≠ 0 := fun p => by
    have := ((hM B.toPlaces hAx.pl).1 p).2.2.2
    intro h0; rw [h0] at this; simp at this
  have hx10 : Real.log (W.T i) ^ (-10 : ℝ) ≤ W.ι i / 2 := by
    change W.𝓛 i ^ (-10 : ℝ) ≤ _
    refine le_trans (rpow_pair (by linarith) (e := -2) (by norm_num)) ?_
    rw [TowerWithFamilies.ι, Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_div, one_div, Nat.cast_ofNat]
    exact inv_anti₀ (by linarith) (by nlinarith)
  have hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (W.ι i / 2 : ℝ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (W.ι i / 2 : ℝ)) ≤ δ * W.𝓛 i := fun π hπ =>
    ⟨hAx.a4.summ π hπ.1 _ (by linarith), (h4 (W.T i) hi4 _ hx10).2 π hπ.1 hπ.2⟩
  have hA : E.Y * E.Y ≤ W.X i ^ c.A := by
    show W.T i ^ e₁ * W.T i ^ e₁ ≤ (W.T i ^ W.N) ^ c.A
    rw [← Real.rpow_add hT0, ← pow_mul, ← Real.rpow_natCast (W.T i)]
    refine rpow_pair (by linarith) ?_
    have h1 : (2 * e₁) ≤ (W.N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    have h2 : (W.N : ℝ) ≤ ((W.N * c.A : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hAx.A1.1
    linarith
  intro M hCh α hα h hh s hs1 a ha
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hsum, hn, hn0⟩ := hs i hiS a ha1
  have hα0 : 0 ≤ α.re := by
    rcases hα with rfl | ⟨h3, -⟩
    · simp
    · linarith
  have hs' : ‖s‖ = 1 := by rcases hs1 with rfl | rfl <;> simp
  have hout : ∀ p, p ∉ E.P → a p = 0 := fun p hp => ha2 p (lt_of_not_ge fun hle => hp (E.mem_iff_norm_le_cutoff.2 hle))
  set β : B.P → ℂ := s • sh a α with hβd
  have hβ : E.Supp β := fun p hp => by simp [hβd, sh, hout p hp]
  set lf : KindPoint B → B.P → ℂ := fun ξ => s • pw (sh a α) (hv W (h ξ)) with hlf
  have hl : ∀ ξ, E.Supp (lf ξ) := fun ξ p hp => by simp [hlf, pw, sh, hout p hp]
  have hpair : ∀ ξ p, lf ξ p = β p * hv W (h ξ) (bar p) := fun ξ p => by
    simp [hlf, hβd, pw, mul_assoc]
  have hD : ∀ ξ, D (s • sh a α) (hv W (h ξ)) = exp (∑' p, lf ξ p) := fun ξ => by
    simp only [D, pr, hpair, hβd]
  have hb1 : ∀ κ, IsAdmissibleKind W c i M κ → ∀ τ, E.L1 (lf (pt W i M κ τ)) ≤ ε / 8 * W.𝓛 i := by
    intro κ hκ τ
    obtain ⟨hlen, hent⟩ := good_half W c i hAx (by linarith) hκ hh τ
    have := L1_le W c i E rfl hT0 (by linarith) (η := δ * W.𝓛 i) α hα0 hsum hn hd _ hent
    refine le_trans (le_of_eq ?_) (le_trans this (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 hlen) (by positivity)) (le_of_eq ?_)))
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp [hlf, pw, hs']
    · rw [hδd]; push_cast; field_simp; ring
  have hbeta : ∑ p ∈ E.P, ‖β p‖ ^ 2 ≤ δ * W.𝓛 i := by
    have hsupp : Summable fun p => ‖part 0 (W.X i ^ c.A) a p‖ ^ 2 := by
      refine summable_of_ne_finset_zero (s := E.P) fun p hp => ?_
      simp [part, hout p hp]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (le_trans (hsupp.sum_le_tsum E.P fun _ _ => sq_nonneg _) hn0)
    have h0 : 0 < nm p := Nat.pos_of_ne_zero (hnm p)
    have hle : (nm p : ℝ) ≤ W.X i ^ c.A := le_trans (E.mem_iff_norm_le_cutoff.1 hp) (le_trans (le_mul_of_one_le_right (le_trans zero_le_one E.hY) E.hY) hA)
    have : part 0 (W.X i ^ c.A) a p = a p := by
      unfold part
      rw [if_pos ⟨by exact_mod_cast h0, hle⟩]
    rw [this]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hβd, Pi.smul_apply, smul_eq_mul, norm_mul, hs', one_mul, norm_sh _ _ h0]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h0) (by linarith))
  have hTp : ∀ x : ℝ, W.T i ^ x = Real.exp (x * W.𝓛 i) := fun x => by
    rw [Real.rpow_def_of_pos hT0, mul_comm]; rfl
  have norms_le_uniformBound : Real.exp (3 * (ε / 8 * W.𝓛 i)) ≤ W.T i ^ ε := by
    rw [hTp]; exact Real.exp_le_exp.2 (by nlinarith)
  have hpos : 0 ≤ W.T i ^ ε := Real.rpow_nonneg hT0.le _
  refine ⟨fun ξ hξ => ?_, ?_⟩
  · obtain ⟨κ, u⟩ := ξ
    obtain ⟨hκ, τ, -, hτ⟩ := hξ
    rw [hτ]
    have hL1 := hb1 κ hκ τ
    have h0 := E.L1_nonneg (lf (pt W i M κ τ))
    constructor
    · rw [hD]
      have := E.exp_le (hl (pt W i M κ τ)) (w := 1) (by simp)
      rw [one_mul] at this
      refine le_trans this (le_trans (le_trans (Real.exp_le_exp.2 (by linarith)) norms_le_uniformBound) ?_)
      exact le_mul_of_one_le_left hpos (by linarith)
    · refine le_trans (E.sReg_le (hl (pt W i M κ τ))) ?_
      exact mul_le_mul (by linarith) (le_trans (Real.exp_le_exp.2 (by linarith)) norms_le_uniformBound) (Real.exp_nonneg _) (by linarith)
  · have hq : ∀ u ∈ Set.Ioc (0 : ℝ) 1, A6.im W c i M (fun ξ => ‖gT (lf ξ) E.Y (u : ℂ)‖ ^ 2) ≤
        ENNReal.ofReal (K₂ * W.T i ^ (ε / 2) * Real.exp (4 * (δ * W.𝓛 i))) := by
      intro u hu
      have hu' : ‖(u : ℂ)‖ ≤ 1 := Env.norm_unit hu.1.le hu.2
      have hlong : Long W c i e₁ (E.gp β u) := fun μ hμ =>
        ⟨(E.len_bounds_of_mem_support_gp β u μ hμ).1, le_trans (E.len_bounds_of_mem_support_gp β u μ hμ).2 hA⟩
      have := h62 i hi2 M hCh _ hlong 1 (Or.inl rfl) h hh
      simp only [one_smul, E.ev_gp_eq_gT (hl _) (hpair _)] at this
      refine le_trans this (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (E.gsq_gp_le_exp_sum_norm_sq hβ hu') (Real.exp_le_exp.2 (by linarith))
    refine le_trans (im_le W c i M _ (Real.exp (ε / 8 * W.𝓛 i)) (Real.exp_nonneg _)
      (fun u ξ => ‖gT (lf ξ) E.Y (u : ℂ)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => norm_nonneg _) ?_ ?_ _ hq) ?_
    · intro κ
      simp only [E.gT_eq_sum_term (hl _)]
      have hc := fun p => cont_half W hnm i M κ hh p
      have hc' : ∀ p, Continuous fun x : ℝ × ℝ => hv W (h (pt W i M κ x.2)) p :=
        fun p => (hc p).comp continuous_snd
      refine (Continuous.norm (continuous_finsetSum _ fun x _ => ?_)).pow 2
      simp only [Env.term, hlf, mono, Finsupp.prod, Pi.smul_apply, smul_eq_mul, pw]
      exact ((continuous_ofReal.comp continuous_fst).pow _).mul
        (((continuous_const.mul (continuous_const.mul (hc' _))).mul (continuous_finsetProd _ fun q _ =>
          (continuous_const.mul (continuous_const.mul (hc' (bar q)))).pow _)).div_const _)
    · intro κ hκ τ
      rw [hD]
      refine le_trans (E.diff_le (hl _)) ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hb1 κ hκ τ))
        (intervalIntegral.integral_nonneg zero_le_one fun u _ => sq_nonneg _)
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδε : δ ≤ ε / 16 := by
        rw [hδd]
        apply div_le_div_of_nonneg_left hε.le (by norm_num)
        have := Real.one_le_exp (show 0 ≤ 3 * e₁ by linarith)
        linarith
      calc Real.exp (ε / 8 * W.𝓛 i) * (K₂ * W.T i ^ (ε / 2) * Real.exp (4 * (δ * W.𝓛 i)))
          = K₂ * Real.exp (ε / 8 * W.𝓛 i + ε / 2 * W.𝓛 i + 4 * (δ * W.𝓛 i)) := by
            rw [hTp, Real.exp_add, Real.exp_add]; ring
        _ ≤ (K₂ + 2) * W.T i ^ ε := by
            rw [hTp]
            refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by linarith)
            nlinarith [mul_le_mul_of_nonneg_right hδε (show 0 ≤ W.𝓛 i by linarith)]

end ArtinGalois.MeanValueTheory
