import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.NumeratorFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def Good (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (l : List (Ptc B)) : Prop :=
  l.length ≤ 2 ∧ ∀ a ∈ l, B.rank a.1 ≤ c.R ∧ B.cond a.1 ≤ W.H c i ∧ |a.2.re| ≤ 2 * W.ι i ∧ |a.2.im| ≤ 10 * W.H c i

lemma theta_bd (c : Consts) : 0 < c.ϑ ∧ c.ϑ ≤ 1 := by
  unfold Consts.ϑ
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; nlinarith

lemma half_good (hA : W.Ax c) (M : Set B.Form) (ξ : KindPoint B) (hξ : OnC W c i M ξ) (hL : 1 ≤ W.𝓛 i)
    (hrho : 0 < rho W ξ.1) (h : KindPoint B → List (Ptc B)) (hh : IsHalf h) :
    Good W c i (h ξ) ∧ h ξ ∈ Halves ξ := by
  refine ⟨?_, by rcases hh with rfl | rfl <;> simp [Halves]⟩
  have h4 : W.𝓛 i ^ (-4 : ℝ) ≤ W.ι i := by
    simpa [TowerWithFamilies.ι, one_div, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hL (show (-4 : ℝ) ≤ -1 by norm_num)
  have h5 : W.𝓛 i ^ (-5 : ℝ) ≤ W.ι i := by
    simpa [TowerWithFamilies.ι, one_div, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hL (show (-5 : ℝ) ≤ -1 by norm_num)
  have hι : 0 < W.ι i := by unfold TowerWithFamilies.ι; positivity
  have h0 : 0 ≤ W.𝓛 i ^ (-4 : ℝ) := by positivity
  have hm : Good W c i (kindPointMembers ξ) := by
    obtain ⟨κ, s⟩ := ξ
    obtain ⟨hκ, t, ht, he⟩ := hξ
    rw [he] at hrho ⊢
    have hH : 0 ≤ W.H c i := Real.rpow_nonneg (by linarith [hA.T1 i]) _
    rcases κ with π | ⟨π, π', z⟩
    · refine ⟨by simp [pt, kindPointMembers], fun a ha => ?_⟩
      simp [pt, kindPointMembers] at ha
      subst ha
      refine ⟨hκ.1, hκ.2, ?_, ?_⟩
      · have h4' : (W.𝓛 i ^ 4)⁻¹ ≤ W.ι i := by simpa using h4
        simp; split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> linarith
      · simp; linarith [abs_le.2 (show -(3 * W.H c i) ≤ t ∧ t ≤ 3 * W.H c i from ⟨by linarith [ht.1], ht.2⟩)]
    · obtain ⟨⟨-, hp, hp', -, hz, -⟩, -⟩ := hκ
      have hz' : z.re < 0 := by simpa [rho, pt] using hrho
      obtain ⟨ht1, ht2⟩ := ht
      refine ⟨by simp [pt, kindPointMembers], fun a ha => ?_⟩
      simp [pt, kindPointMembers] at ha
      rcases ha with rfl | rfl
      · refine ⟨hp.1, hp.2, ?_, ?_⟩
        · simp [abs_of_pos hι]; linarith
        · simp; linarith
      · refine ⟨hp'.1, hp'.2, ?_, ?_⟩
        · simp; rw [abs_of_nonneg (by linarith)]; linarith
        · simp; linarith
  rcases hh with rfl | rfl
  · exact hm
  · refine ⟨by simpa [hmL] using hm.1, fun a ha => ?_⟩
    simp only [hmL, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    obtain ⟨h1, h2, h3, h4⟩ := hm.2 b hb
    have := hA.a4.star b.1
    simp [this.2.1, this.2.2.1, h1, h2, h3, h4]

lemma half_offsets (W : TowerWithFamilies B) (i : W.Fam) (M : Set B.Form) (κ : Kind B) (h : KindPoint B → List (Ptc B)) (hh : IsHalf h) :
    ∃ (s : ℝ) (L : List ℝ), (s = 1 ∨ s = -1) ∧ L.length ≤ 2 ∧
      ∀ t, (h (pt W i M κ t)).map (fun a => a.2.im) = L.map (fun o => o + s * t) := by
  rcases hh with rfl | rfl <;> rcases κ with π | ⟨π, π', z⟩
  · exact ⟨1, [0], Or.inl rfl, by simp, fun t => by simp [pt, kindPointMembers]⟩
  · exact ⟨1, [0, -z.im], Or.inl rfl, by simp, fun t => by simp [pt, kindPointMembers]; ring⟩
  · exact ⟨-1, [0], Or.inr rfl, by simp, fun t => by simp [pt, kindPointMembers, hmL]⟩
  · exact ⟨-1, [0, z.im], Or.inr rfl, by simp, fun t => by simp [pt, kindPointMembers, hmL]; ring⟩

lemma list_hasSum {X P : Type} (l : List X) (f : X → P → ℂ) (S : X → ℂ) (δ : ℝ)
    (h : ∀ a ∈ l, HasSum (f a) (S a) ∧ ‖S a‖ ≤ δ) :
    HasSum ((l.map f).sum) ((l.map S).sum) ∧ ‖(l.map S).sum‖ ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨by simpa [Pi.zero_def] using hasSum_zero, by simp⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h x (by simp)
    obtain ⟨h3, h4⟩ := ih fun a ha => h a (by simp [ha])
    refine ⟨by rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; exact h1.add h3, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    linarith [norm_add_le (S x) (l.map S).sum]

lemma shiftedDataSum_cons (a : Ptc B) (l : List (Ptc B)) : hv W (a :: l) = sh (W.dat a.1) a.2 + hv W l := rfl

lemma nm_bar_and_ne_zero (hA : W.Ax c) (hM : MeanValueSeriesProperties.Mono) (p : B.P) : nm (bar p) = nm p ∧ (nm p : ℂ) ≠ 0 := by
  have h := (hM B.toPlaces hA.pl).1 p
  exact ⟨h.2.1, by exact_mod_cast (show nm p ≠ 0 by omega)⟩

lemma sh_pw (hA : W.Ax c) (hM : MeanValueSeriesProperties.Mono) (a a' : B.P → ℂ) (α w : ℂ) :
    sh (pw (sh a α) a') w = pw (sh a (α + w)) a' ∧ sh (-pw (sh a α) a') w = -pw (sh a (α + w)) a' := by
  constructor <;> funext p <;>
    simp [sh, pw, neg_add, Complex.cpow_add _ _ (nm_bar_and_ne_zero hA hM p).2] <;> ring

lemma pw_sh_hv_eq_sum_sum (hA : W.Ax c) (hM : MeanValueSeriesProperties.Mono) (z : ℂ) : ∀ l l' : List (Ptc B), pw (sh (hv W l) z) (hv W l') =
    (l.map fun a => (l'.map fun b => pw (sh (W.dat a.1) (z + a.2)) (sh (W.dat b.1) b.2)).sum).sum := by
  intro l l'
  induction l with
  | nil => funext p; simp [pw, sh, hv]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    have : ∀ l' : List (Ptc B), (l'.map fun b => pw (sh (W.dat a.1) (z + a.2)) (sh (W.dat b.1) b.2)).sum =
        pw (sh (W.dat a.1) (z + a.2)) (hv W l') := fun l' => by
      induction l' with
      | nil => funext p; simp [pw, hv]
      | cons b l' ih' => rw [List.map_cons, List.sum_cons, ih', shiftedDataSum_cons]; funext p; simp [pw, mul_add]
    rw [this, shiftedDataSum_cons]
    funext p
    simp [pw, sh, neg_add, Complex.cpow_add _ _ (nm_bar_and_ne_zero hA hM p).2]
    ring

lemma pair_sum (hA : W.Ax c) (hM : MeanValueSeriesProperties.Mono) {δ : ℝ} (π π' : B.Form) (hπ : B.rank π ≤ c.R) (hπ' : B.rank π' ≤ c.R)
    (u v : ℂ) (hu : 0 < (u + v).re)
    (h : nsq (sh (W.dat π) (((u + v).re / 2 : ℝ) : ℂ)) ≤ δ ∧ nsq (sh (W.dat π') (((u + v).re / 2 : ℝ) : ℂ)) ≤ δ) :
    ∃ S, HasSum (pw (sh (W.dat π) u) (sh (W.dat π') v)) S ∧ ‖S‖ ≤ δ ∧ exp S = W.DL π (B.star π') (u + v) := by
  obtain ⟨hp, -, -, -, -, -, hcs, -⟩ := hM B.toPlaces hA.pl
  set x : ℂ := (u + v) / 2 with hx
  have hn : ∀ (π : B.Form) (p : B.P), ‖sh (W.dat π) x p‖ = ‖sh (W.dat π) (((u + v).re / 2 : ℝ) : ℂ) p‖ := fun π p => by
    have : (0:ℝ) < nm p := by have := (hp p).2.2.2; exact_mod_cast (by omega : 0 < nm p)
    simp only [sh, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos this]
    simp [hx]
  have hs : ∀ π : B.Form, B.rank π ≤ c.R → Summable fun p => ‖sh (W.dat π) x p‖ ^ 2 := fun π hπ => by
    simp only [hn]; exact hA.a4.summ π hπ _ (by positivity)
  obtain ⟨hsum, hb⟩ := hcs _ _ (hs π hπ) (hs π' hπ')
  have he : pw (sh (W.dat π) u) (sh (W.dat π') v) = fun p => sh (W.dat π) x p * sh (W.dat π') x (bar p) := by
    funext p
    obtain ⟨e, ne⟩ := nm_bar_and_ne_zero hA hM p
    simp only [pw, sh, e]
    rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ ne, mul_mul_mul_comm (W.dat π p), ← Complex.cpow_add _ _ ne]
    congr 2; rw [hx]; ring
  refine ⟨pr (sh (W.dat π) x) (sh (W.dat π') x), by rw [he]; exact hsum.of_norm.hasSum, ?_, ?_⟩
  · have h1 : ∀ π : B.Form, nsq (sh (W.dat π) x) = nsq (sh (W.dat π) (((u + v).re / 2 : ℝ) : ℂ)) := fun π => by
      simp only [nsq, hn]
    rw [h1, h1] at hb
    have h0 : (0:ℝ) ≤ nsq (sh (W.dat π') (((u + v).re / 2 : ℝ) : ℂ)) := tsum_nonneg fun p => by positivity
    have hd : 0 ≤ δ := h0.trans h.2
    have := hb.trans (mul_le_mul h.1 h.2 h0 hd)
    nlinarith [norm_nonneg (pr (sh (W.dat π) x) (sh (W.dat π') x))]
  · have hst := hA.a4.star π'
    rw [hA.a4.eq π (B.star π') hπ (by rw [hst.2.1]; exact hπ') _ hu, D]
    congr 1
    apply tsum_congr; intro p
    obtain ⟨e, ne⟩ := nm_bar_and_ne_zero hA hM p
    have hd : st (W.dat (B.star π')) (bar p) = W.dat π' (bar p) := by
      have hb := (hp (bar p))
      simp only [st, TowerWithFamilies.dat, off, hst.2.2.2, hb.2.2.1]
      split_ifs <;> simp [st, (hp p).1]
    simp only [sh, e, hd]
    rw [show -(u + v) = -x + -x by rw [hx]; ring, Complex.cpow_add _ _ ne]
    ring

lemma exp_list {X : Type} (l : List X) (f : X → ℂ) : exp (l.map f).sum = (l.map fun a => exp (f a)).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Complex.exp_add, ih]

lemma exp_tsum_pw_eq_DH (hA : W.Ax c) (hM : MeanValueSeriesProperties.Mono) {δ : ℝ} (hδ : 0 ≤ δ) {l l' : List (Ptc B)} (hl : Good W c i l) (hl' : Good W c i l') (z : ℂ)
    (hz : ∀ a ∈ l, ∀ b ∈ l', 0 < (z + a.2 + b.2).re ∧ ∀ π, W.Pool c i π → nsq (sh (W.dat π) (((z + a.2 + b.2).re / 2 : ℝ) : ℂ)) ≤ δ) :
    (Summable fun p => ‖pw (sh (hv W l) z) (hv W l') p‖) ∧ exp (∑' p, pw (sh (hv W l) z) (hv W l') p) = ContinuedListDirichletProduct W l l' z ∧
      ‖∑' p, pw (sh (hv W l) z) (hv W l') p‖ ≤ 4 * δ := by
  set S : Ptc B → Ptc B → ℂ := fun a b => ∑' p, pw (sh (W.dat a.1) (z + a.2)) (sh (W.dat b.1) b.2) p
  have hS : ∀ a ∈ l, ∀ b ∈ l', HasSum (pw (sh (W.dat a.1) (z + a.2)) (sh (W.dat b.1) b.2)) (S a b) ∧ ‖S a b‖ ≤ δ ∧
      exp (S a b) = W.DL a.1 (B.star b.1) (z + a.2 + b.2) := fun a ha b hb => by
    obtain ⟨h1, h2⟩ := hz a ha b hb
    obtain ⟨S', e1, e2, e3⟩ := pair_sum hA hM a.1 b.1 (hl.2 a ha).1 (hl'.2 b hb).1 (z + a.2) b.2 h1
      ⟨h2 _ ⟨(hl.2 a ha).1, (hl.2 a ha).2.1⟩, h2 _ ⟨(hl'.2 b hb).1, (hl'.2 b hb).2.1⟩⟩
    rw [show S a b = S' from e1.tsum_eq]
    exact ⟨e1, e2, e3⟩
  obtain ⟨h1, h2⟩ := list_hasSum l (fun a => (l'.map fun b => pw (sh (W.dat a.1) (z + a.2)) (sh (W.dat b.1) b.2)).sum)
    (fun a => (l'.map (S a)).sum) (2 * δ) fun a ha => by
      obtain ⟨g1, g2⟩ := list_hasSum l' _ (S a) δ fun b hb => ⟨(hS a ha b hb).1, (hS a ha b hb).2.1⟩
      exact ⟨g1, g2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl'.1) hδ)⟩
  rw [← pw_sh_hv_eq_sum_sum hA hM] at h1
  refine ⟨summable_norm_iff.2 h1.summable, ?_, ?_⟩
  · rw [h1.tsum_eq, exp_list, ContinuedListDirichletProduct]
    refine congrArg _ (List.map_congr_left fun a ha => ?_)
    rw [exp_list]
    exact congrArg _ (List.map_congr_left fun b hb => (hS a ha b hb).2.2)
  · rw [h1.tsum_eq]
    refine h2.trans ((mul_le_mul_of_nonneg_right (show (l.length : ℝ) ≤ 2 by exact_mod_cast hl.1) (by linarith)).trans ?_)
    linarith

lemma prod_two {X : Type} (l : List X) (f : X → ℂ) (b : ℝ) (hb : 1 ≤ b) (hl : l.length ≤ 2) (h : ∀ a ∈ l, ‖f a‖ ≤ b) :
    ‖(l.map f).prod‖ ≤ b ^ 2 := by
  refine le_trans ?_ (pow_le_pow_right₀ hb hl)
  clear hl
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h x (by simp)) (ih fun a ha => h a (by simp [ha])) (norm_nonneg _) (by linarith)

lemma exists_norm_DH_le_away_from_pole (hA : W.Ax c) : ∃ (K : ℝ) (n : ℕ), n = ⌈c.C + 1⌉₊ ∧ 0 < K ∧ ∀ i, 2 * W.ι i ≤ c.ϑ / 8 → ∀ l l', Good W c i l → Good W c i l' →
    ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → (∀ a ∈ l, ∀ b ∈ l', c.ϑ / 16 ≤ |(z + a.2 + b.2).re| ∨ 1 ≤ |(z + a.2 + b.2).im|) →
    ‖ContinuedListDirichletProduct W l l' z‖ ≤ K * (W.H c i ^ 3 * (1 + ‖z‖)) ^ (4 * n) := by
  obtain ⟨K, hK⟩ := hA.a4.b42 1 one_pos
  obtain ⟨hth, hth1⟩ := theta_bd c
  set n := ⌈c.C + 1⌉₊ with hn
  set η : ℝ := c.ϑ / 16 with hη
  set K1 : ℝ := max 1 (max K 0 * 25 ^ n * (1 + 1 / η)) with hK1
  refine ⟨K1 ^ 4, n, rfl, by positivity, fun i hi l l' hl hl' z hz hp => ?_⟩
  set X := W.H c i ^ 3 * (1 + ‖z‖) with hX
  have hH : 1 ≤ W.H c i := Real.one_le_rpow (by linarith [hA.T1 i]) (by linarith [hA.A1.2.1])
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (by linarith [norm_nonneg z])
  have hb1 : 1 ≤ K1 * X ^ n := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hX1)
  have hpair : ∀ a ∈ l, ∀ b ∈ l', ‖W.DL a.1 (B.star b.1) (z + a.2 + b.2)‖ ≤ K1 * X ^ n := fun a ha b hb => by
    obtain ⟨ra, ca, a3, a4⟩ := hl.2 a ha
    obtain ⟨rb, cb, b3, b4⟩ := hl'.2 b hb
    obtain ⟨-, rs, cs, -⟩ := hA.a4.star b.1
    rw [← rs] at rb; rw [← cs] at cb
    set u := z + a.2 + b.2 with hu
    have hure : -c.ϑ ≤ u.re := by
      simp [hu]; linarith [abs_le.1 a3, abs_le.1 b3]
    have hun : 1 + ‖u‖ ≤ 25 * W.H c i * (1 + ‖z‖) := by
      have : ‖u‖ ≤ ‖z‖ + ‖a.2‖ + ‖b.2‖ := norm_add₃_le
      nlinarith [Complex.norm_le_abs_re_add_abs_im a.2, Complex.norm_le_abs_re_add_abs_im b.2, norm_nonneg z]
    have hc1 : 1 ≤ B.cond a.1 ∧ 1 ≤ B.cond (B.star b.1) := ⟨(hA.a4.rank _).2, (hA.a4.rank _).2⟩
    have hbase : B.cond a.1 * B.cond (B.star b.1) * (1 + ‖u‖) ≤ 25 * X := by
      have := hc1.1; have := hc1.2
      calc _ ≤ W.H c i * W.H c i * (25 * W.H c i * (1 + ‖z‖)) := by gcongr
        _ = 25 * X := by rw [hX]; ring
    have hbase1 : 1 ≤ B.cond a.1 * B.cond (B.star b.1) * (1 + ‖u‖) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1.1 hc1.2) (by linarith [norm_nonneg u])
    have hexp : c.C * max (-u.re) 0 + 1 ≤ (n : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      nlinarith [hA.A1.2.2.1, show max (-u.re) 0 ≤ 1 from max_le (by linarith) zero_le_one]
    have hDD : ‖W.DD a.1 (B.star b.1) u‖ ≤ max K 0 * 25 ^ n * X ^ n := by
      refine (hK _ _ ra rb u hure).trans ?_
      rw [mul_assoc (max K 0), ← mul_pow]
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
      refine (Real.rpow_le_rpow_of_exponent_le hbase1 hexp).trans ?_
      rw [Real.rpow_natCast]; gcongr
    unfold TowerWithFamilies.DL
    split_ifs
    · have hu0 : η ≤ ‖u‖ := by
        rcases hp a ha b hb with h | h
        · exact h.trans (Complex.abs_re_le_norm u)
        · exact le_trans (by linarith) (h.trans (Complex.abs_im_le_norm u))
      have hη0 : 0 < η := by positivity
      have : ‖u + 1‖ / ‖u‖ ≤ 1 + 1 / η := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : ‖u + 1‖ ≤ ‖u‖ + 1 := (norm_add_le _ _).trans (by simp)
        have h2 : 1 ≤ 1 / η * ‖u‖ := by rw [div_mul_eq_mul_div, one_le_div hη0]; linarith
        linarith
      rw [norm_div, norm_mul, mul_div_assoc]
      calc _ ≤ max K 0 * 25 ^ n * X ^ n * (1 + 1 / η) := by gcongr
        _ = max K 0 * 25 ^ n * (1 + 1 / η) * X ^ n := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · refine hDD.trans ?_
      gcongr
      refine le_trans ?_ (le_max_right _ _)
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have h1 : ∀ a ∈ l, ‖(l'.map fun b => W.DL a.1 (B.star b.1) (z + a.2 + b.2)).prod‖ ≤ (K1 * X ^ n) ^ 2 :=
    fun a ha => prod_two l' _ _ hb1 hl'.1 (hpair a ha)
  refine (prod_two l _ _ (one_le_pow₀ hb1) hl.1 h1).trans (le_of_eq ?_)
  rw [pow_mul']; ring

lemma DH_eq_add_div_sub (hA : W.Ax c) {l l' : List (Ptc B)} (hl : Good W c i l) (hl' : Good W c i l') (hι : 4 * W.ι i < c.ϑ / 2)
    (G : ℂ → ℂ) (z₀ r : ℂ) (Z : Finset ℂ) (hG : AnalyticOnNhd ℂ G {z | -c.ϑ / 2 ≤ z.re})
    (hid : ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → z ∉ Z → ContinuedListDirichletProduct W l l' z = G z + r / (z - z₀))
    (z : ℂ) (hz : -c.ϑ / 2 < z.re) (hn : ∀ a ∈ l, ∀ b ∈ l', z + a.2 + b.2 ≠ 0) :
    (z = z₀ → r = 0) ∧ ContinuedListDirichletProduct W l l' z = G z + r / (z - z₀) := by
  have hc : ContinuousAt (ContinuedListDirichletProduct W l l') z := by
    unfold ContinuedListDirichletProduct
    refine tendsto_list_prod l fun a ha => tendsto_list_prod l' fun b hb => ?_
    obtain ⟨ra, -, a3, -⟩ := hl.2 a ha
    obtain ⟨rb, -, b3, -⟩ := hl'.2 b hb
    rw [← (hA.a4.star b.1).2.1] at rb
    have hd : ContinuousAt (fun w => W.DD a.1 (B.star b.1) (w + a.2 + b.2)) z :=
      (hA.a4.hol _ _ ra rb (z + a.2 + b.2) (by
        simp; linarith [abs_le.1 a3, abs_le.1 b3])).continuousAt.comp' (f := fun w => w + a.2 + b.2) (by fun_prop)
    show ContinuousAt (fun w => W.DL a.1 (B.star b.1) (w + a.2 + b.2)) z
    unfold TowerWithFamilies.DL
    split_ifs
    · exact (hd.mul (by fun_prop)).div (by fun_prop) (hn a ha b hb)
    · exact hd
  have hev : ∀ᶠ w in 𝓝[≠] z, ContinuedListDirichletProduct W l l' w = G w + r / (w - z₀) := by
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ∉ Z := by
      by_cases hzZ : z ∈ Z
      · have : ∀ᶠ w in 𝓝 z, w ∉ (↑(Z.erase z) : Set ℂ) :=
          ((Z.erase z).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w h1 h2 h3
        exact h1 (by simpa [h3] using h2)
      · exact nhdsWithin_le_nhds ((Z.finite_toSet.isClosed.isOpen_compl).mem_nhds (by simpa using hzZ))
    filter_upwards [h1, nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)] with w h1 h2
    exact hid w (le_of_lt h2) h1
  have hGc : ContinuousAt G z := (hG z (le_of_lt hz)).continuousAt
  rcases eq_or_ne z z₀ with rfl | hne
  · have hr : r = 0 := by
      have h1 : Tendsto (fun w => (ContinuedListDirichletProduct W l l' w - G w) * (w - z)) (𝓝[≠] z) (𝓝 0) := by
        have h : ContinuousAt (fun w => (ContinuedListDirichletProduct W l l' w - G w) * (w - z)) z := (hc.sub hGc).mul (by fun_prop)
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
      filter_upwards [hev, self_mem_nhdsWithin] with w h2 h3
      have : w - z ≠ 0 := sub_ne_zero.2 h3
      rw [h2, add_sub_cancel_left, div_mul_cancel₀ _ this]
    refine ⟨fun _ => hr, ?_⟩
    subst hr
    simp only [zero_div, add_zero] at hev ⊢
    exact tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev) (hGc.tendsto.mono_left nhdsWithin_le_nhds)
  · refine ⟨fun h => absurd h hne, tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev) ?_⟩
    have h : ContinuousAt (fun w => G w + r / (w - z₀)) z :=
      hGc.add (continuousAt_const.div (by fun_prop) (sub_ne_zero.2 hne))
    exact h.tendsto.mono_left nhdsWithin_le_nhds

end ArtinGaloisProofs.NumeratorFactorBound
