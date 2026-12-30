import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.IdlePieceBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

structure Env {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Prop where
  hL : 2 ≤ W.𝓛 i
  hi : 0 < W.ι i
  hy : W.ι i ≤ c.y / 100
  h4 : W.𝓛 i ^ (-4 : ℝ) ≤ W.ι i
  h5 : W.𝓛 i ^ (-5 : ℝ) ≤ W.ι i
  h53 : W.𝓛 i ^ (-5 : ℝ) ≤ W.𝓛 i ^ (-3 : ℝ)
  hT : 30 ≤ W.T i
  dat : ∀ π, W.Pool c i π → ∀ x : ℝ, W.ι i / 2 ≤ x →
    Summable (fun p => ‖sh (W.dat π) x p‖ ^ 2) ∧ nsq (sh (W.dat π) x) ≤ W.𝓛 i

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma theta_pos : 0 < c.ϑ := by unfold Consts.ϑ; positivity
lemma y_eq : c.ϑ = 20 * c.y := by unfold Consts.y; ring
lemma y_pos : 0 < c.y := by unfold Consts.y; linarith [theta_pos (c := c)]
lemma theta_le : c.ϑ ≤ 1 := by
  unfold Consts.ϑ; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (c.R : ℝ)]

lemma cast_nm_pos_of_ax (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : 0 < (nm p : ℝ) := by
  have : 0 < B.q (pl p) := lt_of_lt_of_le (by norm_num) (hB.1 _)
  exact_mod_cast pow_pos this _

lemma sh_norm (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (z : ℂ) (p : B.P) :
    ‖sh a z p‖ = ‖a p‖ * (nm p : ℝ) ^ (-z.re) := by
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast cast_nm_pos_of_ax hB p), Complex.neg_re]

lemma sh_sh (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (u v : ℂ) : sh (sh a u) v = sh a (u + v) := by
  funext p
  have hne : ((nm p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by exact_mod_cast cast_nm_pos_of_ax hB p : 0 < nm p).ne'
  simp only [sh]
  rw [mul_assoc, ← Complex.cpow_add _ _ hne, neg_add]

lemma pool_star (h : W.Ax c) {π : B.Form} (hp : W.Pool c i π) : W.Pool c i (B.star π) := by
  obtain ⟨-, hr, hc, -⟩ := h.a4.star π
  exact ⟨hr.trans_le hp.1, hc.trans_le hp.2⟩

lemma exp_L (h : W.Ax c) : Real.exp (W.𝓛 i) = W.T i :=
  Real.exp_log (by linarith [h.T1 i])

lemma norm_DL_le_and_norm_inv_DL_le (h : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (he : Env W c i) {π π' : B.Form} (hp : W.Pool c i π)
    (hp' : W.Pool c i π') {z : ℂ} (hz : W.ι i ≤ z.re) :
    ‖W.DL π π' z‖ ≤ W.T i ∧ ‖(W.DL π π' z)⁻¹‖ ≤ W.T i := by
  obtain ⟨hb, -⟩ := hm B.toPlaces h.pl
  obtain ⟨s1, n1⟩ := he.dat π hp (W.ι i / 2) le_rfl
  obtain ⟨s2, n2⟩ := he.dat π' hp' (W.ι i / 2) le_rfl
  rw [h.a4.eq π π' hp.1 hp'.1 z (by linarith [he.hi])]
  unfold D
  have hbd : ‖pr (sh (W.dat π) z) (st (W.dat π'))‖ ≤ W.𝓛 i := by
    have hs : HasSum (fun p => (‖sh (W.dat π) ((W.ι i / 2 : ℝ) : ℂ) p‖ ^ 2 + ‖sh (W.dat π') ((W.ι i / 2 : ℝ) : ℂ) p‖ ^ 2) / 2)
        ((nsq (sh (W.dat π) ((W.ι i / 2 : ℝ) : ℂ)) + nsq (sh (W.dat π') ((W.ι i / 2 : ℝ) : ℂ))) / 2) :=
      (s1.hasSum.add s2.hasSum).div_const 2
    refine (tsum_of_norm_bounded hs fun p => ?_).trans (by linarith)
    have h1 : (nm p : ℝ) ^ (-z.re) ≤ (nm p : ℝ) ^ (-(W.ι i / 2)) * (nm p : ℝ) ^ (-(W.ι i / 2)) := by
      rw [← Real.rpow_add (cast_nm_pos_of_ax h.pl p)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := (hb p).2.2.2; omega : 1 ≤ nm p)) (by linarith)
    have e : st (W.dat π') (bar p) = conj (W.dat π' p) := by unfold st; rw [(hb p).1]
    rw [e, norm_mul, sh_norm h.pl, sh_norm h.pl, sh_norm h.pl, Complex.norm_conj, Complex.ofReal_re]
    nlinarith [norm_nonneg (W.dat π p), norm_nonneg (W.dat π' p), mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (W.dat π p)) (norm_nonneg (W.dat π' p))),
      two_mul_le_add_sq (‖W.dat π p‖ * (nm p : ℝ) ^ (-(W.ι i / 2))) (‖W.dat π' p‖ * (nm p : ℝ) ^ (-(W.ι i / 2)))]
  constructor
  · rw [Complex.norm_exp, ← exp_L (i := i) h]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hbd)
  · rw [norm_inv, Complex.norm_exp, ← Real.exp_neg, ← exp_L (i := i) h]
    exact Real.exp_le_exp.2 (((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hbd)

lemma couple_re (h : W.Ax c) {π π' : B.Form} {z : ℂ} (hc : Couple W c i π π' z) : z.re ≤ 0 := by
  by_contra hz
  obtain ⟨hne, hp, hp', h0, -⟩ := hc
  have := h.a4.eq π π' hp.1 hp'.1 z (not_le.1 hz)
  rw [DL, if_neg hne, h0] at this
  exact Complex.exp_ne_zero _ this.symm

def Near (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (x : ℝ) (a : Ptc B) : Prop :=
  W.Pool c i a.1 ∧ W.ι i + x ≤ a.2.re ∧ a.2.re ≤ 2 * W.ι i + x ∧ |a.2.im| ≤ 3 * W.H c i

lemma mems_pt_add_eq_map (M : Set B.Form) (κ : Kind B) (t x : ℝ) :
    kindPointMembers ((κ, (pt W i M κ t).2 + x) : KindPoint B) = (kindPointMembers (pt W i M κ t)).map fun a => (a.1, a.2 + (x : ℂ)) := by
  rcases κ with π | ⟨π, π', z⟩ <;> simp [kindPointMembers, pt, sub_eq_add_neg, add_comm, add_left_comm]

lemma length_mems_le_two (ξ : KindPoint B) : (kindPointMembers ξ).length ≤ 2 := by
  rcases ξ with ⟨π | ⟨π, π', z⟩, s⟩ <;> simp [kindPointMembers]

lemma near_of_mem_mems_pt_add (h : W.Ax c) (he : Env W c i) {M : Set B.Form} {κ : Kind B} (hk : IsAdmissibleKind W c i M κ)
    {t : ℝ} (ht : t ∈ rng W c i κ) (x : ℝ) :
    ∀ a ∈ kindPointMembers ((κ, (pt W i M κ t).2 + x) : KindPoint B), Near W c i x a := by
  have := he.hi; have := he.h4; have := he.h5
  have h0 : 0 ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith [he.hL]) _
  rw [mems_pt_add_eq_map]
  rcases κ with π | ⟨π, π', z⟩
  · have ht' : |t| ≤ 3 * W.H c i := by
      rw [abs_le]; exact ⟨by linarith [ht.1], ht.2⟩
    intro a ha
    simp only [kindPointMembers, pt] at ha
    generalize W.𝓛 i ^ (-4 : ℝ) = q at *
    simp at ha
    subst ha
    refine ⟨hk, ?_, ?_, by simpa using ht'⟩ <;> simp <;> split_ifs <;> (try simp) <;> linarith
  · obtain ⟨hc, -⟩ := hk
    have hz := couple_re h hc
    obtain ⟨-, hp, hp', -, hz', -⟩ := hc
    obtain ⟨t1, t2⟩ := ht
    intro a ha
    simp [kindPointMembers, pt] at ha
    rcases ha with rfl | rfl
    · exact ⟨hp, by simp, by simp; linarith, by simpa using t1⟩
    · exact ⟨hp', by simp; linarith, by simp; linarith, by simpa using t2⟩

lemma lprod_le {T : Type} (l : List T) (f : T → ℂ) {b : ℝ} (hl : l.length ≤ 2) (hb : 1 ≤ b)
    (hf : ∀ a ∈ l, ‖f a‖ ≤ b) : ‖(l.map f).prod‖ ≤ b ^ 2 := by
  rcases l with _ | ⟨a, _ | ⟨a', _ | ⟨a'', l⟩⟩⟩
  · simpa using one_le_pow₀ (n := 2) hb
  · simpa [sq] using (hf a (by simp)).trans (le_mul_of_one_le_left (by linarith) hb)
  · simpa [sq] using mul_le_mul (hf a (by simp)) (hf a' (by simp)) (norm_nonneg _) (by linarith)
  · simp at hl

lemma norm_list_prod_prod_le_pow_four {T U : Type} (l : List T) (l' : List U) (f : T → U → ℂ) {b : ℝ} (hl : l.length ≤ 2) (hl' : l'.length ≤ 2)
    (hb : 1 ≤ b) (hf : ∀ a ∈ l, ∀ a' ∈ l', ‖f a a'‖ ≤ b) : ‖(l.map fun a => (l'.map (f a)).prod).prod‖ ≤ b ^ 4 := by
  have := lprod_le l (fun a => (l'.map (f a)).prod) hl (one_le_pow₀ (n := 2) hb) fun a ha =>
    lprod_le l' (f a) hl' hb (hf a ha)
  calc _ ≤ (b ^ 2) ^ 2 := this
    _ = _ := by ring

lemma lprod_swap {T U : Type} (l : List T) (l' : List U) (f : T → U → ℂ) :
    (l.map fun a => (l'.map (f a)).prod).prod = (l'.map fun b => (l.map fun a => f a b).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_map_mul, ih]

lemma lprod_inv {T : Type} (l : List T) (f : T → ℂ) : (l.map fun a => (f a)⁻¹).prod = ((l.map f).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_comm]

lemma norm_pr_sh_dat_le (h : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (he : Env W c i) {a : B.P → ℂ} {hi : ℝ} (h1 : 1 ≤ hi)
    (hs : ∀ p, a p ≠ 0 → (nm p : ℝ) ≤ hi) (hn : nsq a ≤ W.𝓛 i) {π : B.Form} (hp : W.Pool c i π)
    {w : ℂ} {v : ℝ} (hv : 0 ≤ v) (hw : W.ι i / 2 - v ≤ w.re) :
    ‖pr a (sh (W.dat π) w)‖ ≤ hi ^ v * W.𝓛 i := by
  obtain ⟨hb, hfin, -⟩ := hm B.toPlaces h.pl
  set S := (hfin hi).1.toFinset
  have hS : ∀ p ∉ S, a p = 0 := fun p hp' => by
    by_contra h'; exact hp' ((hfin hi).1.mem_toFinset.2 (hs p h'))
  obtain ⟨s2, n2⟩ := he.dat π hp (W.ι i / 2) le_rfl
  unfold pr
  rw [tsum_eq_sum (s := S) fun p hp' => by simp [hS p hp']]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ S, ‖a p * sh (W.dat π) w (bar p)‖
      ≤ ∑ p ∈ S, hi ^ v * ((‖a p‖ ^ 2 + ‖sh (W.dat π) ((W.ι i / 2 : ℝ) : ℂ) (bar p)‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun p hp' => ?_
        have hp1 : (nm p : ℝ) ≤ hi := (hfin hi).1.mem_toFinset.1 hp'
        have hnm := cast_nm_pos_of_ax h.pl p
        have hnm1 : 1 ≤ (nm p : ℝ) := by exact_mod_cast (by have := (hb p).2.2.2; omega : 1 ≤ nm p)
        rw [norm_mul, sh_norm h.pl, sh_norm h.pl, Complex.ofReal_re, (hb p).2.1]
        have h2 : (nm p : ℝ) ^ (-w.re) ≤ hi ^ v * (nm p : ℝ) ^ (-(W.ι i / 2)) := by
          calc (nm p : ℝ) ^ (-w.re) ≤ (nm p : ℝ) ^ (v + -(W.ι i / 2)) :=
                Real.rpow_le_rpow_of_exponent_le hnm1 (by linarith)
            _ = (nm p : ℝ) ^ v * (nm p : ℝ) ^ (-(W.ι i / 2)) := Real.rpow_add hnm _ _
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnm.le hp1 hv) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg (a p)) (norm_nonneg (W.dat π (bar p))))
        have h4 := mul_le_mul_of_nonneg_left
          (two_mul_le_add_sq ‖a p‖ (‖W.dat π (bar p)‖ * (nm p : ℝ) ^ (-(W.ι i / 2)))) (Real.rpow_nonneg (by linarith : 0 ≤ hi) v)
        nlinarith
    _ = hi ^ v * ((∑ p ∈ S, ‖a p‖ ^ 2 + ∑ p ∈ S, ‖sh (W.dat π) ((W.ι i / 2 : ℝ) : ℂ) (bar p)‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ hi ^ v * W.𝓛 i := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) v)
        have e1 : ∑ p ∈ S, ‖a p‖ ^ 2 = nsq a := (tsum_eq_sum fun p hp' => by simp [hS p hp']).symm
        have e2 : ∑ p ∈ S, ‖sh (W.dat π) ((W.ι i / 2 : ℝ) : ℂ) (bar p)‖ ^ 2 ≤ nsq (sh (W.dat π) ((W.ι i / 2 : ℝ) : ℂ)) := by
          rw [← Finset.sum_image (s := S) (g := bar) (f := fun q => ‖sh (W.dat π) ((W.ι i / 2 : ℝ) : ℂ) q‖ ^ 2)
            (fun p _ q _ hpq => by rw [← (hb p).1, hpq, (hb q).1])]
          exact s2.sum_le_tsum _ fun q _ => by positivity
        linarith

lemma norm_pr_sh_chG_le (h : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (he : Env W c i) {a : B.P → ℂ} {hi : ℝ} (h1 : 1 ≤ hi)
    (hs : ∀ p, a p ≠ 0 → (nm p : ℝ) ≤ hi) (hn : nsq a ≤ W.𝓛 i) {ξ : KindPoint B} {β : ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hξ : ∀ b ∈ kindPointMembers ξ, W.Pool c i b.1 ∧ W.ι i / 2 - v + |b.2.re| ≤ β.re) :
    ‖pr a (sh (chG W ξ) β)‖ ≤ 4 * (hi ^ v * W.𝓛 i) := by
  obtain ⟨hb, hfin, -⟩ := hm B.toPlaces h.pl
  set S := (hfin hi).1.toFinset
  have hS : ∀ p ∉ S, a p = 0 := fun p hp' => by
    by_contra h'; exact hp' ((hfin hi).1.mem_toFinset.2 (hs p h'))
  have e : ∀ f, pr a f = ∑ p ∈ S, a p * f (bar p) := fun f => tsum_eq_sum fun p hp' => by simp [hS p hp']
  have one : ∀ b ∈ kindPointMembers ξ, ‖pr a (sh (W.chg b) β)‖ ≤ 2 * (hi ^ v * W.𝓛 i) := by
    intro b hb'
    obtain ⟨hp, hr⟩ := hξ b hb'
    have h2 := abs_le.1 (le_refl |b.2.re|)
    have hsplit : pr a (sh (W.chg b) β) = pr a (sh (W.dat (B.star b.1)) (-b.2 + β)) - pr a (sh (W.dat b.1) (b.2 + β)) := by
      rw [e, e, e, ← Finset.sum_sub_distrib, ← sh_sh h.pl, ← sh_sh h.pl]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh]; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have t1 := norm_pr_sh_dat_le h hm he h1 hs hn (pool_star h hp) (w := -b.2 + β) hv (by simp; linarith)
    have t2 := norm_pr_sh_dat_le h hm he h1 hs hn hp (w := b.2 + β) hv (by simp; linarith)
    linarith
  have h0 : 0 ≤ hi ^ v * W.𝓛 i := mul_nonneg (Real.rpow_nonneg (by linarith) v) (by linarith [he.hL])
  rcases hl : kindPointMembers ξ with _ | ⟨b, _ | ⟨b', _ | ⟨b'', l⟩⟩⟩
  · rw [e]
    simp [chG, TowerWithFamilies.J, hl, sh, h0]
  · have : chG W ξ = W.chg b := by simp [chG, TowerWithFamilies.J, hl]
    rw [this]; linarith [one b (by simp [hl])]
  · have e2 : pr a (sh (chG W ξ) β) = pr a (sh (W.chg b) β) + pr a (sh (W.chg b') β) := by
      rw [e, e, e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [chG, TowerWithFamilies.J, hl, sh]; ring
    rw [e2]
    exact (norm_add_le _ _).trans (by linarith [one b (by simp [hl]), one b' (by simp [hl])])
  · have := length_mems_le_two ξ; simp [hl] at this

lemma src_le (h : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (he : Env W c i) {a : B.P → ℂ} {hi : ℝ} (h1 : 1 ≤ hi)
    (hs : ∀ p, a p ≠ 0 → (nm p : ℝ) ≤ hi) (hn : nsq a ≤ W.𝓛 i) {ξ : KindPoint B} {α : ℂ}
    (hξ : ∀ b ∈ kindPointMembers ξ, W.Pool c i b.1 ∧ W.ι i / 2 + |b.2.re| ≤ α.re) : ‖src W a α ξ‖ ≤ W.T i ^ 4 := by
  obtain ⟨hb, -⟩ := hm B.toPlaces h.pl
  have e : pr (sh a α) (chG W ξ) = pr a (sh (chG W ξ) α) := by
    refine tsum_congr fun p => ?_
    simp [sh, (hb p).2.1]; ring
  have := norm_pr_sh_chG_le h hm he h1 hs hn (ξ := ξ) (β := α) le_rfl (by simpa using hξ)
  rw [Real.rpow_zero, one_mul] at this
  unfold src D
  rw [e, Complex.norm_exp, ← exp_L (i := i) h, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (by push_cast; linarith))

end ArtinGaloisProofs.IdlePieceBound
