import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.KernelBound
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {h : ℕ}

abbrev K2 (h : ℕ) := J h ⊕ J h
def qL {X : Type} (q : K2 h → X) : J h → X := fun k => q (Sum.inl k)
def qR {X : Type} (q : K2 h → X) : J h → X := fun k => q (Sum.inr k)

def cfP (x : Bool) (s : ThetaPartIndex h) : ℂ := if s.1.isNone = x then sgn s else 0
def BracketCopyData.P {B : Places} (C : BracketCopyData B h) (x : Bool) (q : J h → ℂ) : B.P → ℂ := comb (cfP x) C.d (C.w q)

lemma norm_thetaPartCoeff_le_one (x : Bool) (s : ThetaPartIndex h) : ‖cfP x s‖ ≤ 1 := by
  unfold cfP; split
  · exact sgn_norm s
  · simp

lemma P_add {B : Places} (C : BracketCopyData B h) (q : J h → ℂ) : C.P true q + C.P false q = C.A q := by
  funext p
  simp only [BracketCopyData.P, BracketCopyData.A, comb, Pi.add_apply, ← Finset.sum_add_distrib, cfP]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨_ | a, b⟩ := s <;> simp

def Dfl (CL CR : BracketCopyData B.toPlaces h) (Y : ℝ) (q : K2 h → ℂ) : ℂ :=
  numReg (CL.P true (qL q)) (CR.P true (qR q)) Y * numReg (CL.P true (qL q)) (CR.P false (qR q)) Y *
    numReg (CL.P false (qL q)) (CR.P true (qR q)) Y * numReg (CL.P false (qL q)) (CR.P false (qR q)) Y
def Br (W : TowerWithFamilies B) (i : W.Fam) (CL CR : BracketCopyData B.toPlaces h) (Y : ℝ) (F : W.K → ℂ) (q : K2 h → ℂ) : ℂ :=
  Dfl CL CR Y q * W.placewiseMean i F (CL.A (qL q) + CR.A (qR q)) - W.placewiseMean i F (CL.A (qL q)) - W.placewiseMean i F (CR.A (qR q)) +
    W.placewiseMean i F 0

def ExponentsAtLeast {B : Places} (C : BracketCopyData B h) (r : ℝ) (q : J h → ℂ) : Prop := ∀ s, r ≤ (C.w q s).re

structure Env (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (CL CR : BracketCopyData B.toPlaces h) (M M1 L ι Y : ℝ) (F : W.K → ℂ)
    (l nF Kb K3 : ℝ) : Prop where
  hmo : ArtinGalois.MeanValueSeriesProperties.Mono
  ax : B.toPlaces.HasBoundedNormMultiplicity
  mean : ArtinGalois.MeanValueSeriesProperties.Mean
  a3 : W.A3 c
  ϑ : 0 < c.ϑ
  okL : CL.KernelCopyHypotheses₂ c.ϑ M L ι
  okR : CR.KernelCopyHypotheses₂ c.ϑ M L ι
  ι0 : 0 < ι
  ιy : ι ≤ c.ϑ / 20
  l1 : 1 ≤ l
  Y1 : 1 ≤ Y
  hM1 : 2 * (Fintype.card (ThetaPartIndex h) : ℝ) * M ≤ M1
  mem : F ∈ W.LenK i l
  nF : W.integralLpNorm 2 F ≤ nF
  l32 : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ M1 * (nm p : ℝ) ^ (-c.ϑ / 2)) → ∀ x ≥ (0 : ℝ),
    Summable (fun p => ‖sh a x p‖ ^ 2) → ‖W.placewiseMean i F a‖ ≤ Kb * W.integralLpNorm 2 F * l ^ x * Real.exp (nsq (sh a x) / 2)
  Kb0 : 0 ≤ Kb
  triv : ∀ (a : B.P → ℂ) (Z : ℝ) (s : Finset (B.P →₀ ℕ)), 1 ≤ Z → (∀ p, ‖a p‖ ≤ M1 ^ 2) →
    (∀ μ ∈ s, (len μ : ℝ) ≤ Z) → ∑ μ ∈ s, ‖mono a μ‖ / fact μ ≤ K3 * Z ^ (2 : ℝ)

variable {CL CR : BracketCopyData B.toPlaces h} {M M1 L ι Y : ℝ} {F : W.K → ℂ} {l nF Kb K3 : ℝ}

lemma KernelCopyHypotheses.M0 {B : Places} {C : BracketCopyData B h} {ϑ M L ι : ℝ} (ok : C.KernelCopyHypotheses₂ ϑ M L ι) (p : B.P) (hp : 1 ≤ (nm p : ℝ)) : 0 ≤ M :=
  nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) ((ok.good (none, false)).bd p))
    (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hp) _)

variable (e : Env W c i CL CR M M1 L ι Y F l nF Kb K3)
include e

lemma comb_ball {S : Type} [Fintype S] {cf : S → ℂ} (hcf : ∀ s, ‖cf s‖ ≤ 1) {d : S → B.P → ℂ}
    (hd : ∀ s, IsBoundedSquareSummableDatum c.ϑ M L (ι / 2) (d s)) {w : S → ℂ} (hw : ∀ s, -c.ϑ / 2 ≤ (w s).re) (p : B.P) :
    ‖comb cf d w p‖ ≤ Fintype.card S * M * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  refine (comb_bd e.hmo e.ax hcf hd hw p).trans (le_of_eq ?_)
  ring_nf

lemma three {q : K2 h → ℂ} {r : ℝ} (hL : ExponentsAtLeast CL r (qL q)) (hR : ExponentsAtLeast CR r (qR q)) (a : B.P → ℂ)
    (ha : a = CL.A (qL q) + CR.A (qR q) ∨ a = CL.A (qL q) ∨ a = CR.A (qR q)) :
    ∃ (cf : ThetaPartIndex h ⊕ ThetaPartIndex h → ℂ), (∀ s, ‖cf s‖ ≤ 1) ∧
      a = comb cf (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL q)) (CR.w (qR q))) := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨Sum.elim sgn sgn, fun s => by cases s <;> exact sgn_norm _, ?_⟩
    funext p; simp [comb, BracketCopyData.A, Fintype.sum_sum_type]
  · refine ⟨Sum.elim sgn 0, fun s => by cases s <;> simp [sgn_norm], ?_⟩
    funext p; simp [comb, BracketCopyData.A, Fintype.sum_sum_type]
  · refine ⟨Sum.elim 0 sgn, fun s => by cases s <;> simp [sgn_norm], ?_⟩
    funext p; simp [comb, BracketCopyData.A, Fintype.sum_sum_type]

def MBd (h : ℕ) (c : Consts) (L l nF Kb : ℝ) : ℝ :=
  Kb * nF * l ^ (c.ϑ / 10) * Real.exp ((Fintype.card (ThetaPartIndex h ⊕ ThetaPartIndex h) : ℝ) ^ 2 * L / 2)

omit e in
lemma ExponentsAtLeast.le {B : Places} {C : BracketCopyData B h} {r r' : ℝ} {q : J h → ℂ} (hq : ExponentsAtLeast C r q) (hr : r' ≤ r) : ExponentsAtLeast C r' q :=
  fun s => hr.trans (hq s)

lemma mean_bd {q : K2 h → ℂ} (hL : ExponentsAtLeast CL (-(c.ϑ / 20)) (qL q)) (hR : ExponentsAtLeast CR (-(c.ϑ / 20)) (qR q)) (a : B.P → ℂ)
    (ha : a = CL.A (qL q) + CR.A (qR q) ∨ a = CL.A (qL q) ∨ a = CR.A (qR q) ∨ a = 0) :
    ‖W.placewiseMean i F a‖ ≤ MBd h c L l nF Kb := by
  have hϑ := e.ϑ
  obtain ⟨cf, hcf, rfl⟩ : ∃ (cf : ThetaPartIndex h ⊕ ThetaPartIndex h → ℂ), (∀ s, ‖cf s‖ ≤ 1) ∧
      a = comb cf (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL q)) (CR.w (qR q))) := by
    rcases ha with ha | ha | ha | ha
    · exact three e hL hR a (Or.inl ha)
    · exact three e hL hR a (Or.inr (Or.inl ha))
    · exact three e hL hR a (Or.inr (Or.inr ha))
    · exact ⟨0, fun s => by simp, by subst ha; funext p; simp [comb]⟩
  set a := comb cf (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL q)) (CR.w (qR q))) with hadef
  have hd : ∀ s, IsBoundedSquareSummableDatum c.ϑ M L (ι / 2) (Sum.elim CL.d CR.d s) := fun s => by
    cases s with
    | inl s => exact e.okL.good s
    | inr s => exact e.okR.good s
  have hw : ∀ s, -(c.ϑ / 20) ≤ (Sum.elim (CL.w (qL q)) (CR.w (qR q)) s).re := fun s => by
    cases s with
    | inl s => exact hL s
    | inr s => exact hR s
  have hball : ∀ p, ‖a p‖ ≤ M1 * (nm p : ℝ) ^ (-c.ϑ / 2) := fun p => by
    refine (comb_ball e hcf hd (fun s => le_trans (by linarith) (hw s)) p).trans ?_
    refine mul_le_mul_of_nonneg_right (le_trans ?_ e.hM1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simp [two_mul, add_mul]
  have hn := normSq_shift_comb_le e.hmo e.ax hcf hd (w := Sum.elim (CL.w (qL q)) (CR.w (qR q))) (x := c.ϑ / 10)
    fun s => by linarith [hw s, e.ιy]
  refine (e.l32 a hball (c.ϑ / 10) (by linarith) hn.1).trans ?_
  have hn0 : 0 ≤ W.integralLpNorm 2 F := Real.rpow_nonneg (integral_nonneg fun g => Real.rpow_nonneg (norm_nonneg _) _) _
  have := e.Kb0
  have h0 : 0 ≤ l ^ (c.ϑ / 10) := Real.rpow_nonneg (le_trans zero_le_one e.l1) _
  have := e.nF
  unfold MBd
  have : (0 : ℝ) ≤ nF := hn0.trans e.nF
  gcongr
  exact hn.2

omit e in
lemma cut_term {B : Places} (a : B.P → ℂ) {Z : ℝ} (hZ : 0 < Z) (hl : ∀ μ : B.P →₀ ℕ, (1 : ℝ) ≤ len μ)
    {μ : B.P →₀ ℕ} (hμ : 3 * Z < len μ) :
    (η₀ (Real.log (len μ / Z)) : ℂ) * mono a μ / (fact μ : ℂ) = 0 := by
  have h1 : 1 ≤ Real.log (len μ / Z) := by
    rw [Real.le_log_iff_exp_le (div_pos (lt_of_lt_of_le one_pos (hl μ)) hZ), le_div_iff₀ hZ]
    nlinarith [Real.exp_one_lt_d9]
  simp [η₀, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h1)]

lemma cut_eq (a : B.P → ℂ) : lengthTruncatedExponential a Y = ∑ μ ∈ (finite_len e.hmo e.ax (3 * Y)).toFinset,
    (η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ / (fact μ : ℂ) := by
  unfold lengthTruncatedExponential
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_contra hh
  exact hμ (cut_term a (lt_of_lt_of_le one_pos e.Y1)
    (fun μ => by exact_mod_cast ((e.hmo _ e.ax).2.2.2.1 μ μ).2.1) (not_le.1 hh))

def NBd (K3 Y : ℝ) : ℝ := K3 * (3 * Y) ^ (2 : ℝ)

lemma num_bd (x x' : Bool) {q : K2 h → ℂ} (hL : ExponentsAtLeast CL (-(c.ϑ / 20)) (qL q)) (hR : ExponentsAtLeast CR (-(c.ϑ / 20)) (qR q)) :
    ‖numReg (CL.P x (qL q)) (CR.P x' (qR q)) Y‖ ≤ NBd K3 Y := by
  have hϑ := e.ϑ
  rw [numReg, cut_eq e]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun μ _ => ?_)
    (e.triv (pw (CL.P x (qL q)) (CR.P x' (qR q))) _ _ (by linarith [e.Y1]) (fun p => ?_) fun μ hμ => by simpa using hμ))
  · rw [norm_div, norm_mul, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ?_) (Nat.cast_nonneg _)
    rw [Complex.norm_real, η₀, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have hp := one_le_nm₂ e.hmo e.ax p
    have hM := KernelCopyHypotheses.M0 e.okL p hp
    have key : ∀ (C : BracketCopyData B.toPlaces h), C.KernelCopyHypotheses₂ c.ϑ M L ι → ∀ (r : J h → ℂ) (b : Bool) (p : B.P),
        ExponentsAtLeast C (-(c.ϑ / 20)) r → ‖C.P b r p‖ ≤ M1 := fun C ok r b p hr => by
      refine (comb_ball e (norm_thetaPartCoeff_le_one b) ok.good (fun s => le_trans (by linarith) (hr s)) p).trans ?_
      refine le_trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hM)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_nm₂ e.hmo e.ax p) (by linarith))) (le_trans ?_ e.hM1)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (ThetaPartIndex h))) hM]
    rw [pw, norm_mul, sq]
    exact mul_le_mul (key CL e.okL _ x p hL) (key CR e.okR _ x' _ hR) (norm_nonneg _)
      (le_trans (norm_nonneg _) (key CL e.okL _ x p hL))

def BBd (h : ℕ) (c : Consts) (L l nF Kb K3 Y : ℝ) : ℝ := (NBd K3 Y ^ 4 + 3) * MBd h c L l nF Kb

lemma norm_Br_le_BBd {q : K2 h → ℂ} (hL : ExponentsAtLeast CL (-(c.ϑ / 20)) (qL q)) (hR : ExponentsAtLeast CR (-(c.ϑ / 20)) (qR q)) :
    ‖Br W i CL CR Y F q‖ ≤ BBd h c L l nF Kb K3 Y := by
  have hD : ‖Dfl CL CR Y q‖ ≤ NBd K3 Y ^ 4 := by
    simp only [Dfl, norm_mul]
    have := num_bd e true true hL hR
    have := num_bd e true false hL hR
    have := num_bd e false true hL hR
    have := num_bd e false false hL hR
    have h0 : 0 ≤ NBd K3 Y := le_trans (norm_nonneg _) (num_bd e true true hL hR)
    rw [show NBd K3 Y ^ 4 = NBd K3 Y * NBd K3 Y * NBd K3 Y * NBd K3 Y by ring]
    gcongr
  have m := fun a ha => mean_bd e hL hR a ha
  refine (norm_add_le _ _).trans (le_trans (add_le_add (((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl))) le_rfl) ?_)
  rw [norm_mul]
  have h1 := m _ (Or.inl rfl)
  have h2 := m _ (Or.inr (Or.inl rfl))
  have h3 := m _ (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := m _ (Or.inr (Or.inr (Or.inr rfl)))
  have := mul_le_mul hD h1 (norm_nonneg _) (le_trans (norm_nonneg _) hD)
  unfold BBd
  linarith

lemma Br_eq_zero₂ {q : K2 h → ℂ} (hq : qα (qL q) = 0 ∨ qα (qR q) = 0) : Br W i CL CR Y F q = 0 := by
  have key : ∀ (C : BracketCopyData B.toPlaces h) (r : J h → ℂ), qα r = 0 → ∀ x, C.P x r = 0 := fun C r hr x => by
    funext p
    simp only [BracketCopyData.P, comb, cfP, Pi.zero_apply, Fintype.sum_prod_type, Fintype.sum_bool, BracketCopyData.w, BracketCopyData.d, hr, sgn]
    refine Finset.sum_eq_zero fun o _ => ?_
    split <;> simp
  have hone : lengthTruncatedExponential (0 : B.P → ℂ) Y = 1 := by
    unfold lengthTruncatedExponential
    rw [finsum_eq_single _ 0 fun μ hμ => ?_]
    · have hl : Real.log ((1 : ℝ) / Y) ≤ 0 := by
        rw [one_div, Real.log_inv]; linarith [Real.log_nonneg e.Y1]
      have h1 := Real.smoothTransition.one_of_one_le (x := 1 - Real.log ((1 : ℝ) / Y)) (by linarith)
      simp [η₀, len, fact, mono]
      exact Real.log_nonneg e.Y1
    · obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hμ
      have : mono (0 : B.P → ℂ) μ = 0 :=
        Finset.prod_eq_zero hp (by simp [Finsupp.mem_support_iff.1 hp])
      simp [this]
  have hp0 : ∀ a : B.P → ℂ, pw (0 : B.P → ℂ) a = 0 ∧ pw a (0 : B.P → ℂ) = 0 := fun a =>
    ⟨by funext p; simp [pw], by funext p; simp [pw]⟩
  rcases hq with hq | hq
  · have hA : CL.A (qL q) = 0 := by rw [← P_add, key _ _ hq, key _ _ hq, add_zero]
    have : Dfl CL CR Y q = 1 := by simp [Dfl, numReg, key _ _ hq, hp0, hone]
    simp [Br, this, hA]
  · have hA : CR.A (qR q) = 0 := by rw [← P_add, key _ _ hq, key _ _ hq, add_zero]
    have : Dfl CL CR Y q = 1 := by simp [Dfl, numReg, key _ _ hq, hp0, hone]
    simp [Br, this, hA]

omit e in
lemma w_diff {B : Places} (C : BracketCopyData B h) (s : ThetaPartIndex h) (q : J h → ℂ) : DifferentiableAt ℂ (fun q => C.w q s) q := by
  have hap : ∀ k : J h, DifferentiableAt ℂ (fun q : J h → ℂ => q k) q := fun k => differentiableAt_apply k q
  obtain ⟨_ | a, b⟩ := s <;> cases b <;>
    simp only [BracketCopyData.w, qα, leftCoordinates, if_true, Bool.false_eq_true, if_false, add_zero] <;>
    first
    | exact differentiableAt_const _
    | exact (hap _).const_add _
    | exact (hap _).sub_const _
    | exact ((hap _).sub_const _).add (hap _)

lemma differentiableAt_Br_update_of_Wr (q : K2 h → ℂ) (k : K2 h) {z : ℂ}
    (hL : ExponentsAtLeast CL (-(c.ϑ / 20)) (qL (Function.update q k z))) (hR : ExponentsAtLeast CR (-(c.ϑ / 20)) (qR (Function.update q k z))) :
    DifferentiableAt ℂ (fun z => Br W i CL CR Y F (Function.update q k z)) z := by
  have hϑ := e.ϑ
  set g : ℂ → K2 h → ℂ := fun z => Function.update q k z with hg
  have hgd : ∀ z, DifferentiableAt ℂ g z := fun z => differentiableAt_pi.2 fun m => by
    by_cases hm : m = k
    · subst hm; simp [hg]
    · simp [hg, hm]
  have hwd : ∀ (z : ℂ) (s : ThetaPartIndex h ⊕ ThetaPartIndex h),
      DifferentiableAt ℂ (fun z => Sum.elim (CL.w (qL (g z))) (CR.w (qR (g z))) s) z := by
    intro z s
    have hl : DifferentiableAt ℂ (fun z => qL (g z)) z :=
      differentiableAt_pi.2 fun m => differentiableAt_pi.1 (hgd z) (Sum.inl m)
    have hr : DifferentiableAt ℂ (fun z => qR (g z)) z :=
      differentiableAt_pi.2 fun m => differentiableAt_pi.1 (hgd z) (Sum.inr m)
    rcases s with s | s
    · exact DifferentiableAt.fun_comp' (𝕜 := ℂ) (f := fun z => qL (g z)) (x := z) (w_diff CL s _) hl
    · exact DifferentiableAt.fun_comp' (𝕜 := ℂ) (f := fun z => qR (g z)) (x := z) (w_diff CR s _) hr
  set U : Set ℂ := {z | ∀ s, -c.ϑ / 2 < (Sum.elim (CL.w (qL (g z))) (CR.w (qR (g z))) s).re} with hU
  have hUo : IsOpen U := by
    simp only [hU, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun z => (hwd z s).continuousAt))
  have hzU : z ∈ U := fun s => by
    cases s with
    | inl s => exact lt_of_lt_of_le (by linarith) (hL s)
    | inr s => exact lt_of_lt_of_le (by linarith) (hR s)
  have hd : ∀ s, IsBoundedSquareSummableDatum c.ϑ M L (ι / 2) (Sum.elim CL.d CR.d s) := fun s => by
    cases s with
    | inl s => exact e.okL.good s
    | inr s => exact e.okR.good s
  have hmean : ∀ cf : ThetaPartIndex h ⊕ ThetaPartIndex h → ℂ, (∀ s, ‖cf s‖ ≤ 1) → DifferentiableAt ℂ (fun z =>
      W.placewiseMean i F (comb cf (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL (g z))) (CR.w (qR (g z)))))) z := fun cf hcf =>
    ((((e.mean B c W e.ax e.a3).2 i l e.l1 F e.mem).2.2.2.2 U _ M1 hUo
      (fun p z _ => (comb_diff e.hmo e.ax (hwd z) p).differentiableWithinAt)
      (fun z hz p => (comb_ball e hcf hd (fun s => (hz s).le) p).trans (by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ e.hM1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        simp [two_mul, add_mul]))).differentiableAt (hUo.mem_nhds hzU))
  have hP : ∀ (x : Bool) (p : B.P), DifferentiableAt ℂ (fun z => CL.P x (qL (g z)) p) z ∧
      DifferentiableAt ℂ (fun z => CR.P x (qR (g z)) p) z := fun x p =>
    ⟨comb_diff e.hmo e.ax (fun s => hwd z (Sum.inl s)) p, comb_diff e.hmo e.ax (fun s => hwd z (Sum.inr s)) p⟩
  have hnum : ∀ x x', DifferentiableAt ℂ (fun z => numReg (CL.P x (qL (g z))) (CR.P x' (qR (g z))) Y) z := fun x x' => by
    simp only [numReg, cut_eq e, mono, Finsupp.prod, pw]
    exact DifferentiableAt.fun_sum fun μ _ => ((diff_prod _ fun p => ((hP x p).1.mul (hP x' _).2).pow _).const_mul _).div_const _
  have e1 : ∀ z, CL.A (qL (g z)) + CR.A (qR (g z)) =
      comb (Sum.elim sgn sgn) (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL (g z))) (CR.w (qR (g z)))) := fun z => by
    funext p; simp [comb, BracketCopyData.A, Fintype.sum_sum_type]
  have e2 : ∀ z, CL.A (qL (g z)) =
      comb (Sum.elim sgn 0) (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL (g z))) (CR.w (qR (g z)))) := fun z => by
    funext p; simp [comb, BracketCopyData.A, Fintype.sum_sum_type]
  have e3 : ∀ z, CR.A (qR (g z)) =
      comb (Sum.elim 0 sgn) (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL (g z))) (CR.w (qR (g z)))) := fun z => by
    funext p; simp [comb, BracketCopyData.A, Fintype.sum_sum_type]
  have m1 := hmean (Sum.elim sgn sgn) fun s => by cases s <;> exact sgn_norm _
  have m2 := hmean (Sum.elim sgn 0) fun s => by cases s <;> simp [sgn_norm]
  have m3 := hmean (Sum.elim 0 sgn) fun s => by cases s <;> simp [sgn_norm]
  simp only [← e1] at m1; simp only [← e2] at m2; simp only [← e3] at m3
  exact ((((((hnum true true).mul (hnum true false)).mul (hnum false true)).mul (hnum false false)).mul m1).sub m2).sub m3
    |>.add_const _

end ArtinGaloisProofs.EmptyConfigurationTerm
