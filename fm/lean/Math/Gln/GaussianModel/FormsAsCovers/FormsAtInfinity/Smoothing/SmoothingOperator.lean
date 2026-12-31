import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.KahlerIdentity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.CartanFormula

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix MeasureTheory

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {ι : Type} {a t j k : ℤ} {d : ℕ} {x : Point n}

def kept : Bool → Period n → Coef n
  | false => eulerC
  | true => Sum.elim βC fun k => ∑ i, invEntryCoef k i * pC i

def mate : Bool → Period n → Coef n
  | false => Sum.elim dualP 0
  | true => Sum.elim 0 (timesG dualP)

def keep (q : Bool × Bool) : FormOperator n := clOp q.1 q.2 (kept q.1)

def partner (q : Bool × Bool) : FormOperator n := clOp (!q.1) q.2 (mate q.1)

lemma kept_false : (kept false · x) = Sum.elim x.2.1 (-x.2.2) := funext fun _ => eulerC_apply ..
lemma kept_true : (kept true · x) = Sum.elim (beta x) ((gm x)⁻¹ *ᵥ x.2.1) := by
  ext (_ | _) <;> simp [kept, beta_apply, mulVec, dotProduct, gm]
lemma mate_false : (mate false · x) = Sum.elim (tau x) 0 := by ext (_ | _) <;> rfl
lemma mate_true : (mate true · x) = Sum.elim (0 : Fin n → ℂ) (tau x ᵥ* gm x) := by ext (_ | _); exacts [rfl, timesG_dual _]

lemma ac_clOp (o o' e e' : Bool) (h k : Period n → Coef n) (c : ℂ) (s : o ≠ o' → ∀ x ∈ dom n, (h · x) ⬝ᵥ (k · x) = c) :
    ac (clOp o e h) (clOp o' e' k) = if o ≠ o' ∧ e = e' then algebraMap ℂ _ (tw e c) else 0 := by
  have key (e e' : Bool) (h k : Period n → Coef n) (s : ∀ x ∈ dom n, (h · x) ⬝ᵥ (k · x) = c) :
      ac (clOp true e h) (clOp false e' k) = if e' = e then algebraMap ℂ _ (tw e c) else 0 := by
    refine (ac_wedgeOp_contractOp ..).trans (if_congr .rfl ?_ rfl)
    rw [← mul.commutes]; exact mul_congr fun x m => by rw [Coef.bar_apply, Coef.sum_apply]; exact congrArg _ (s x m)
  cases o <;> cases o'
  · exact (ac_contractOp ..).trans (by simp)
  · rw [ac_comm, key _ _ _ _ fun x m => (dotProduct_comm ..).trans (s (by simp) x m)]; by_cases h : e = e' <;> simp [h]
  · rw [key _ _ _ _ (s (by simp))]; simp [eq_comm]
  · exact (ac_wedgeOp ..).trans (by simp)

lemma pi_tau (m : x ∈ dom n) : (gm x)⁻¹ *ᵥ x.2.1 ⬝ᵥ tau x ᵥ* gm x = 1 := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, gm_inv m, vecMul_one, tau_p m]

lemma ac_keep (q r) : ac (keep q) (keep r : FormOperator n) = 0 := by
  refine (ac_clOp _ _ _ _ _ _ 0 ?_).trans (by simp)
  have (x : Point n) : (kept true · x) ⬝ᵥ (kept false · x) = 0 := by
    rw [kept_true, kept_false]; simp [dotProduct_comm _ x.2.2, dotProduct_mulVec, beta]
  cases q.1 <;> cases r.1 <;> simp only [ne_eq, not_true, false_imp_iff]
  exacts [fun _ x _ => (dotProduct_comm ..).trans (this x), fun _ x _ => this x]

lemma ac_partner (q r) : ac (keep q) (partner r : FormOperator n) = if q = r then 1 else 0 := by
  obtain ⟨o, e⟩ := q; obtain ⟨p, f⟩ := r
  refine (ac_clOp o (!p) e f (kept o) (mate p) (if o = p then 1 else 0) fun h x m => ?_).trans (by cases o <;> cases p <;> simp)
  cases o <;> cases p <;> simp at h
  · rw [kept_false, mate_false]; simp [dotProduct_comm x.2.1 (tau x), tau_p m]
  · rw [kept_true, mate_true]; simp [pi_tau m]

lemma commute_keep_lefschetz (q) : Commute (keep q) (lefschetzContraction : FormOperator n) := by
  have (e : Bool) (j : Fin n) : keep q * contractOp e (zeta j) = -(contractOp e (zeta j) * keep q) := by
    refine eq_neg_of_add_eq_zero_left ((ac_clOp q.1 false q.2 e _ _ 0 fun h x m => ?_).trans (by simp))
    rw [Bool.eq_true_of_not_eq_false h, kept_true, zeta_eq, sumElim_dotProduct_sumElim, dotProduct_smul, pi_tau m]; simp
  exact .sum_right _ _ _ fun j _ => by rw [commute_iff_eq, ← mul_assoc, this, neg_mul, mul_assoc, this]; noncomm_ring

def smoothingCorrectionStep (q : Bool × Bool) (T : FormOperator n) : FormOperator n := ac (keep q) (partner q * T * (keep q * partner q))

def smoothingCorrection (T : FormOperator n) : FormOperator n := (univ : Finset (Bool × Bool)).toList.foldr smoothingCorrectionStep T

lemma commute_keep_correction (q) (T : FormOperator n) : Commute (keep q) (smoothingCorrection T) := by
  have m : q ∈ (univ : Finset (Bool × Bool)).toList := by simp
  unfold smoothingCorrection; generalize (univ : Finset (Bool × Bool)).toList = L at m
  induction L with
  | nil => simp at m
  | cons r L h =>
    rw [List.foldr_cons, smoothingCorrectionStep]; generalize L.foldr smoothingCorrectionStep T = S at h
    by_cases e : q = r
    · subst e; generalize partner q * S * _ = U
      simp only [commute_iff_eq, ac, mul_add, add_mul, ← mul_assoc, sq_of_ac (ac_keep q q)]
      simp [mul_assoc, sq_of_ac (ac_keep q q)]
    have s : SemiconjBy (keep q) S S := h (by simpa [e] using m)
    have u : SemiconjBy (keep q : FormOperator n) (keep r) (-keep r) := (eq_neg_of_add_eq_zero_left (ac_keep q r)).trans (neg_mul ..).symm
    have v : SemiconjBy (keep q : FormOperator n) (partner r) (-partner r) :=
      (eq_neg_of_add_eq_zero_left ((ac_partner q r).trans (by simp [e]))).trans (neg_mul ..).symm
    have w := (v.mul_right s).mul_right (u.mul_right v)
    exact Eq.trans ((u.mul_right w).add_right (w.mul_right u)) (by unfold ac; noncomm_ring)

def newton (n : ℕ) : Kernel n (ℝ × Flat n) := (exists_newton n).choose

def K₁ (δ : ℂ) : FormOperator n := δ ^ 2 • (smoothingCorrection (avg (newton n) δ) * lefschetzContraction)

def smoother (ε : ℝ) (L : List ℕ) : FormOperator n := (L.map fun d : ℕ => 1 - hat (K₁ (ε ^ d))).prod

def homotopy (ε : ℝ) : List ℕ → FormOperator n
  | [] => 0
  | d :: L => homotopy ε L + K₁ (ε ^ d) * smoother ε L

lemma smoother_cons (ε d L) : (smoother ε (d :: L) : FormOperator n) = (1 - hat (K₁ (ε ^ d))) * smoother ε L := rfl

lemma d₁_smoother (ε L) : Commute d₁ (smoother ε L : FormOperator n) :=
  .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => (Commute.one_right _).sub_right (d₁_hat _))

lemma d₂_smoother (ε L) : Commute d₂ (smoother ε L : FormOperator n) :=
  .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => (Commute.one_right _).sub_right (d₂_hat _))

theorem hat_homotopy (ε L) : hat (homotopy ε L : FormOperator n) = 1 - smoother ε L := by
  induction L with
  | nil => simp [homotopy, hat, smoother]
  | cons d L h =>
    have (A B : FormOperator n) : hat (A + B) = hat A + hat B := by unfold hat; noncomm_ring
    rw [homotopy, this, h, (hat_mul (d₁_smoother ε L) (d₂_smoother ε L)).1, smoother_cons]; noncomm_ring

variable [Small ι]

lemma nat_kept (o) : IsNaturalVectorOrDifferential (n := n) ι o (kept o) ∧ IsNaturalVectorOrDifferential (n := n) ι (!o) (mate o) := by
  cases o
  · exact ⟨⟨_, _, nat_p, sym_a.neg, fun z h => by rw [kept_false]; simp [per_false, gm_nat h, pS, aS]⟩,
      _, _, sym_t.vecMul sym_g, .const 0, fun z h => by rw [mate_false]; simp [per_true, gS, tS, vecMul_smul, smul_vecMul, gm_inv h]⟩
  · exact ⟨⟨_, _, sym_a, nat_p, fun z h => by rw [kept_true]; simp [per_true, nat, pS, aS, beta, smul_vecMul]⟩,
      _, _, .const 0, sym_t.vecMul sym_g, fun z h => by rw [mate_true]; simp [per_false, gS, tS, vecMul_smul]⟩

lemma Central.close_smoothingCorrection {T : ι → FormOperator n} (c : Central a 0 T) : Close a 0 (fun i => smoothingCorrection (T i)) T := by
  unfold Tail.smoothingCorrection
  induction (univ : Finset (Bool × Bool)).toList with
  | nil => exact .refl c.mem
  | cons q L h =>
    have u := (nat_kept (n := n) (ι := ι) q.1).1.isNat (a := a) q.2
    have v := (nat_kept (n := n) (ι := ι) q.1).2.isNat (a := a) q.2
    have w := u.mul v (m := 0) rfl
    have p := (((Close.refl v.gains).mul h).trans (c.comm v)).mul (.refl w.gains)
    have r := Close.refl u.gains
    refine (((r.mul p).trans (((c.comm u).mul (.refl (gains_mul v.gains w.gains))).cast (by simp only [mul_assoc]) rfl)).add
      (p.mul r)).cast rfl (funext fun i => ?_)
    change T i = T i * keep q * (partner q * (keep q * partner q)) + T i * partner q * (keep q * partner q) * keep q
    have e : keep q * partner q = 1 - partner q * (keep q : FormOperator n) := eq_sub_of_add_eq ((ac_partner q q).trans (by simp))
    have z : partner q * partner q = (0 : FormOperator n) := sq_of_ac ((ac_clOp _ _ _ _ _ _ 0 (by simp)).trans (by simp))
    have : partner q * (keep q * partner q) = (partner q : FormOperator n) := by rw [e, mul_sub, ← mul_assoc, z]; simp
    rw [mul_assoc (T i) (partner q), this, mul_assoc, e]; noncomm_ring

lemma K₁_eq (i : ι) : (K₁ (pw d i) : FormOperator n) = pw (d + d) i • (smoothingCorrection (avg (newton n) (pw d i)) * lefschetzContraction) := by rw [K₁, scalePow_add, sq]

lemma K₁_gains (h : 0 ≤ a ∧ 0 ≤ t ∧ a ≤ t + d) : (fun i : ι => (K₁ (pw d i) : FormOperator n)) ∈ gains a t (d + d) := by
  simp only [K₁_eq]
  refine gains_mono (pw_smul_mem_gains (gains_mul (k := 0) (A := fun i => smoothingCorrection (avg (newton n) (pw d i))) ?_ isNat_lefschetz.gains) _)
  unfold smoothingCorrection
  induction (univ : Finset (Bool × Bool)).toList with
  | nil => exact avg_gains _ h
  | cons q L h =>
    have u := ((nat_kept (n := n) (ι := ι) q.1).1.isNat (a := a) q.2).gains (t := t)
    have v := ((nat_kept (n := n) (ι := ι) q.1).2.isNat (a := a) q.2).gains (t := t)
    have w := gains_mul (gains_mul v h) (gains_mul u v)
    convert add_mem (gains_mono (l := 0) (gains_mul u w)) (gains_mono (gains_mul w u)) using 1
    ext1; simp only [List.foldr_cons, Pi.add_apply, Pi.mul_apply]; rfl

lemma step_gains (h : 0 ≤ a ∧ 0 ≤ t ∧ a ≤ t + d) (o : k ≤ 0 ∧ k ≤ 2 * (d - a)) :
    (fun i : ι => (1 - hat (K₁ (pw d i)) : FormOperator n)) ∈ gains a t k := by
  have p := (nat_d₁ (ι := ι) (n := n) (a := a)).gains (t := t)
  have q := (nat_d₂ (ι := ι) (n := n) (a := a)).gains (t := t)
  have r := K₁_gains (ι := ι) (n := n) h
  exact sub_mem (gains_mono gains_one o.1) (sub_mem (add_mem (sub_mem (gains_mono (l := k) (gains_mul (gains_mul p q) r))
    (gains_mono (gains_mul (gains_mul p r) q))) (gains_mono (gains_mul (gains_mul q r) p))) (gains_mono (gains_mul (gains_mul r q) p)))

theorem exists_parametrix (n) : ∃ φ : Bump n, ∀ (ι : Type) [Small ι] (d : ℕ), 3 ≤ d → (fun i : ι =>
    pw (d + d) i • (avg (newton n) (pw d i) * mirrorLap) - (avg φ.kernel (pw d i) - 1)) ∈ gains (d + 1) 1 1 := by
  obtain ⟨φ, -, g⟩ := (exists_newton n).choose_spec
  refine ⟨φ, fun ι _ d o j W w => ?_⟩
  have one {j : ℤ} {W : ι → Forms n} (w : W ∈ cls (d + 1) 1 j) (e u) : J (d + 1) 1 d (j - 1 + d) fun z : Pt ι n =>
      der e (fun z => W z.1 (ScaledFlatTranslation d z)) z (0, u) - pw d z.1 • wd e (mirrorV u) (W z.1) (ScaledFlatTranslation d z) :=
    ((J.der_flat w (by omega) e u).sub (((J.along (d := d) w ((mirror_rough u).shifted d).2 e).scale d).scale d).mono).congr fun z h => by
      simp [wd_apply (Ph_mem_dom d h), wirtinger_smul_right, wirtinger_sub_right, pw_ne_zero₂, smul_sub]
  have flat {j G} (g : J (ι := ι) (n := n) (d + 1) 1 d j G) (e u) : J (d + 1) 1 d (j - 1) fun z => der e G z (0, u) := by
    simpa using g.tame (by omega) (by omega) e 0 u
  have two (u : Flat n) : J (d + 1) 1 d (j + 1) fun z : Pt ι n => pw (d + d) z.1 • wd false (mirrorV u) (wd true (mirrorV u) (W z.1)) (ScaledFlatTranslation d z) -
      der false (fun z => der true (fun z => W z.1 (ScaledFlatTranslation d z)) z (0, u)) z (0, u) := by
    have v := pw_smul_mem_cls ((Span.isNat (X := fun _ : ι => mirrorV u) (mirror_rough u) true).gains j W w) d
    refine (Span.neg (Span.add (J.mono (l := j + 1) (one v false u)) (J.mono (l := j + 1) (flat (one w true u) false u)))).congr fun z h => ?_
    have sub {F G : Pt ι n → ExteriorFockSpace (Idx n)} (f : IsSmoothFamily₂ F) (g : IsSmoothFamily₂ G) (u) : der false (fun z => F z - G z) z u = der false F z u - der false G z u :=
      wirtinger_sub (f.diff h) (g.diff h) _ _
    have s := (J.of (d := d) v).sm
    simp only [map_smul, Forms.smul_apply, scalePow_add] at s ⊢
    rw [sub (flat (J.of w) true u).sm s]; module
  refine J.cls (k := newton n) (Span.sum univ fun b => two (Pi.single b 1)) ?_
  simp only [sum_sub_distrib]
  refine IsAvg.sub (V := fun i => (pw (d + d) i • (avg (newton n) (pw d i) * mirrorLap) : FormOperator n) (W i))
    (W := fun i => avg φ.kernel (pw d i) (W i) - W i) ?_ ⟨J.sm (Span.sum _ fun _ => flat (flat (J.of w) _ _) _ _), fun i x h => ?_⟩
  · convert isAvg (newton n) d fun i => pw (d + d) i • mirrorLap (W i) using 2
    · simp [mirrorLap, smul_sum, -Fintype.sum_sum_type]
    · simp
  have := g _ (contDiff_comp_flatTranslate (W i) (pw d i) h)
  rw [smul_zero, flatTranslation_zero h] at this
  rw [Forms.sub_apply, avg_apply _ _ _ h]
  have e {F : Pt ι n → ExteriorFockSpace (Idx n)} (s : IsSmoothFamily₂ F) (e u v) : der e F (i, x, v) (0, u) = wirtingerDeriv e (fun v => F (i, x, v)) v u :=
    wirtinger_eq_of_eq_on_line (s.diff (z := (i, x, v)) h) ((s.slice i h).differentiable (by simp) _) (by simp) e
  simp only [e (flat (J.of w) _ _).sm, e (J.of (d := d) w).sm]
  exact this.symm

theorem exists_step (n) : ∃ φ : Bump n, ∀ (ι : Type) [Small ι] (d : ℕ), 3 ≤ d →
    (fun i : ι => 1 - hat (K₁ (pw d i)) - avg φ.kernel (pw d i)) ∈ gains (d + 1) 1 1 := by
  refine (exists_parametrix n).imp fun φ p ι _ d o => ?_
  have c : Central (d + 1) 0 fun i : ι => avg (newton n) (pw d i) := ⟨avg_gains _, fun b => gains_mono (avg_commutes _ b)⟩
  have u := nat_d₁ (ι := ι) (n := n) (a := d + 1); have v := nat_d₂ (ι := ι) (n := n) (a := d + 1)
  have l := Close.refl (isNat_lefschetz (ι := ι) (n := n) (a := d + 1)).gains
  have m {k B} (b : IsNat (ι := ι) (n := n) (d + 1) k B) := ((((Close.refl b.gains).mul c.close_smoothingCorrection).cast rfl rfl).trans (c.comm b)).mul l
  have h : Close (d + 1) (0 + (-(d + 1) + -(d + 1))) (fun i : ι => hat (smoothingCorrection (avg (newton n) (pw d i)) * lefschetzContraction))
      fun i => avg (newton n) (pw d i) * hat lefschetzContraction := by
    refine ((((m (u.mul v rfl)).sub (((m u).mul (.refl v.gains)).cast rfl rfl)).add (((m v).mul (.refl u.gains)).cast rfl rfl)).sub
      ((((c.close_smoothingCorrection.mul l).mul (.refl v.gains)).mul (.refl u.gains)).cast rfl rfl)).cast ?_ ?_ <;> ext1 i <;>
      simp only [hat, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, mul_assoc, mul_sub, mul_add]
  convert sub_mem (p ι d o) (gains_mono (pw_smul_mem_gains (h.trans ((Close.refl c.mem).mul (kahler (by omega)))).diff (d + d))) with i
  have (c : ℂ) (A : FormOperator n) : hat (c • A) = c • hat A := by simp only [hat, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
  simp only [K₁_eq, this, Pi.sub_apply, Pi.mul_apply, mul_neg]; module

def smooth (L : List ℕ) : (ι → Forms n) →ₗ[ℂ] ι → Forms n := .pi fun i => smoother (Small.eps i) L ∘ₗ .proj i

lemma smooth_apply (L) (W : ι → Forms n) (i) : smooth L W i = smoother (Small.eps i) L (W i) := rfl

lemma smooth_cons (L) (W : ι → Forms n) : smooth (d :: L) W = fun i => (1 - hat (K₁ (pw d i))) (smooth L W i) := by
  simp only [pw, zpow_natCast, Complex.ofReal_pow]; rfl

lemma smooth_append (L M) (W : ι → Forms n) : smooth (L ++ M) W = smooth L (smooth M W) := by
  ext1; simp [smooth_apply, smoother]

lemma smooth_mem_cls_sub {M : ℕ} {W : ι → Forms n} (w : W ∈ cls M M j) (L : List ℕ) : smooth L W ∈ cls M M (j - 2 * M * L.length) := by
  induction L with
  | nil => exact cls_mono w (by simp)
  | cons d L h =>
    rw [smooth_cons]
    exact cls_mono (step_gains (k := -(2 * M)) (by omega) (by omega) _ _ h) (by push_cast [List.length_cons]; linarith)

def familyHomotopy (L : List ℕ) : (ι → Forms n) →ₗ[ℂ] ι → Forms n := .pi fun i => homotopy (Small.eps i) L ∘ₗ .proj i

lemma familyHomotopy_cons (L) (W : ι → Forms n) : familyHomotopy (d :: L) W = familyHomotopy L W + fun i => K₁ (pw d i) (smooth L W i) := by
  simp only [pw, zpow_natCast, Complex.ofReal_pow]; rfl

lemma familyHomotopy_append (L M) (W : ι → Forms n) : familyHomotopy (L ++ M) W = familyHomotopy M W + familyHomotopy L (smooth M W) := by
  induction L with
  | nil => exact (add_zero _).symm
  | cons d L h => rw [List.cons_append, familyHomotopy_cons, familyHomotopy_cons, h, smooth_append, add_assoc]

lemma homotopy_mem_cls_sub {M : ℕ} {W : ι → Forms n} (w : W ∈ cls M M j) (L : List ℕ) : familyHomotopy L W ∈ cls M M (j - 2 * M * L.length) := by
  induction L with
  | nil => exact zero_mem _
  | cons d L h =>
    rw [familyHomotopy_cons]
    exact cls_mono (add_mem h (cls_mono (K₁_gains (d := d) (by omega) _ _ (smooth_mem_cls_sub w L)))) (by push_cast [List.length_cons]; linarith)

lemma familyHomotopy_good {W : ι → Forms n} (w : W ∈ cls 3 1 j) {L : List ℕ} (o : ∀ d ∈ L, 3 ≤ d) : smooth L W ∈ cls 3 1 j ∧ familyHomotopy L W ∈ cls 3 1 j := by
  induction L with
  | nil => exact ⟨w, zero_mem _⟩
  | cons d L h =>
    obtain ⟨o, l⟩ := List.forall_mem_cons.1 o
    rw [familyHomotopy_cons, smooth_cons]
    exact ⟨cls_mono (step_gains (d := d) (k := 0) (by omega) (by omega) _ _ (h l).1), add_mem (h l).2 (cls_mono (K₁_gains (d := d) (by omega) _ _ (h l).1))⟩

theorem exists_smoother (n : ℕ) {a M : ℕ} (h : 3 ≤ a) (m : a ≤ M) (N : ℕ) : ∃ L, (∀ d ∈ L, 3 ≤ d) ∧ ∀ (ι : Type) [Small ι] (j : ℤ),
    ∀ W ∈ cls (ι := ι) (n := n) a 1 j, smooth L W ∈ cls 3 1 j ⊔ cls M M (j + N) ∧ familyHomotopy L W ∈ cls M 1 j ⊔ cls M M (j + N) := by
  induction a, h using Nat.le_induction with
  | base => exact ⟨[], by simp, fun _ _ _ _ w => ⟨Submodule.mem_sup_left w, zero_mem _⟩⟩
  | succ d o h =>
    obtain ⟨L, l, h⟩ := h (by omega); obtain ⟨φ, s⟩ := exists_step n
    refine ⟨L ++ .replicate (N + 2 * M * L.length) d, List.forall_mem_append.2 ⟨l, by simp [o]⟩, fun ι _ j W w => ?_⟩
    have (k : ℕ) : smooth (.replicate k d) W ∈ cls d 1 j ⊔ cls (d + 1) 1 (j + k) := by
      induction k with
      | zero => exact Submodule.mem_sup_right (cls_mono w)
      | succ k h =>
        obtain ⟨U, u, V, v, e⟩ := Submodule.mem_sup.1 h
        refine Submodule.mem_sup.2 ⟨_, add_mem (cls_mono (step_gains (d := d) (k := 0) (by omega) (by omega) _ _ u))
          (cls_mono (avg_smooths (d := d) φ v)), _, cls_mono (s ι d o _ _ v), funext fun i => ?_⟩
        simp only [List.replicate_succ, smooth_cons, ← e, Pi.add_apply, map_add, LinearMap.sub_apply]; abel
    obtain ⟨U, u, V, v, e⟩ := Submodule.mem_sup.1 (this (N + 2 * M * L.length))
    have v := cls_le (a' := M) (t' := M) v (by omega) (by omega)
    have r (k : ℕ) : familyHomotopy (.replicate k d) W ∈ cls (d + 1) 1 j := by
      induction k with
      | zero => exact zero_mem _
      | succ k h =>
        rw [List.replicate_succ, familyHomotopy_cons]
        exact add_mem h (cls_mono (K₁_gains (d := d) (by omega) j _ (sup_le (c := cls (d + 1) 1 j)
          (fun _ u => cls_le u (by omega) le_rfl) (fun _ u => cls_mono u) (this k))))
    rw [smooth_append, familyHomotopy_append, ← e, map_add, map_add]
    exact ⟨add_mem (h ι j U u).1 (Submodule.mem_sup_right (cls_mono (smooth_mem_cls_sub v L) (by push_cast; linarith))),
      add_mem (Submodule.mem_sup_left (cls_le (r _) (by omega) le_rfl))
        (add_mem (h ι j U u).2 (Submodule.mem_sup_right (cls_mono (homotopy_mem_cls_sub v L) (by push_cast; linarith))))⟩

end FormsAsCovers.Infinity.Tail
