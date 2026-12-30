import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.Average

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {ι : Type} [Small ι] {a k l : ℤ} {A B A' B' Z : ι → FormOperator n} {x : Point n}

structure Close (a k : ℤ) (A B : ι → FormOperator n) : Prop where
  right : B ∈ gains a 1 k
  diff : A - B ∈ gains a 1 (k + 3)

namespace Close

lemma refl (b : B ∈ gains a 1 k) : Close a k B B := ⟨b, by simp⟩
lemma left (c : Close a k A B) : A ∈ gains a 1 k := by simpa using add_mem (gains_mono c.diff) c.right
lemma symm (c : Close a k A B) : Close a k B A := ⟨c.left, by simpa using neg_mem c.diff⟩
lemma trans (c : Close a k A B) (d : Close a k B Z) : Close a k A Z := ⟨d.right, by simpa using add_mem c.diff d.diff⟩
lemma cast (c : Close a k A B) (p : A' = A) (q : B' = B) (h : l = k := by omega) : Close a l A' B' := by rwa [p, q, h]

lemma add (c : Close a k A B) (d : Close a k A' B') : Close a k (A + A') (B + B') :=
  ⟨add_mem c.right d.right, by rw [add_sub_add_comm]; exact add_mem c.diff d.diff⟩

lemma sub (c : Close a k A B) (d : Close a k A' B') : Close a k (A - A') (B - B') :=
  ⟨sub_mem c.right d.right, by rw [sub_sub_sub_comm]; exact sub_mem c.diff d.diff⟩

lemma mul (c : Close a k A B) (d : Close a l A' B') : Close a (k + l) (A * A') (B * B') :=
  ⟨gains_mul c.right d.right, by
    rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by noncomm_ring]
    exact add_mem (gains_mono (gains_mul c.diff d.left)) (gains_mono (gains_mul c.right d.diff))⟩

lemma sum {κ} [Fintype κ] {A B : κ → ι → FormOperator n} (c : ∀ j, Close a k (A j) (B j)) : Close a k (∑ j, A j) (∑ j, B j) :=
  ⟨sum_mem fun j _ => (c j).right, by rw [← sum_sub_distrib]; exact sum_mem fun j _ => (c j).diff⟩

end Close

structure Central (a k : ℤ) (Z : ι → FormOperator n) : Prop where
  mem : Z ∈ gains a 1 k
  basic {l : ℤ} {B : ι → FormOperator n} : Basic a l B → B * Z - Z * B ∈ gains a 1 (k + l + 3)

lemma Central.comm (c : Central a k Z) (b : IsNat a l B) : Close a (k + l) (B * Z) (Z * B) := by
  induction b with
  | basic b => exact ⟨gains_mul c.mem (Gen.basic b).gains, c.basic b⟩
  | zero => simpa using Close.refl (zero_mem _)
  | add _ _ p q => exact (p.add q).cast (add_mul ..) (mul_add ..)
  | mul u v e p q =>
    exact (((Close.refl u.gains).mul q).cast (mul_assoc ..) (mul_assoc ..)).trans ((p.mul (.refl v.gains)).cast rfl (mul_assoc ..).symm)

lemma Central.mul (c : Central a k Z) (d : Central a l A) : Central a (k + l) (Z * A) :=
  ⟨gains_mul c.mem d.mem, fun b => Close.diff <| (((c.comm (.basic b)).mul (.refl d.mem)).cast (mul_assoc ..).symm (mul_assoc ..).symm).trans
    (((Close.refl c.mem).mul (d.comm (.basic b))).cast rfl (mul_assoc ..))⟩

lemma Close.central (p : Close a k A Z) (c : Central a k Z) : Central a k A :=
  ⟨p.left, fun b => have r := Close.refl (Gen.basic b).gains
    (((r.mul p).cast rfl rfl).trans ((c.comm (.basic b)).trans (p.symm.mul r))).diff⟩

lemma rough_sym {h : ι → Coef n} (s : IsTranslationIndependentSymbol fun i => h i) (e ξ) :
    (fun i => wd e (naturalVectorField (lam i) ξ)) * (fun i => mul (h i)) - (fun i => mul (h i)) * (fun i => wd e (naturalVectorField (lam i) ξ)) ∈ gains a 1 0 := by
  convert (Gen.basic (a := a) (t := 1) (.sym (fun i => (h i).der e (naturalVectorField (lam i) ξ)) ((s.der e (0, ξ, 0)).congr fun z m => by
    simp [der_plain s.smooth m, Coef.der_apply, field]))).gains with i
  simp [wd_mul]

lemma central_sym {h : ι → Coef n} (s : IsTranslationIndependentSymbol fun i => h i) (o : 3 ≤ a) : Central a 0 fun i => mul (h i) := by
  refine ⟨(Gen.basic (.sym h s)).gains, ?_⟩
  rintro l B (⟨c, -⟩ | ⟨o, e, c⟩ | ⟨e, ξ⟩)
  · convert (gains a 1 _).zero_mem; exact funext fun i => by simp [← map_mul, mul_comm]
  · convert (gains a 1 _).zero_mem
    exact funext fun i => sub_eq_zero.2 (by cases o; exacts [(mul_contractOp ..).symm.eq, (mul_wedgeOp ..).symm.eq])
  · exact gains_mono (rough_sym s e ξ)

lemma der_per (o e : Bool) (c : Flat n) (ξ : Point n) : ∃ c', ∀ r, ∀ x ∈ dom n, ∀ b, wirtingerDeriv e (periodCoef o r c b) x (natAt r x ξ) = per o r x c' b := by
  let Q := if o then -(gm ξ)ᵀ else gm ξ
  refine ⟨if e then 0 else Sum.elim (Q *ᵥ (c ∘ .inl)) 0, fun r x h b => ?_⟩
  have m (i k : Fin n) : HasDerivAt (fun t : ℂ => mat o (x + t • natAt r x ξ) i k) ((of (mat o x) * Q) i k) 0 := by
    cases o
    · exact (hasDerivAt_mul_const _).const_add _
    refine (line_inv h _ k i).congr_deriv ?_
    simp only [gm_natAt, ← Matrix.mul_assoc, inv_gm h, Matrix.one_mul]
    simp [Q, Matrix.mul_apply, mat, gm, mul_comm]
  refine (wirtinger_of_hasDerivAt_line (c := per o r x (Sum.elim (Q *ᵥ (c ∘ .inl)) 0) b) ((periodCoef o r c b).smooth.diff h) ?_ e).trans (by cases e <;> simp)
  rcases b with i | i
  · simp only [periodCoef_apply, per, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_comp_inl, mulVec_mulVec]
    exact (HasDerivAt.fun_sum (u := univ) fun k _ => (m i k).mul_const (c (.inl k))).const_mul _
  · exact (hasDerivAt_const _ (per o r x c (.inr i))).congr_deriv (mul_zero _).symm

lemma central_rough (e ξ) (o : 3 ≤ a) : Central a (-a) fun i : ι => wd e (naturalVectorField (n := n) (lam i) ξ) := by
  refine ⟨(Gen.basic (.rough e ξ)).gains, ?_⟩
  rintro l B (⟨c, s⟩ | ⟨b, e', c⟩ | ⟨e', η⟩)
  · rw [← neg_sub]; exact neg_mem (gains_mono (rough_sym s e ξ))
  · obtain ⟨c', k⟩ := der_per b (e != e') c ξ
    rw [← neg_sub]; refine neg_mem (gains_mono (k := 0) ?_)
    convert (Gen.basic (ι := ι) (a := a) (t := 1) (.cliff b e' c')).gains with i
    simp only [Pi.sub_apply, Pi.mul_apply, clOp, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, wd_mul, add_mul, mul_assoc, wd_cliff, ← mul_assoc, add_sub_cancel_left]
    exact congrArg (· * _) (mul_congr fun x h => (wirtinger_tw _ _ _ _).trans (congrArg _ (k _ x h j)))
  · have d (r : ℝ) (ξ η : Point n) (e e' : Bool) : wd e' ((naturalVectorField r ξ).der e (naturalVectorField r η)) =
        wd e' (naturalVectorField r (if e then 0 else mk (gm η * gm ξ) (gm η *ᵥ ξ.2.1) 0)) := wd_congr _ fun x h => by
      refine (wirtinger_of_affine_on_line (u := linOf r 0 ξ (natAt r x η)) ((smooth_natAt r ξ).diff h)
        (fun t => by simpa using field_add r 0 ξ (t • natAt r x η)) e).trans ?_
      cases e <;> apply point_ext₂ <;> simp [linOf, Matrix.mul_assoc]
    simp only [Pi.mul_def, Pi.sub_def, wd_wd, d]
    exact gains_mono (sub_mem (Gen.basic (.rough _ _)).gains (Gen.basic (.rough _ _)).gains)

lemma Span.central {X : ι → SmoothVectorField n} (f : Span (naturalFields ι n) fun z => X z.1 z.2.1) (e) (o : 3 ≤ a) : Central a (-a) fun i => wd e (X i) :=
  Linear.field (P := Central a (-a)) ⟨⟨zero_mem _, by simp⟩, fun c d => ⟨add_mem c.mem d.mem, fun b => by
    rw [mul_add, add_mul, add_sub_add_comm]; exact add_mem (c.basic b) (d.basic b)⟩,
    fun _ s c => by simpa using (central_sym s o).mul c⟩ f e fun _ ⟨ξ, k⟩ => ⟨_, central_rough e ξ o, fun _ => k ▸ rfl⟩

def comb (X : Period n → SmoothVectorField n) (h : Period n → Coef n) : SmoothVectorField n :=
  ⟨fun x => ∑ b, h b x • X b x, fun x m => .sum fun b _ => ((h b).smooth x m).smul ((X b).smooth x m)⟩

lemma resolve (i : ι) (m : x ∈ dom n) (h : Flat n) (X : Period n → Point n) (e) (W : Forms n) : wirtingerDeriv e W x (∑ b, h b • X b) =
    ∑ c, tw e (per true (lam i) x (Pi.single c 1) ⬝ᵥ h) • wirtingerDeriv e W x (∑ b, per false (lam i) x (Pi.single c 1) b • X b) := by
  have : ∑ c, (per true (lam i) x (Pi.single c 1) ⬝ᵥ h) • per false (lam i) x (Pi.single c 1) = h := by
    have (c : Flat n) : per true (lam i) x c ⬝ᵥ h = c ⬝ᵥ Sum.elim ((lam i : ℂ) • (gm x)⁻¹ *ᵥ (h ∘ .inl)) ((lam i : ℂ)⁻¹ • h ∘ .inr) := by
      rw [← Sum.elim_comp_inl_inr c, ← Sum.elim_comp_inl_inr h]
      simp only [per_true, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]
    simp only [this, single_one_dotProduct, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    simp [per_false, mulVec_smul, gm_inv m]
  simp only [← wirtinger_smul_right, ← wirtinger_sum_right]; congr 1
  conv_lhs => rw [← this]
  simp only [Finset.sum_apply, sum_smul, smul_sum, Pi.smul_apply, smul_assoc]; exact sum_comm

lemma anticommutator_contractOp_close (e) {X : Period n → SmoothVectorField n} (s : ∀ c, Span (naturalFields ι n) fun z => ∑ b, per false (lam z.1) z.2.1 c b • X b z.2.1) :
    (IsNat a (-a) fun _ : ι => dd e X) ∧ (3 ≤ a → ∀ e' h, IsNaturalVectorOrDifferential ι false h →
      Close a (-a) (fun _ : ι => ac (dd e X) (contractOp e' h)) fun _ => if e' = e then wd e (comb X h) else 0) := by
  let w (c : Period n) (i : ι) := wedgeOp e (periodCoef true (lam i) (Pi.single c 1))
  let Y (c : Period n) (i : ι) := comb X (periodCoef false (lam i) (Pi.single c 1))
  have nw (c : Period n) : IsNat a 0 (w c) := .basic (.cliff true e _)
  have eq (i : ι) : dd e X = ∑ c, w c i * wd e (Y c i) := FormOperator.ext fun W x m => by
    simp only [differential_apply₂ _ _ _ m, LinearMap.sum_apply, Forms.sum_apply, Module.End.mul_apply, w, wedgeOp_apply, wd_apply m]
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    have := resolve i m (Pi.single b 1) (X · x) e W
    rw [Fintype.sum_single_smul, one_smul] at this
    simp only [this, map_sum, map_smul, dotProduct_single_one]; rfl
  refine ⟨?_, fun o e' h nh => ?_⟩
  · convert linear_nat.sum fun c => (nw c).mul (Span.isNat (X := Y c) (s _) e) (zero_add _).symm with i
    simp only [Finset.sum_apply, eq i]; rfl
  have r := Close.refl (nh.isNat (a := a) e').gains
  have z (c : Period n) := Span.central (X := Y c) (s _) e o
  refine (Close.sum (k := -a) fun c => (((Close.refl (nw c).gains).mul ((z c).comm (nh.isNat e')).symm).cast rfl rfl).add
    ((r.mul (.refl (gains_mul (nw c).gains (z c).mem))).cast rfl rfl)).cast (funext fun i => ?_) (funext fun i => ?_)
  · simp only [Finset.sum_apply, eq i, ac, sum_mul, mul_sum, ← sum_add_distrib]; rfl
  refine Eq.trans (b := ∑ c, ac (w c i) (contractOp e' h) * wd e (Y c i)) ?_ (by simp only [Finset.sum_apply]; rfl)
  simp only [w, ac_wedgeOp_contractOp]; split_ifs; swap
  · simp
  refine FormOperator.ext fun W x m => ?_
  simp only [LinearMap.sum_apply, Forms.sum_apply, Module.End.mul_apply, Newton.mul_apply, wd_apply m, Coef.bar_apply, Coef.sum_apply]
  exact resolve i m (h · x) (X · x) e W

lemma sum_dir (h : Flat n) : ∑ b, h b • constV (dir b) x = mk 0 (h ∘ .inl) (h ∘ .inr) := by
  ext <;> simp [dir, mk, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

lemma sum_slide (h : Flat n) : ∑ b, h b • slideVectorField b x = mk (vecMulVec (h ∘ .inl) x.2.2 + vecMulVec x.2.1 (h ∘ .inr)) 0 0 := by
  ext <;> simp [slide, mk, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, vecMulVec_apply, mul_comm]

lemma rough_dir (c : Flat n) : Span (naturalFields ι n) fun z => ∑ b, per false (lam z.1) z.2.1 c b • constV (dir b) z.2.1 :=
  (Span.mem (S := naturalFields ι n) ⟨mk 0 (c ∘ .inl) (c ∘ .inr), rfl⟩).congr fun _ _ => by rw [sum_dir]; apply point_ext₂ <;> simp [per_false]

lemma rough_slide (c : Flat n) : Span (naturalFields ι n) fun z => ∑ b, per false (lam z.1) z.2.1 c b • slideVectorField b z.2.1 :=
  (IsPointSymbol.mk (((IsVectorSymbol.const (c ∘ .inl)).outer sym_a).add (IsVectorSymbol.outer nat_p (.const (c ∘ .inr)))) (.const 0) (.const 0)).rough.congr
    fun z h => by rw [sum_slide]; apply point_ext₂ <;> simp [per_false, Matrix.mul_add, mul_vecMulVec, gm_nat h, aS, pS]

lemma nat_d₁ : IsNat a (-a) fun _ : ι => (d₁ : FormOperator n) := (anticommutator_contractOp_close false rough_dir).1.add (anticommutator_contractOp_close true rough_slide).1
lemma nat_d₂ : IsNat a (-a) fun _ : ι => (d₂ : FormOperator n) := linear_nat.sub (anticommutator_contractOp_close true rough_dir).1 (anticommutator_contractOp_close false rough_slide).1

def frameC (j i : Fin n) : Coef n :=
  .of (fun x => (frame x *ᵥ Pi.single j 1) i) (((nat_frame (.const (Pi.single j 1))).sym i).sm.plain ())

def zeta (j : Fin n) : Period n → Coef n := Sum.elim (frameC j) fun k => -(∑ i, βC i * frameC j i) * timesG dualP k

lemma timesG_dual (k) : timesG dualP k x = (tau x ᵥ* gm x) k := by simp [timesG, vecMul, dotProduct, tau, gm]

lemma zeta_eq (j : Fin n) : (zeta j · x) = Sum.elim (frame x *ᵥ Pi.single j 1) (-(beta x ⬝ᵥ frame x *ᵥ Pi.single j 1) • tau x ᵥ* gm x) := by
  ext (_ | _); rfl
  simp only [zeta, Sum.elim_inr, Coef.mul_apply, Coef.neg_apply, Coef.sum_apply, timesG_dual, ← beta_apply]; rfl

lemma nat_zeta (j : Fin n) : IsNaturalVectorOrDifferential ι false (zeta j) :=
  have s := nat_frame (ι := ι) (.const (Pi.single j 1))
  ⟨_, _, s, (sym_t.vecMul sym_g).smul s.onB.neg, fun z h => by
    rw [zeta_eq, per_false]; congr 1 <;> simp [gm_nat h, onB, tS, gS, vecMul_smul, smul_comm (lam z.1 : ℂ) (_ ⬝ᵥ _)]⟩

def lefschetzContraction : FormOperator n := ∑ j, contractOp false (zeta j) * contractOp true (zeta j)

def mirrorLap : FormOperator n := ∑ b, wd false (mirrorV (Pi.single b 1)) * wd true (mirrorV (Pi.single b 1))

lemma isNat_lefschetz : IsNat a 0 fun _ : ι => (lefschetzContraction : FormOperator n) := by
  convert linear_nat.sum fun j : Fin n => ((nat_zeta (ι := ι) j).isNat (a := a) false).mul ((nat_zeta j).isNat true) (zero_add _).symm
  simp only [Finset.sum_apply]; rfl

theorem kahler (o : 4 ≤ a) : Close a (-a + -a) (fun _ : ι => hat (lefschetzContraction : FormOperator n)) fun _ => -mirrorLap := by
  have o' : 3 ≤ a := by omega
  let M (e : Bool) (b : Period n) (_ : ι) := wd e (mirrorV (Pi.single b 1))
  have cm (e b) : Central a (-a) (M e b) := Span.central (X := fun _ => mirrorV _) (mirror_rough _) e o'
  have key {X : Period n → SmoothVectorField n} (s : ∀ c, Span (naturalFields ι n) fun z => ∑ b, per false (lam z.1) z.2.1 c b • X b z.2.1) (j : Fin n) (b : Period n)
      (t : Span (flats ι n) fun z => ∑ c, zeta j c z.2.1 • X c z.2.1 - mirror z.2.1 (Pi.single b 1)) (e e' : Bool) :
      Close a (-a) (fun _ : ι => ac (dd e X) (contractOp e' (zeta j))) (if e' = e then M e b else 0) ∧
        Central a (-a) fun _ : ι => ac (dd e X) (contractOp e' (zeta j)) := by
    refine (and_iff_left_of_imp fun c => c.central ?_).2 (((anticommutator_contractOp_close e s).2 o' e' _ (nat_zeta j)).trans ?_) <;> split_ifs
    · refine ⟨(cm ..).mem, gains_mono (k := -1) ?_⟩
      convert Span.gains (a := a) (t := 1) (X := fun _ : ι => ⟨fun x => comb X (zeta j) x - mirrorV (Pi.single b 1) x,
        fun x h => ((comb X _).smooth x h).sub ((mirrorV _).smooth x h)⟩) t e
      exact FormOperator.ext fun W x h => by simp [M, wd_apply h, wirtinger_sub_right]
    · exact .refl (zero_mem _)
    · exact cm ..
    · exact ⟨zero_mem _, by simp⟩
  have sg (j : Fin n) : (Pi.single (.inl j) 1 : Flat n) = Sum.elim (Pi.single j 1) 0 ∧
      (Pi.single (.inr j) 1 : Flat n) = Sum.elim (0 : Fin n → ℂ) (Pi.single j 1) := by
    constructor <;> ext (_ | _) <;> simp [Pi.single_apply]
  have θ (j : Fin n) := (sym_t.vecMul sym_g).smul (nat_frame (ι := ι) (.const (Pi.single j 1))).onB.neg
  have p (j : Fin n) := key rough_dir j (.inr j) ((span_flats (.const 0) (θ j)).congr fun z _ => by
    rw [sum_dir, zeta_eq, (sg j).2, mirror_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
    apply point_ext₂ <;> simp [onB, tS, gS, vecMul_smul, smul_comm (lam z.1 : ℂ) (_ ⬝ᵥ _)])
  have q (j : Fin n) := key rough_slide j (.inl j) ((span_flats (θ j) (.const 0)).congr fun z _ => by
    rw [sum_slide, zeta_eq, (sg j).1, mirror_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
    apply point_ext₂ <;> simp [onB, tS, gS, vecMul_smul, smul_comm (lam z.1 : ℂ) (_ ⬝ᵥ _)])
  have one (j : Fin n) : Close a (-a + -a) (fun _ : ι => hat (contractOp false (zeta j) * contractOp true (zeta j)))
      (-(M false (.inl j) * M true (.inl j) + M false (.inr j) * M true (.inr j))) := by
    have r (e : Bool) := Close.refl ((nat_zeta (ι := ι) j).isNat (a := a) e).gains
    have u (e : Bool) := (p j false e).1.add (q j true e).1
    have v (e : Bool) := (p j true e).1.sub (q j false e).1
    have z {Z : ι → FormOperator n} (c : Central a (-a) Z) := (c.comm nat_d₁).sub (.refl (c.comm nat_d₁).right)
    have w (e : Bool) := (z (p j true e).2).sub (z (q j false e).2)
    refine (((((v false).mul (u true)).sub ((u false).mul (v true))).add (((w false).mul (r true)).cast rfl rfl)).add
      (((r false).mul (w true)).cast rfl rfl)).cast (funext fun i => ?_) (by simp; abel)
    have cl (e h) : clOp (n := n) false e h = contractOp e h := rfl
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, ← ac_add_left, ← ac_sub_left, sub_sub_sub_comm (d₁ * _), ← mul_sub, ← sub_mul,
      ← del_eq, ← theta_eq, cl]
    unfold hat ac d₁ d₂; noncomm_ring
  refine (Close.sum one).cast (funext fun i => ?_) (funext fun i => ?_)
  · simp only [Finset.sum_apply, lefschetzContraction, hat, mul_sum, sum_mul, sum_add_distrib, sum_sub_distrib]
  · simp only [sum_neg_distrib, Pi.neg_apply, Finset.sum_apply, mirrorLap, Fintype.sum_sum_type, ← sum_add_distrib]; rfl

end FormsAsCovers.Infinity.Tail
