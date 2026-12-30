import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.InvariantDifferentials

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset
open scoped ContDiff

variable {n : ℕ}

attribute [-simp] Fintype.sum_sum_type

structure IsMono (d : ℕ) (q : Flat n → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ q
  smul : ∀ (R : ℝ) v, q (R • v) = (R : ℂ) ^ d * q v

lemma isMono_one : IsMono 0 fun _ : Flat n => 1 := ⟨contDiff_const, by simp⟩

def monos (n : ℕ) : Submonoid (Flat n → FormOperator n) where
  carrier := {T | ∃ d q, IsMono d q ∧ ∃ B ∈ ops n, T = fun v => q v • B}
  one_mem' := ⟨0, _, isMono_one, 1, one_mem _, by ext1; simp⟩
  mul_mem' := by
    rintro _ _ ⟨d, q, m, B, b, rfl⟩ ⟨d', q', m', B', b', rfl⟩
    exact ⟨d + d', fun v => q v * q' v, ⟨m.smooth.mul m'.smooth, fun R v => by rw [m.smul, m'.smul]; ring⟩,
      B * B', mul_mem b b', by ext1; simp only [Pi.mul_apply, smul_mul_smul_comm]⟩

def polyOps (n : ℕ) : Subsemiring (Flat n → FormOperator n) := (monos n).subsemiringClosure

lemma mono_mem {d q} (m : IsMono d q) {B} (b : B ∈ ops n) : (fun v => q v • B) ∈ polyOps n :=
  AddSubmonoid.subset_closure ⟨d, q, m, B, b, rfl⟩

lemma const_mem {B} (b : B ∈ ops n) : (fun _ => B) ∈ polyOps n := by simpa using mono_mem isMono_one b

def IsPoly (F : Flat n → Point n → ℂ) : Prop :=
  ∀ e, ∃ T ∈ polyOps n, ∀ v W, ∀ x ∈ dom n, T v W x = tw e (F v x) • W x

namespace IsPoly

variable {F G : Flat n → Point n → ℂ}

lemma coef {h : Coef n} (i : h ∈ invs n) : IsPoly fun _ x => h x := fun e =>
  ⟨_, const_mem (i e), fun _ _ _ _ => rfl⟩

lemma const (c : ℂ) : IsPoly fun _ (_ : Point n) => c := coef (algebraMap_mem (invs n) c)

lemma var (a : Period n) : IsPoly fun v _ => v a := fun e =>
  ⟨_, mono_mem (d := 1) (q := fun v => tw e (v a)) ⟨by fun_prop, by simp⟩ (one_mem _), fun _ _ _ _ => rfl⟩

lemma add (f : IsPoly F) (g : IsPoly G) : IsPoly fun v x => F v x + G v x := fun e => by
  obtain ⟨T, t, a⟩ := f e; obtain ⟨S, s, b⟩ := g e
  exact ⟨T + S, add_mem t s, fun v W x hx => by simp [a v _ x hx, b v _ x hx, add_smul]⟩

lemma mul (f : IsPoly F) (g : IsPoly G) : IsPoly fun v x => F v x * G v x := fun e => by
  obtain ⟨T, t, a⟩ := f e; obtain ⟨S, s, b⟩ := g e
  exact ⟨T * S, mul_mem t s, fun v W x hx => by simp [a v _ x hx, b v _ x hx, mul_smul]⟩

lemma congr (f : IsPoly F) (c : ∀ v, ∀ x ∈ dom n, G v x = F v x) : IsPoly G := fun e => by
  obtain ⟨T, t, a⟩ := f e; exact ⟨T, t, fun v W x hx => by rw [a v W x hx, c v x hx]⟩

lemma sub (f : IsPoly F) (g : IsPoly G) : IsPoly fun v x => F v x - G v x :=
  (f.add ((const (-1)).mul g)).congr fun _ _ _ => by ring

lemma sum {ι} (s : Finset ι) {F : ι → Flat n → Point n → ℂ} (f : ∀ i, IsPoly (F i)) :
    IsPoly fun v x => ∑ i ∈ s, F i v x := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons a s h i => simpa only [sum_cons] using (f a).add i

lemma ofP {H : (Fin n → ℂ) → ℂ} (s : ∀ p, p ≠ 0 → ContDiffAt ℝ ∞ H p) : IsPoly fun _ x => H x.2.1 :=
  coef (h := .of (fun x => H x.2.1) fun x hx => (s _ hx.1).comp x contDiffAt_snd.fst)
    (IsBase.mem ⟨fun z => H z.1, fun z p _ => (s _ p).comp z contDiffAt_fst, fun _ _ => rfl⟩)

lemma proj (f : Fin n → Period n) (j : Fin n) : IsPoly fun v x => proj x.2.1 (fun a => v (f a)) j :=
  sum _ fun a => (var (f a)).mul (coef (isBase_ellCoef a j).mem)

lemma nil (i j : Fin n) : IsPoly fun v x => nil v x.2.1 i j := (coef (isBase_pCoord i).mem).mul (proj .inl j)

end IsPoly

lemma polyOps_of_sum {ι} [Fintype ι] (e : Bool) {T : Flat n → FormOperator n} {F : ι → Flat n → Point n → ℂ}
    {B : ι → FormOperator n} (f : ∀ i, IsPoly (F i)) (b : ∀ i, B i ∈ ops n)
    (k : ∀ v W, ∀ x ∈ dom n, T v W x = ∑ i, tw e (F i v x) • B i W x) : T ∈ polyOps n := by
  choose S s c using fun i => f i e
  convert sum_mem (t := univ) fun i _ => mul_mem (s i) (const_mem (b i))
  exact funext fun v => FormOperator.ext fun W x hx => by simp [k v W x hx, c _ v _ x hx]

def act (y ξ : Point n) : Point n := (fun i k => ∑ j, ξ.1 i j * y.1 j k, 0, fun k => ∑ j, ξ.2.2 j * y.1 j k)

lemma act_frameAt (x η ξ : Point n) : act (frameAt x η) ξ = frameAt x (act η ξ) := by
  ext <;> simp only [act, frameAt, mul_sum, sum_mul, mul_assoc] <;> exact sum_comm

lemma frameAt_add_left (x y ξ : Point n) : frameAt (x + y) ξ = frameAt x ξ + act y ξ := by
  ext <;> simp [act, frameAt, mul_add, sum_add_distrib]

lemma contDiffAt_gen' (v : Flat n) {p : Fin n → ℂ} (h : p ≠ 0) : ContDiffAt ℝ ∞ (gen v) p :=
  ContDiffAt.comp (g := fun z : Flat n × (Fin n → ℂ) => gen z.1 z.2) (f := fun p => (v, p)) p
    (contDiffAt_gen h) (by fun_prop)

lemma fderiv_shift (v : Flat n) {x : Point n} (hx : x ∈ dom n) (u : Point n) :
    fderiv ℝ (shift v) x u = u + act u (gen v x.2.1) + act x (fderiv ℝ (gen v) x.2.1 u.2.1) := by
  let L : Point n →ₗ[ℝ] Point n →ₗ[ℝ] Point n := .mk₂ ℝ act
    (fun _ _ _ => by ext <;> simp [act, mul_add, sum_add_distrib])
    (fun _ _ _ => by ext <;> simp [act, mul_sum, mul_left_comm])
    (fun _ _ _ => by ext <;> simp [act, add_mul, sum_add_distrib])
    fun _ _ _ => by ext <;> simp [act, mul_sum, mul_assoc]
  let B : Point n →L[ℝ] Point n →L[ℝ] Point n := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ L).toContinuousLinearMap
  have g := ((contDiffAt_gen' v hx.1).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst
  have k : fderiv ℝ (shift v) x = _ := ((hasFDerivAt_id x).add (B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) g)).fderiv
  rw [k, add_right_comm, add_assoc]; rfl

def IsPolyP (ξ : Flat n → Point n → Point n) : Prop := ∀ a, IsPoly fun v x => coord (ξ v x) a

namespace IsPolyP

variable {ξ η : Flat n → Point n → Point n}

lemma const (ξ : Point n) : IsPolyP fun _ _ => ξ := fun _ => .const _

lemma add (f : IsPolyP ξ) (g : IsPolyP η) : IsPolyP fun v x => ξ v x + η v x := fun a =>
  ((f a).add (g a)).congr fun _ _ _ => by rcases a with a | a | a <;> rfl

lemma act (f : IsPolyP ξ) (g : IsPolyP η) : IsPolyP fun v x => act (ξ v x) (η v x) := by
  rintro (a | a | a)
  · exact IsPoly.sum univ fun j => (g (.inl (a.1, j))).mul (f (.inl (j, a.2)))
  · exact .const 0
  · exact IsPoly.sum univ fun j => (g (.inr (.inr j))).mul (f (.inl (j, a)))

lemma linear (G : Period n → (Fin n → ℂ) → Point n) (s : ∀ a p, p ≠ 0 → ContDiffAt ℝ ∞ (G a) p)
    (k : ∀ v, ∀ x ∈ dom n, ξ v x = ∑ a, (-v) a • G a x.2.1) : IsPolyP ξ := fun b => by
  have c : ContDiff ℝ ∞ fun ξ : Point n => coord ξ b := by
    rcases b with a | a | a <;> simp only [coord, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine (IsPoly.sum univ fun a => ((IsPoly.const 0).sub (.var a)).mul
    (.ofP fun p h => c.contDiffAt.comp p (s a p h))).congr fun v x hx => ?_
  rcases b with a | a | a <;> simp [k v x hx, coord, Prod.fst_sum, Prod.snd_sum]

end IsPolyP

lemma polyOps_wd (e : Bool) (ξ : Point n) : (fun v => move v * wd e (frameV ξ) * move (-v)) ∈ polyOps n := by
  have real (ξ : Point n) : ∃ T ∈ polyOps n, ∀ v W, ∀ x ∈ dom n,
      T v W x = fderiv ℝ (move (-v) W) (shift v x) (frameAt (shift v x) ξ) := by
    have a : IsPolyP fun v (x : Point n) => gen v x.2.1 := by
      rintro (a | a | a); exacts [.nil _ _, .const 0, .proj .inr a]
    have b : IsPolyP fun v (x : Point n) => gen (-v) x.2.1 :=
      .linear (fun a => gen (Pi.single a 1)) (fun _ _ => contDiffAt_gen' _) fun _ _ _ => gen_eq_sum _ _
    have c : IsPolyP fun v (x : Point n) => fderiv ℝ (gen (-v)) x.2.1 ξ.2.1 :=
      .linear (fun a p => fderiv ℝ (gen (Pi.single a 1)) p ξ.2.1)
        (fun _ _ h => ((contDiffAt_gen' _ h).fderiv_right (by simp)).clm_apply contDiffAt_const) fun v x hx => by
        have d (a : Period n) := (contDiffAt_gen' (Pi.single a 1) hx.1).differentiableAt (by simp)
        rw [show gen (-v) = _ from funext (gen_eq_sum (-v)), fderiv_fun_sum fun a _ => (d a).fun_const_smul _]
        simp only [_root_.sum_apply, fderiv_fun_const_smul (d _), smul_apply]
    let one : Point n := (fun i j => if i = j then 1 else 0, 0, 0)
    have o (x η : Point n) : act x η = frameAt x (act one η) := by ext <;> simp [act, frameAt, one]
    have f (v) (x η : Point n) : frameAt (shift v x) η = frameAt x (η + act (gen v x.2.1) η) := by
      rw [shift, frameAt_add_left, act_frameAt, frameAt_add]
    have p := (IsPolyP.const ξ).add (a.act (.const ξ))
    have q := (IsPolyP.const one).act c
    obtain ⟨η, r, k⟩ : ∃ η, IsPolyP η ∧ ∀ v, ∀ x ∈ dom n,
        fderiv ℝ (shift (-v)) (shift v x) (frameAt (shift v x) ξ) = frameAt x (η v x) := by
      refine ⟨_, (p.add (p.act b)).add (q.add (a.act q)), fun v x hx => ?_⟩
      rw [fderiv_shift _ ((shift_mem v x).2 hx), show (frameAt (shift v x) ξ).2.1 = ξ.2.1 from rfl, shift_p,
        o (shift v x), f, f, act_frameAt, ← frameAt_add, ← frameAt_add]
    choose S s t using r
    refine ⟨∑ e, ∑ a, S a e * fun _ => wd e (frameV (axis a)),
      sum_mem fun e _ => sum_mem fun a _ => mul_mem (s a e) (const_mem (IsGen.der e _).mem), fun v W x hx => ?_⟩
    have z : shift (-v) (shift v x) = x := by simp [shift_shift]
    rw [show ⇑(move (-v) W) = W ∘ shift (-v) from funext (move_apply _ W),
      fderiv_comp _ (by rw [z]; exact W.smooth.diff hx) ((smooth_shift _).diff ((shift_mem v x).2 hx)), z,
      ContinuousLinearMap.comp_apply, k v x hx, fderiv_eq_wirtinger_add, wirtinger_frameAt false, wirtinger_frameAt true]
    simp [t _ _ v _ x hx, wd_apply hx, add_comm]
  obtain ⟨T, t, a⟩ := real ξ; obtain ⟨S, s, b⟩ := real (Complex.I • ξ)
  convert mul_mem (const_mem (algebraMap_mem (ops n) (2⁻¹ : ℂ)))
    (add_mem t (mul_mem (const_mem (algebraMap_mem (ops n) (-tw e Complex.I))) s))
  refine FormOperator.ext fun W x hx => ?_
  simp [wd_apply ((shift_mem _ x).2 hx), wirtingerDeriv, a _ W x hx, b _ W x hx, frameAt_smul, sub_eq_add_neg]

theorem conj_mem {B : FormOperator n} (b : B ∈ ops n) : (fun v => move v * B * move (-v)) ∈ polyOps n := by
  have z (v) (x : Point n) : shift (-v) (shift v x) = x := by simp [shift_shift]
  induction b using Algebra.adjoin_induction with
  | algebraMap c => convert const_mem (algebraMap_mem (ops n) c); exact FormOperator.ext fun W x _ => by simp [z]
  | add A B _ _ a b => convert add_mem a b; simp [mul_add, add_mul]
  | mul A B _ _ a b => convert mul_mem a b using 2; simp [mul_assoc, ← mul_assoc (move _) (move _), move_move]
  | mem B b =>
    cases b with
    | base h => convert const_mem (IsGen.base h).mem; exact FormOperator.ext fun W x hx => by simp [z, h.shift _ hx]
    | der e ξ => exact polyOps_wd e ξ
    | beta e i =>
      exact polyOps_of_sum (ι := Unit) e (fun _ => ((IsPoly.coef (βC_mem i)).add (.proj .inr i)).sub
        ((IsPoly.coef isBase_yCoord.mem).mul (.proj .inl i))) (fun _ => one_mem _) fun v W x hx => by
          simp [z, βC_shift v hx]
    | wedge e a =>
      rcases a with i | i
      · convert const_mem (IsGen.wedge e (.inl i)).mem
        exact FormOperator.ext fun W x _ => by simp [z, wedgeOp_apply, coframe_inl]
      refine polyOps_of_sum e (fun j => (IsPoly.const ((1 : Matrix _ _ ℂ) j i)).sub (.nil j i))
        (fun j => (IsGen.wedge e (.inr j)).mem) fun v W x hx => ?_
      simp only [Module.End.mul_apply, move_apply, z, wedgeOp_apply, smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      cases a <;> simp [coframe, shift_inv, Matrix.mul_apply, sum_smul, mul_comm]
    | contract e a =>
      rcases a with i | i
      · convert const_mem (IsGen.contract e (.inl i)).mem
        exact FormOperator.ext fun W x _ => by simp [z, contractOp_apply, dualFrame_inl]
      refine polyOps_of_sum e (fun j => (IsPoly.const ((1 : Matrix _ _ ℂ) i j)).add (.nil i j))
        (fun j => (IsGen.contract e (.inr j)).mem) fun v W x hx => ?_
      simp only [Module.End.mul_apply, move_apply, z, contractOp_apply, smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      have g (k) : (shift v x).1 i k = _ := congr($(shift_g v x) i k)
      cases a <;> simp [dualFrame, g, Matrix.mul_apply, sum_smul]

theorem exists_expansion {B : FormOperator n} (b : B ∈ ops n) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (q : ι → Flat n → ℂ) (A : ι → FormOperator n),
      (∀ i, IsMono (d i) (q i)) ∧ (∀ i, A i ∈ ops n) ∧ ∀ v, move v * B * move (-v) = ∑ i, q i v • A i := by
  obtain ⟨l, m, s⟩ := AddSubmonoid.exists_list_of_mem_closure (conj_mem b)
  choose d q k A a c using fun i : Fin l.length => m l[i.1] (by simp)
  refine ⟨_, inferInstance, d, q, A, k, a, fun v => (congrFun s v).symm.trans ?_⟩
  rw [← Fin.sum_univ_getElem, Finset.sum_apply]; simp only [c]

end FormsAsCovers.Infinity.Newton
