import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.InvariantOperators
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Newton Topology
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ} {e : Bool}

structure Jet (e : Bool) (h : ℂ → ℂ) (u : ℂ) : Prop where
  one : h 1 = 1
  diff : DifferentiableAt ℝ h 1
  der : wirtingerDeriv e h 1 1 = u

lemma Jet.mul {h k u v} (a : Jet e h u) (b : Jet e k v) : Jet e (fun t => h t * k t) (u + v) :=
  ⟨by simp [a.one, b.one], a.diff.mul b.diff, by simp [wirtingerDeriv_mul a.diff b.diff, a.one, b.one, a.der, b.der, add_comm]⟩

lemma Jet.prod {ι} {h : ι → ℂ → ℂ} {u : ι → ℂ} (a : ∀ i, Jet e (h i) (u i)) (s : Finset ι) :
    Jet e (fun t => ∏ i ∈ s, h i t) (∑ i ∈ s, u i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | cons i s m ih => simpa only [prod_cons, sum_cons] using (a i).mul ih

lemma Jet.tw {h : ℂ → ℂ} {u} (d : HasDerivAt h u 1) (o : h 1 = 1) (e e') :
    Jet e (fun t => tw e' (h t)) (if e = e' then tw e' u else 0) := by
  have f := d.hasFDerivAt.restrictScalars ℝ
  refine ⟨by simp [o], ((contDiff_tw e' (k := 1)).differentiable one_ne_zero _).comp 1 f.differentiableAt, ?_⟩
  rw [wirtinger_tw, wirtingerDeriv, f.fderiv]
  cases e <;> cases e' <;> simp [← mul_assoc, map_ofNat] <;> ring

lemma Jet.wirtinger_add_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point n → E} {h u} (j : Jet e h u)
    {γ : ℂ → Point n} {x v} (d : HasDerivAt γ v 1) (o : γ 1 = x) (f : DifferentiableAt ℝ F x)
    (c : ∀ t ≠ 0, h t • F (γ t) = F x) : wirtingerDeriv e F x v + u • F x = 0 := by
  subst o
  have g := f.hasFDerivAt.comp 1 (d.hasFDerivAt.restrictScalars ℝ)
  have z := wirtingerDeriv_congr (F := fun t => h t • F (γ t)) (G := fun _ => F (γ 1))
    ((eventually_ne_nhds one_ne_zero).mono c) e 1
  rw [wirtingerDeriv_smul (F := fun t => F (γ t)) j.diff g.differentiableAt, j.one, j.der, one_smul, wirtingerDeriv_const] at z
  rw [← z]
  congr 1
  rw [Newton.wirtingerDeriv, Newton.wirtingerDeriv, show fderiv ℝ (fun t => F (γ t)) 1 = _ from g.fderiv]
  simp

lemma wedge_contract {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (w : ExteriorFockSpace ι) (s) :
    wedge a (contract a w) s = if a ∈ s then w s else 0 := by
  by_cases h : a ∈ s <;>
    simp [ExteriorFockSpace.wedge_apply, ExteriorFockSpace.contract_apply, h, ExteriorFockSpace.sortSign_erase, ← mul_assoc, ExteriorFockSpace.sortSign_sq]

theorem euler_eq_zero_of_isLeafForm {W : Forms n} (l : IsLeafForm W) (e) : (weyl e).eu W = 0 := by
  have q : (weyl (n := n) e).eu = ∑ i, ((weyl e).bos (.p i) (.p i) - (weyl e).bos (.α i) (.α i)) +
      ∑ i, ((weyl e).fer (.inl i) (.inl i) - (weyl e).fer (.inr i) (.inr i)) := by
    simp only [Weyl.eu, Weyl.trace_E, Weyl.L, Weyl.R, Weyl.T, sum_add_distrib, sum_sub_distrib]
    rw [sum_comm]
    abel
  refine Forms.ext fun x hx => funext fun s => ?_
  let σ : Period n → ℂ := Sum.elim 1 (-1)
  let u : Idx n → ℂ := Sum.elim (fun a => if e = false then σ a else 0) fun a => if e = true then σ a else 0
  have i := hasDerivAt_id (1 : ℂ)
  have v : HasDerivAt (fun t : ℂ => t⁻¹) (-1) 1 := by simpa using hasDerivAt_inv (one_ne_zero (α := ℂ))
  have j (a : Idx n) : Jet e (fun t => factorOf t t⁻¹ 1 a) (u a) := by
    obtain (a | a) | (a | a) := a
    · simpa [factorOf, u, σ] using Jet.tw i rfl e false
    · simpa [factorOf, u, σ] using Jet.tw v inv_one e false
    · simpa [factorOf, u, σ] using Jet.tw i rfl e true
    · simpa [factorOf, u, σ] using Jet.tw v inv_one e true
  have d := W.smooth.diff hx
  have z := (Jet.prod j s).wirtinger_add_smul_eq_zero (F := fun x => W x s) (γ := fun t => rescale t t⁻¹ x) (x := x)
    ((hasDerivAt_const _ _).prodMk ((i.smul_const _).prodMk (v.smul_const _))) (by simp [rescale])
    (differentiableAt_pi.1 d s) fun t ne => l.invariant t t⁻¹ 1 (by simp) (by simp [ne]) x s
  have c (v) : wirtingerDeriv e (fun x => W x s) x v = wirtingerDeriv e W x v s := wirtinger_clm_comp (.proj s) d e v
  refine Eq.trans ?_ z
  simp only [q, LinearMap.add_apply, Forms.add_apply, LinearMap.sum_apply, Forms.sum_apply, LinearMap.sub_apply,
    Forms.sub_apply, weyl_part_apply e _ _ W hx, clifford_part_apply, ← wirtinger_sub_right, ← wirtinger_sum_right, c, Pi.add_apply]
  congr 1
  · refine congrArg (wirtingerDeriv e W x · s) ?_
    ext <;> simp [unit, coord, Prod.fst_sum, Prod.snd_sum]
  · rw [← sum_ite_mem_eq s u, Finset.sum_smul]
    simp only [Fintype.sum_sum_type, ← sum_add_distrib, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    cases e <;> simp [wedge_contract, u, σ, idx] <;> split_ifs <;> simp

theorem Slides.isSource {T : Forms n} (s : Slides T) (e) : (weyl (n := n) e).IsSource T where
  eu := euler_eq_zero_of_isLeafForm s.leaf e
  ισ := Forms.ext fun x hx => by
    refine Eq.trans ?_ (s.contract x hx e)
    simp [Weyl.along, Weyl.ισ, weyl, coord, qRow, smul_sum, Finset.sum_smul, smul_smul]
    exact sum_comm
  dσ := Forms.ext fun x hx => by
    have z := wirtinger_of_affine_on_line (v := (0, 0, qRow x)) (u := 0) (T.smooth.diff hx) (fun t => by
      rw [smul_zero, add_zero, ← s.period x hx t]; congr 1; ext <;> simp) e
    rw [ite_self] at z
    refine Eq.trans ?_ z
    have : ((0, 0, qRow x) : Point n) = ∑ a, qC a x • frameAt x (unit (.α a)) := by
      ext <;> simp [unit, frameAt, qRow, Prod.fst_sum, Prod.snd_sum]
    simp only [Weyl.along, weyl_dσ, this, wirtinger_sum_right, wirtinger_smul_right]
    simp [weyl, wd_apply hx]
  dw := Forms.ext fun x hx => by
    let v : Point n := ∑ a, qC a x • ∑ i, x.2.1 i • frameAt x (unit (.g i a))
    have i := hasDerivAt_id (1 : ℂ)
    have j := Jet.prod (fun _ : ℕ => (Jet.tw i rfl e false).mul (Jet.tw i rfl e true)) (range (n - 1))
    have z := j.wirtinger_add_smul_eq_zero (F := T) (γ := fun t => x + (t - 1) • v) (x := x)
      (((i.sub_const 1).smul_const v).const_add x) (by simp) (T.smooth.diff hx) fun t ne => by
        rw [← s.lattice x hx t ne, prod_const, card_range]
        congr 2
        ext <;> simp [v, unit, frameAt, qRow, Prod.fst_sum, Prod.snd_sum, ite_and, mul_sum, mul_left_comm]
    have p : 1 ≤ n := (Function.ne_iff.1 hx.1).choose.pos
    have : ((weyl e).along (weyl e).dw) T x = Newton.wirtingerDeriv e T x v := by
      simp only [Weyl.along, Weyl.dw, weyl_T, v, wirtinger_sum_right, wirtinger_smul_right]
      simp [weyl, Weyl.p, coord, wd_apply hx, smul_sum]
    refine this.trans ?_
    rw [one_smul] at z
    rw [eq_neg_of_add_eq_zero_left z, ← neg_smul]
    cases e <;> simp [p]

variable {ι : Type*} {N : Submodule ℂ (ι → Forms n)}

lemma flatDeriv_smul_mem_higher {k W} (w : W ∈ higher N k) (e) (v : Flat n) : flatDeriv e v • W ∈ higher N (k + 1) :=
  Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem v ⟨W, w, rfl⟩)

lemma mul_keeps (s : ops n ≤ keeper (FormOperator n) N) {h : Coef n} (c : ∀ x y : Point n, x.2.1 = y.2.1 → h x = h y) (k) :
    mul h ∈ keeper (FormOperator n) (higher N k) := by
  induction k with
  | zero => exact s (IsGen.base (isBase_of_p c)).mem
  | succ k ih =>
    refine iSup₂_le (a := (higher N (k + 1)).comap (each ι (mul h))) fun e v => ?_
    rintro _ ⟨W, w, rfl⟩
    have z : Commute (flatDeriv e v) (mul h) := commutator_eq_zero_iff_commute.1 ((commutator_deriv_mul_of_affine e false (flatVectorField v) h 0 fun x _ t => by
      simpa using c _ _ (by simp [flatVectorField_apply, frameAt, gen])).trans (by simp))
    have := flatDeriv_smul_mem_higher (ih W w) e v
    rwa [← mul_smul, z.eq] at this

lemma evens_eq : ∀ y ∈ (weyl (n := n) e).evens, ∃ (v w : Flat n) (h k : Coef n),
    (∀ x y : Point n, x.2.1 = y.2.1 → h x = h y ∧ k x = k y) ∧ y = mul h * flatDeriv e v - mul k * flatDeriv e w := by
  let r : Coef n := reciprocalLengthCoef * ∑ i, (pC i).bar true * pC i
  have key (U : Fin n → FormOperator n) (v : Fin n → Flat n) (f : ∀ a W, ∀ x ∈ dom n,
      flatDeriv e (v a) W x = ∑ j, tw e (ell x.2.1 a j) • U j W x) (a b) :
      (weyl e).cross U a b = mul ((r * pC a).bar e) * flatDeriv e (v b) - mul ((r * pC b).bar e) * flatDeriv e (v a) := by
    refine FormOperator.ext fun W x hx => ?_
    have l : (len x.2.1 : ℂ) ≠ 0 := by simpa using (len_pos hx.1).ne'
    have c (j) : (r * pC a) x * ell x.2.1 b j - (r * pC b) x * ell x.2.1 a j =
        (if b = j then x.2.1 a else 0) - if a = j then x.2.1 b else 0 := by
      simp only [r, Coef.mul_apply, Coef.sum_apply, Coef.bar_apply, pCoord_apply, tw_true, ← len_sq, reciprocalLengthCoef_apply, ell]
      split_ifs <;> field_simp <;> ring
    conv_rhs => simp only [LinearMap.sub_apply, Module.End.mul_apply, Forms.sub_apply, Newton.mul_apply,
      f _ W x hx, Coef.bar_apply, smul_sum, smul_smul, ← sum_sub_distrib, ← sub_smul, ← map_mul (tw e),
      ← map_sub (tw e), c]
    simp [Weyl.cross, Weyl.p, weyl, coord, sub_smul, apply_ite (tw e)]
  rintro _ ⟨a, b, rfl | rfl⟩
  · refine ⟨_, _, _, _, fun x y h => by simp [r, h], key _ (fun a => Pi.single (.inl a) 1) (fun a W x hx => ?_) a b⟩
    have : flatVectorField (Pi.single (.inl a) 1) x = ∑ j, ell x.2.1 a j • ∑ i, x.2.1 i • frameAt x (unit (.g i j)) := by
      ext <;> simp [flatVectorField_apply, gen, proj, unit, frameAt, Prod.fst_sum, Prod.snd_sum, ite_and, Pi.single_apply,
        mul_assoc, mul_left_comm]
    simp only [flatDeriv, wd_apply hx, Weyl.dw, weyl_T, this, wirtinger_sum_right, wirtinger_smul_right]
    simp [weyl, Weyl.p, coord, wd_apply hx]
  · refine ⟨_, _, _, _, fun x y h => by simp [r, h], key _ (fun a => Pi.single (.inr a) 1) (fun a W x hx => ?_) a b⟩
    have : flatVectorField (Pi.single (.inr a) 1) x = ∑ j, ell x.2.1 a j • frameAt x (unit (.α j)) := by
      ext <;> simp [flatVectorField_apply, gen, proj, unit, frameAt, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    simp only [flatDeriv, wd_apply hx, weyl_dσ, this, wirtinger_sum_right, wirtinger_smul_right, frameV_apply]

lemma order_le_higher (s : ops n ≤ keeper (FormOperator n) N) (e k) : order (weyl (n := n) e).evens N k ≤ higher N k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, m, W, w, rfl⟩
    obtain ⟨u, v, h, h', c, rfl⟩ := evens_eq y m
    simp only [sub_smul, mul_smul]
    exact sub_mem (mul_keeps s (fun x y p => (c x y p).1) _ _ (flatDeriv_smul_mem_higher (ih w) e u))
      (mul_keeps s (fun x y p => (c x y p).2) _ _ (flatDeriv_smul_mem_higher (ih w) e v))

variable {μ : Bool → Fin n → ℂ}

lemma keeps_eigen (s : ops n ≤ keeper (FormOperator n) N) :
    ops n ≤ keeper (FormOperator n) (N ⊓ .pi Set.univ fun _ => eigen μ) := fun _ b W w =>
  ⟨s b W w.1, fun i m => eigen_special (ops_le_special b) (w.2 i m)⟩

theorem Q_order (s : ops n ≤ keeper (FormOperator n) N) {W : ι → Forms n}
    (w : W ∈ order (weyl (n := n) e).orderOneOperators (N ⊓ .pi Set.univ fun _ => eigen μ) 1)
    (z : (weyl (n := n) e).eu • W = 0) (k) : Q μ k • W ∈ higher N k := by
  have ne : (!e) ≠ e := by simp
  have m := ((within_ops e).mono (keeps_eigen (μ := μ) s)).projector (μ := μ e)
    (fun W w a b => funext fun i => mem_eigen.1 (w.2 i trivial) e a b) w z k
  have c : Q μ k = projector (leftFormDerivation !e) (μ !e) (k + 2 * n ^ 2) * projector (leftFormDerivation e) (μ e) (k + 2 * n ^ 2) := by
    cases e
    · exact commute_projector (fun a b => (commute_projector (fun c d => commute_traceless (fun c d =>
        (commute_traceless (central_L (by simp) c d).L a b).symm) c d) _ _).symm) _ _
    · rfl
  rw [c, mul_smul]
  exact order_le_higher s e k (keeps_of_signed (s (projector_mem _ (leftFormDerivation_mem_ops _) _)) (fun y h => .inl
    (commute_projector (commute_traceless fun a b => ((central_L ne a b).evens y h).symm) _ _).symm) k _
    (order_mono le_rfl inf_le_left k m))

theorem Q_source (s : ∀ B ∈ ops n, ∀ W ∈ N, each ι B W ∈ N) {T : ι → Forms n} (m : T ∈ N)
    (t : ∀ i, Slides (T i)) (c : ∀ i, T i ∈ eigen μ) (k : ℕ) :
    each ι (d₁ * Q μ k) T ∈ higher N k ∧ each ι (d₂ * Q μ k) T ∈ higher N k := by
  have s' : ops n ≤ keeper (FormOperator n) N := s
  have o (e) : (weyl (n := n) e).IsSource T := ⟨funext fun i => ((t i).isSource e).eu,
    funext fun i => ((t i).isSource e).dw, funext fun i => ((t i).isSource e).dσ,
    funext fun i => ((t i).isSource e).ισ⟩
  have w (e) := (within_ops e).mono (keeps_eigen (μ := μ) s')
  have m' : T ∈ N ⊓ .pi Set.univ fun _ => eigen μ := ⟨m, fun i _ => c i⟩
  have a (e) := Q_order s' ((o e).del_mem (w e) m') (by
    rw [← mul_smul, (Weyl.euler_commute _ (Weyl.L_del _) (Weyl.R_del _)).eq, mul_smul, (o e).eu, smul_zero]) k
  have b (e) := Q_order s' ((o e).theta_mem (w e) m') (by
    rw [← mul_smul, (Weyl.euler_commute _ (Weyl.L_theta _) (Weyl.R_theta _)).eq, mul_smul, (o e).eu, smul_zero]) k
  simp only [weyl_del, weyl_theta] at a b
  rw [(d₁_Q μ k).eq, (d₂_Q μ k).eq, d₁, d₂, mul_add, mul_sub]
  exact ⟨add_mem (a false) (b true), sub_mem (a true) (b false)⟩

end FormsAsCovers.Infinity.Capelli
