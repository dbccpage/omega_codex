import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.SourceDifferentials

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Newton
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ}

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

lemma mem_centralizer_singleton {x y : A} : y ∈ Subalgebra.centralizer ℂ {x} ↔ Commute x y :=
  ⟨fun h => h x rfl, fun h _ e => e ▸ h⟩

lemma commute_traceless {x : A} {L : Fin n → Fin n → A} (h : ∀ a b, Commute x (L a b)) (a b) :
    Commute x (traceless L a b) := mem_centralizer_singleton.1 (traceless_mem (fun a b => mem_centralizer_singleton.2 (h a b)) a b)

lemma commute_projector {x : A} {L : Matrix (Fin n) (Fin n) A} (h : ∀ a b, Commute x (L a b)) (μ k) :
    Commute x (projector L μ k) := mem_centralizer_singleton.1 (projector_mem _ (fun a b => mem_centralizer_singleton.2 (h a b)) k)

structure Weyl.Central (W : Weyl n A) (x : A) : Prop where
  z : ∀ a, br x (W.z a) = 0
  d : ∀ a, br x (W.d a) = 0
  ψ : ∀ a, br x (W.ψ a) = 0
  ι : ∀ a, br x (W.ι a) = 0

namespace Weyl.Central

variable {W : Weyl n A} {x : A} (h : W.Central x)
include h

omit [Algebra ℂ A] in
lemma L (a b) : Commute x (W.L a b) :=
  commutator_eq_zero_iff_commute.1 (by simp [Weyl.L, T, bos, fer, bracket_add₄, commutator_sum_right, bracket_mul₃, h.z, h.d, h.ψ, h.ι])
omit [Algebra ℂ A] in
lemma del : Commute x W.del := commutator_eq_zero_iff_commute.1 (by simp [Weyl.del, bracket_add₄, commutator_sum_right, bracket_mul₃, h.d, h.ψ])
omit [Algebra ℂ A] in
lemma theta : Commute x W.theta := commutator_eq_zero_iff_commute.1 (by simp [Weyl.theta, bracket_add₄, commutator_sum_right, bracket_mul₃, h.z, h.d, h.ψ])
omit [Algebra ℂ A] in
lemma evens : ∀ y ∈ W.evens, Commute x y := by
  rintro _ ⟨a, b, rfl | rfl⟩ <;>
    exact commutator_eq_zero_iff_commute.1 (by simp [cross, dw, dσ, T, bos, bracket_sub, commutator_sum_right, bracket_mul₃, h.z, h.d])

lemma within (q : ∀ a, br x (W.q a) = 0) : W.Within (.centralizer ℂ {x}) := by
  constructor <;> intros <;> refine mem_centralizer_singleton.2 (commutator_eq_zero_iff_commute.1 ?_) <;>
    simp [T, bos, β, e, dσ, ισ, commutator_gamma, commutator_sum_right, bracket_mul₃, h.z, h.d, h.ψ, h.ι, q]

end Weyl.Central

lemma Weyl.commute_right (W : Weyl n A) {x : A} (h : ∀ k l, k ≠ l → Commute x (W.R k l)) (k l) :
    Commute x (traceless W.R k l) := by
  obtain rfl | ne := eq_or_ne k l
  swap
  · simpa [traceless_apply, ne] using h k l ne
  have z : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  have e : traceless W.R k k = (n : ℂ)⁻¹ • ∑ l, (W.R k k - W.R l l) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub,
      inv_smul_smul₀ z, traceless_apply, ite_eq_left rfl]
  rw [e]
  refine (Commute.sum_right _ _ _ fun l _ => ?_).smul_right _
  obtain rfl | ne := eq_or_ne k l
  · simp
  have := W.R_R k l l k
  simp only [ite_true] at this
  rw [← this]
  exact ((h k l ne).mul_right (h l k ne.symm)).sub_right ((h l k ne.symm).mul_right (h k l ne))

end Algebra

variable (e : Bool)

lemma point_sum (v : Point n) : v = ∑ a, ∑ l, v.1 a l • unit (.g a l) + ∑ a, v.2.1 a • unit (.p a) +
    ∑ l, v.2.2 l • unit (.α l) := by
  ext <;> simp [unit, Prod.fst_sum, Prod.snd_sum, ite_and]

lemma weyl_part_apply (a b : CoordinateIndex₂ n) (W : Forms n) {x} (hx : x ∈ dom n) :
    (weyl e).bos a b W x = wirtingerDeriv e W x (coord a x • unit b) := by
  rw [wirtinger_smul_right]
  exact congrArg (tw e (coord a x) • ·) (wd_apply hx e _ W)

lemma clifford_part_apply (a b : Period n) (W : Forms n) (x) :
    (weyl e).fer a b W x = wedge (idx e a) (contract (idx e b) (W x)) := rfl

lemma weyl_T (i j : Fin n) : (weyl e).T i j = wd e (frameV (unit (.g i j))) :=
  (wd_eq_sum e (fun l => gC j l) (fun l => constV (unit (.g i l))) fun x _ => by
    ext <;> simp [frameAt, unit, Prod.fst_sum, Prod.snd_sum, ite_and]).symm

lemma weyl_dσ (j : Fin n) : (weyl e).dσ j = wd e (frameV (unit (.α j))) :=
  (wd_eq_sum e (fun l => gC j l) (fun l => constV (unit (.α l))) fun x _ => by
    ext <;> simp [frameAt, unit, Prod.fst_sum, Prod.snd_sum]).symm

lemma weyl_dp (j : Fin n) : (weyl e).d (.p j) = wd e (frameV (unit (.p j))) :=
  wd_congr e fun x _ => by ext <;> simp [frameAt, unit]

lemma weyl_β (i : Fin n) : (weyl e).β i = mul ((βC i).bar e) :=
  FormOperator.ext fun W x _ => by simp [Weyl.β, weyl, βC, coord, smul_smul, Finset.sum_smul, mul_comm]

lemma weyl_e (i : Fin n) : (weyl e).e i = wedgeOp e (coframe (.inr i)) :=
  FormOperator.ext fun W x _ => by simp [Weyl.e, weyl, wedgeOp, coframe]

lemma weyl_ισ (i : Fin n) : (weyl e).ισ i = contractOp e (dualFrame (.inr i)) :=
  FormOperator.ext fun W x _ => by simp [Weyl.ισ, weyl, contractOp, dualFrame, coord]

lemma single_apply {ι} [DecidableEq ι] (i j : ι) (x : Point n) :
    (Pi.single i 1 : ι → Coef n) j x = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h]

lemma weyl_ψ (i : Fin n) : (weyl e).ψ (.inl i) = wedgeOp e (coframe (.inl i)) :=
  FormOperator.ext fun W x _ => by simp [weyl, wedgeOp, coframe, single_apply, apply_ite (tw e)]

lemma weyl_ι (i : Fin n) : (weyl e).ι (.inl i) = contractOp e (dualFrame (.inl i)) :=
  FormOperator.ext fun W x _ => by simp [weyl, contractOp, dualFrame, single_apply, apply_ite (tw e)]

lemma weyl_del : (weyl e).del = (del e : FormOperator n) := by
  rw [del, Fintype.sum_sum_type]
  refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_) <;>
    exact congrArg _ (wd_congr e fun x _ => by ext <;> simp [unit, dir, Pi.single_apply, eq_comm])

lemma weyl_theta : (weyl e).theta = (theta e : FormOperator n) := by
  rw [theta, Fintype.sum_sum_type]
  refine congrArg₂ _ (sum_congr rfl fun i _ => congrArg _ ?_) (sum_congr rfl fun k _ => congrArg _ ?_)
  · exact (wd_eq_sum e αC (fun l => constV (unit (.g i l))) fun x _ => by
      ext <;> simp [slide, unit, Prod.fst_sum, Prod.snd_sum, ite_and, Pi.single_apply, eq_comm]).symm
  · exact (wd_eq_sum e pC (fun i => constV (unit (.g i k))) fun x _ => by
      ext <;> simp [slide, unit, Prod.fst_sum, Prod.snd_sum, ite_and, Pi.single_apply, eq_comm]).symm

lemma isBase_of_p {h : Coef n} (c : ∀ x y : Point n, x.2.1 = y.2.1 → h x = h y) : IsBase h := by
  refine ⟨fun z => h ((1 : Matrix (Fin n) (Fin n) ℂ), z.1, 0), fun z p _ => ?_, fun x _ => c _ _ rfl⟩
  refine ContDiffAt.comp (g := h) z (h.smooth _ ⟨p, ?_⟩) (by fun_prop)
  exact (Matrix.det_one (n := Fin n) (R := ℂ)).trans_ne one_ne_zero

lemma within_ops : (weyl e).Within (ops n) where
  T i j := weyl_T e i j ▸ (IsGen.der _ _).mem
  p i := (IsGen.base (isBase_of_p fun x y h => by simp [coord, h])).mem
  q i := (IsGen.base (isBase_of_p fun x y h => by simp [qC_apply, h])).mem
  dp i := weyl_dp e i ▸ (IsGen.der _ _).mem
  ψ i := weyl_ψ e i ▸ (IsGen.wedge _ _).mem
  ι i := weyl_ι e i ▸ (IsGen.contract _ _).mem
  β i := weyl_β e i ▸ (IsGen.beta _ _).mem
  e i := weyl_e e i ▸ (IsGen.wedge _ _).mem
  dσ i := weyl_dσ e i ▸ (IsGen.der _ _).mem
  ισ i := weyl_ισ e i ▸ (IsGen.contract _ _).mem

lemma leftFormDerivation_mem_ops (i j : Fin n) : leftFormDerivation e i j ∈ ops n := traceless_mem (within_ops e).L i j

theorem Q_mem_of {S : Subalgebra ℂ (FormOperator n)} (h : ∀ e i j, leftFormDerivation e i j ∈ S) (μ k) : Q μ k ∈ S :=
  mul_mem (projector_mem S (h _) _) (projector_mem S (h _) _)

theorem Q_mem (μ k) : Q μ k ∈ ops n := Q_mem_of leftFormDerivation_mem_ops μ k

variable {e} {e' : Bool}

lemma central_weyl_part (ne : e' ≠ e) (a b : CoordinateIndex₂ n) : (weyl e).Central ((weyl e').bos a b) := by
  have c (h : Coef n) (A) : br (mul h) (cliff A) = 0 := commutator_eq_zero_iff_commute.2 (cliff_mul_comm _ _).symm
  have d (X : SmoothVectorField n) (A) : br (wd e' X) (cliff A) = 0 := commutator_eq_zero_iff_commute.2 (wd_cliff ..)
  constructor <;> intro _ <;> simp [Weyl.bos, weyl, mul_bracket, commutator_deriv_mul_coord, commutator_mul_mul₂, commutator_deriv_const_const, ne, ne.symm, c, d,
    commutator_swap (mul _) (wd _ _)]

lemma central_clifford_part (ne : e' ≠ e) (a b : Period n) : (weyl e).Central ((weyl e').fer a b) := by
  have c (h : Coef n) (A) : br (cliff A) (mul h) = 0 := commutator_eq_zero_iff_commute.2 (cliff_mul_comm _ _)
  have d (X : SmoothVectorField n) (A) : br (cliff A) (wd e X) = 0 := commutator_eq_zero_iff_commute.2 (wd_cliff ..).symm
  have k {x y z : FormOperator n} (h : y * z = -(z * y)) (h' : x * z = -(z * x)) : br (x * y) z = 0 := by
    rw [br, mul_assoc, h, mul_neg, ← mul_assoc, h']; noncomm_ring
  refine ⟨fun _ => by simp [Weyl.fer, weyl, mul_bracket, c], fun _ => by simp [Weyl.fer, weyl, mul_bracket, d],
    fun _ => k ?_ (cliff_ψψ _ _), fun _ => k (cliff_ιι _ _) ?_⟩ <;> simp [weyl, cliff_ιψ, ne, ne.symm]

lemma central_L (ne : e' ≠ e) (i j : Fin n) : (weyl e).Central ((weyl e').L i j) := by
  have b := central_weyl_part (n := n) ne
  have f := central_clifford_part (n := n) ne
  constructor <;> intro _ <;> simp [Weyl.L, Weyl.T, add_bracket, sum_bracket, (b _ _).z, (b _ _).d, (b _ _).ψ, (b _ _).ι,
    (f _ _).z, (f _ _).d, (f _ _).ψ, (f _ _).ι]

lemma central_R (ne : e' ≠ e) (i j : Fin n) : (weyl e).Central ((weyl e').R i j) := by
  have b := central_weyl_part (n := n) ne
  have f := central_clifford_part (n := n) ne
  constructor <;> intro _ <;> simp [Weyl.R, add_bracket, sum_bracket, (b _ _).z, (b _ _).d, (b _ _).ψ, (b _ _).ι,
    (f _ _).z, (f _ _).d, (f _ _).ψ, (f _ _).ι]

variable (e e')

lemma commute_del_leftFormDerivation (i j : Fin n) : Commute (del e') (leftFormDerivation e i j) := by
  refine commute_traceless (fun i j => .symm ?_) i j
  rw [← weyl_del]
  obtain rfl | ne := eq_or_ne e e'
  exacts [commutator_eq_zero_iff_commute.1 (Weyl.L_del ..), (central_L ne i j).del]

lemma commute_theta_leftFormDerivation (i j : Fin n) : Commute (theta e') (leftFormDerivation e i j) := by
  refine commute_traceless (fun i j => .symm ?_) i j
  rw [← weyl_theta]
  obtain rfl | ne := eq_or_ne e e'
  exacts [commutator_eq_zero_iff_commute.1 (Weyl.L_theta ..), (central_L ne i j).theta]

lemma commute_d1_leftFormDerivation (i j : Fin n) : Commute d₁ (leftFormDerivation e i j) := (commute_del_leftFormDerivation ..).add_left (commute_theta_leftFormDerivation ..)
lemma commute_d2_leftFormDerivation (i j : Fin n) : Commute d₂ (leftFormDerivation e i j) := (commute_del_leftFormDerivation ..).sub_left (commute_theta_leftFormDerivation ..)

lemma commute_Q {x : FormOperator n} (h : ∀ e i j, Commute x (leftFormDerivation e i j)) (μ k) : Commute x (Q μ k) :=
  (commute_projector (h _) _ _).mul_right (commute_projector (h _) _ _)

theorem d₁_Q (μ k) : Commute d₁ (Q μ k : FormOperator n) := commute_Q commute_d1_leftFormDerivation μ k
theorem d₂_Q (μ k) : Commute d₂ (Q μ k : FormOperator n) := commute_Q commute_d2_leftFormDerivation μ k

def special (n : ℕ) : Subalgebra ℂ (FormOperator n) := .centralizer ℂ {x | ∃ e k l, k ≠ l ∧ (weyl e).R k l = x}

lemma mem_special {B : FormOperator n} : B ∈ special n ↔ ∀ e k l, k ≠ l → Commute ((weyl e).R k l) B :=
  ⟨fun h e k l ne => h _ ⟨e, k, l, ne, rfl⟩, fun h => by rintro _ ⟨e, k, l, ne, rfl⟩; exact h e k l ne⟩

lemma special_aeval {B : FormOperator n} (b : B ∈ special n) (P : Polynomial ℂ) (k l) :
    Commute B (Polynomial.aeval (traceless (weyl (n := n) e).R)ᵀ P k l) :=
  mem_centralizer_singleton.1 (aeval_mem (fun k l => mem_centralizer_singleton.2
    (Weyl.commute_right _ (fun k l ne => (mem_special.1 b e k l ne).symm) l k)) P k l)

theorem eigen_special {μ} {B : FormOperator n} (b : B ∈ special n) {W} (w : W ∈ eigen μ) : B W ∈ eigen μ := by
  rw [mem_eigen] at w ⊢
  intro e k l
  rw [← Module.End.mul_apply, ← (special_aeval e b _ k l).eq, Module.End.mul_apply, w, map_zero]

def rightField (k l : Fin n) (x : Point n) : Point n :=
  (fun a b => if l = b then x.1 a k else 0, 0, fun b => if l = b then x.2.2 k else 0)

lemma R_apply (k l : Fin n) (W : Forms n) {x} (hx : x ∈ dom n) : (weyl e).R k l W x =
    wirtingerDeriv e W x (rightField k l x) + wedge (idx e (.inr k)) (contract (idx e (.inr l)) (W x)) := by
  simp only [Weyl.R, LinearMap.add_apply, Forms.add_apply, LinearMap.sum_apply, Forms.sum_apply,
    weyl_part_apply e _ _ W hx, clifford_part_apply, ← wirtinger_sum_right, ← wirtinger_add_right]
  congr 2
  ext <;> simp [rightField, unit, coord, Prod.fst_sum, Prod.snd_sum, ite_and]

def rightBy (h : Matrix (Fin n) (Fin n) ℂ) (x : Point n) : Point n := (Matrix.of x.1 * h, x.2.1, x.2.2 ᵥ* h)

lemma add_rightField (k l : Fin n) (t : ℂ) (x : Point n) :
    x + t • rightField k l x = rightBy (Matrix.transvection k l t) x := by
  refine Prod.ext (funext₂ fun a b => ?_) (Prod.ext (by simp [rightField, rightBy]) (funext fun b => ?_))
  · change _ = (Matrix.of x.1 * Matrix.transvection k l t) a b
    rw [Matrix.transvection, Matrix.mul_add, Matrix.mul_one]
    simp [rightField, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_comm]
  · simp only [rightBy, Matrix.transvection, Matrix.vecMul_add, Matrix.vecMul_one]
    simp [rightField, Matrix.vecMul, dotProduct, Matrix.single_apply, ite_and, mul_comm]

lemma detAt_rightBy {h : Matrix (Fin n) (Fin n) ℂ} (d : h.det = 1) (x : Point n) : detAt (rightBy h x) = detAt x :=
  (Matrix.det_mul (.of x.1) h).trans (by rw [d, mul_one]; rfl)

lemma rightBy_mem {h : Matrix (Fin n) (Fin n) ℂ} (d : h.det = 1) {x} (hx : x ∈ dom n) : rightBy h x ∈ dom n :=
  ⟨hx.1, by rw [detAt_rightBy d]; exact hx.2⟩

def RightInvariant {E : Type*} (F : Point n → E) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) ℂ, h.det = 1 → ∀ x ∈ dom n, F (rightBy h x) = F x

lemma rightInvariant_β (i : Fin n) : RightInvariant (βC i) := fun h d x _ => by
  rw [βC_apply, βC_apply]
  change ((x.2.2 ᵥ* h) ᵥ* (Matrix.of x.1 * h)⁻¹) i = _
  rw [Matrix.mul_inv_rev, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv_cancel_left _ _ (by simp [d])]

lemma rightInvariant_y : RightInvariant (yAt (n := n)) := fun h d x hx => by
  simp only [yAt_eq, rightInvariant_β _ h d x hx]
  rfl

theorem mul_special {h : Coef n} (r : RightInvariant h) : mul h ∈ special n := by
  refine mem_special.2 fun e k l ne => FormOperator.ext fun W x hx => ?_
  have z : wirtingerDeriv e h x (rightField k l x) = 0 := by
    rw [wirtinger_of_affine_on_line (u := 0) (h.smooth.diff hx) fun t => by
      rw [add_rightField, r _ (Matrix.det_transvection_of_ne k l ne t) x hx]; simp]
    simp
  have : wirtingerDeriv e (mul h W) x (rightField k l x) = _ := wirtingerDeriv_smul (h.smooth.diff hx) (W.smooth.diff hx) e _
  simp [R_apply e k l _ hx, this, z]

lemma within_special : (weyl e).Within (special n) := by
  have w (e' k l) : (weyl e).Within (.centralizer ℂ {(weyl (n := n) e').R k l}) := by
    obtain rfl | ne := eq_or_ne e' e
    · exact (weyl e').within.mono fun x h => mem_centralizer_singleton.2 (h _ ⟨k, l, rfl⟩)
    refine (central_R ne k l).within fun a => ?_
    have c (h : Coef n) (A) : br (cliff A) (mul h) = 0 := commutator_eq_zero_iff_commute.2 (cliff_mul_comm _ _)
    simp [Weyl.R, Weyl.bos, Weyl.fer, weyl, add_bracket, sum_bracket, mul_bracket, commutator_mul_mul₂, c,
      fun b => commutator_deriv_mul_qC e' e (u := unit (.g b l)) (by ext; simp [unit]),
      commutator_deriv_mul_qC e' e (u := unit (.α l)) (by ext; simp [unit])]
  constructor <;> intros <;> refine mem_special.2 fun e' k l _ => mem_centralizer_singleton.1 ?_ <;> have := w e' k l
  exacts [this.T _ _, this.p _, this.q _, this.dp _, this.ψ _, this.ι _, this.β _, this.e _, this.dσ _, this.ισ _]

theorem ops_le_special : ops n ≤ special n := by
  refine Algebra.adjoin_le fun B (b : IsGen B) => ?_
  cases b with
  | base b =>
    obtain ⟨H, -, b⟩ := b
    refine mul_special fun h d x hx => ?_
    rw [b _ hx, b _ (rightBy_mem d hx), baseOf, detAt_rightBy d, rightInvariant_y h d x hx]
    rfl
  | beta e i => exact weyl_β e i ▸ (within_special e).β i
  | wedge e a =>
    obtain i | i := a
    exacts [weyl_ψ e i ▸ (within_special e).ψ i, weyl_e e i ▸ (within_special e).e i]
  | contract e a =>
    obtain i | i := a
    exacts [weyl_ι e i ▸ (within_special e).ι i, weyl_ισ e i ▸ (within_special e).ισ i]
  | der e ξ =>
    have w := within_special (n := n) e
    have : wd e (frameV ξ) = ∑ a, ∑ l, tw e (ξ.1 a l) • (weyl e).T a l +
        ∑ a, tw e (ξ.2.1 a) • (weyl e).d (.p a) + ∑ l, tw e (ξ.2.2 l) • (weyl e).dσ l := by
      refine FormOperator.ext fun W x hx => ?_
      conv_lhs => rw [point_sum ξ]
      simp only [weyl_T, weyl_dp, weyl_dσ, wd_apply hx, frameV_apply, frameAt_add, frameAt_sum, frameAt_smul,
        wirtinger_add_right, wirtinger_sum_right, wirtinger_smul_right, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Forms.add_apply, Forms.sum_apply, Forms.smul_apply]
    rw [this]
    exact add_mem (add_mem (sum_mem fun _ _ => sum_mem fun _ _ => Subalgebra.smul_mem _ (w.T _ _) _)
      (sum_mem fun _ _ => Subalgebra.smul_mem _ (w.dp _) _)) (sum_mem fun _ _ => Subalgebra.smul_mem _ (w.dσ _) _)

end FormsAsCovers.Infinity.Capelli
