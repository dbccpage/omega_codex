import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.DiagonalMatrices
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Meta.Tm
open Function Topology Filter Matrix
set_option linter.unusedSectionVars false
variable {q N : ℕ} [NeZero q] {L V : Type} [NormedField L] [IsUltrametricDist L] [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V]
  {ζ : AddChar (ZMod q) L} {f f' h h' : V → ZMod q} {a b : ZMod q}

variable (q) in
theorem exists_phase (Y : Type) [Nonempty Y] : ∃ F : (ZMod q → Y) → ZMod q, ∀ u, Injective u → ∀ k, F (fun j => u (j + k)) = k + F u := by
  refine ⟨fun u => -invFun u (Classical.epsilon (· ∈ Set.range u)), fun u hu k => ?_⟩
  have e (u : ZMod q → Y) := invFun_eq (Classical.epsilon_spec (p := (· ∈ Set.range u)) (Set.range_nonempty u))
  have r : Set.range (fun j => u (j + k)) = Set.range u := (add_right_surjective k).range_comp u
  have := hu ((e fun j => u (j + k)).trans (.trans (congrArg (fun s : Set Y => Classical.epsilon (· ∈ s)) r) (e u).symm))
  linear_combination -this

structure IsRoot (ζ : AddChar (ZMod q) L) : Prop where
  norm : ∀ k, ‖ζ k‖ = 1
  sub : ∀ j k, j ≠ k → ‖ζ j - ζ k‖ = 1

variable (L) in
def intg : Subring L := (NormedField.valuation (K := L)).integer

theorem mem_integers_iff_norm_le_one₂₆ {x : L} : x ∈ intg L ↔ ‖x‖ ≤ 1 := .rfl

theorem IsRoot.card (z : IsRoot ζ) (P : Type) [AddCommGroup P] [Module (intg L) P] [Fintype P] : (Fintype.card P : ZMod q) = 1 := by
  obtain ⟨F, hF⟩ := exists_phase q P
  let η (k) : intg L := ⟨ζ k, mem_integers_iff_norm_le_one₂₆.2 (z.norm k).le⟩
  have un (x : intg L) (k : ‖x.1‖ = 1) : IsUnit x :=
    .of_mul_eq_one ⟨x.1⁻¹, mem_integers_iff_norm_le_one₂₆.2 (by rw [norm_inv, k, inv_one])⟩ (Subtype.ext (mul_inv_cancel₀ (norm_pos_iff.1 (k ▸ one_pos))))
  have e (x : P) : F (fun j => η j • η 1 • x) + (if x = 0 then 1 else 0) = 1 + F fun j => η j • x := by
    split_ifs with k
    · simp only [k, smul_zero, add_comm]
    rw [add_zero, ← hF _ fun i j e => by_contra fun n => k ((un (η i - η j) (z.sub i j n)).smul_eq_zero.1 (by rw [sub_smul]; exact sub_eq_zero.2 e))]
    simp only [smul_smul, η, ζ.map_add_eq_mul]; rfl
  have := Fintype.sum_congr _ _ e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, (un (η 1) (z.norm 1)).smul_bijective.sum_comp fun x : P => F fun j => η j • x, add_comm] at this
  simpa using this.symm

variable (L) in
inductive IntegralGraph : (V → ZMod q) → ZMod q → Prop
  | zero : IntegralGraph 0 0
  | add {h h' : V → ZMod q} {a b : ZMod q} : IntegralGraph h a → IntegralGraph h' b → IntegralGraph (h + h') (a + b)
  | coset (M : Submodule (intg L) V) : IsOpen (M : Set V) → IsCompact (M : Set V) → ∀ x c, IntegralGraph (fun y => if y - x ∈ M then c else 0) c

theorem finite_image {M : Submodule (intg L) V} (o : IsOpen (M : Set V)) {C} (c : IsCompact C) : (M.mkQ '' C).Finite :=
  have : DiscreteTopology (V ⧸ M) := QuotientAddGroup.discreteTopology (N := M.toAddSubgroup) o
  (c.image M.isOpenQuotientMap_mkQ.continuous).finite_of_discrete

theorem mkQ_out {M : Submodule (intg L) V} (y : V ⧸ M) : M.mkQ y.out = y := y.out_eq

theorem IntegralGraph.hasSum (z : IsRoot ζ) (k : IntegralGraph L h a) : ∃ M₀ : Submodule (intg L) V, IsOpen (M₀ : Set V) ∧
    ∀ M ≤ M₀, IsOpen (M : Set V) → HasSum (fun y : V ⧸ M => h y.out) a := by
  induction k with
  | zero => exact ⟨⊤, isOpen_univ, fun _ _ _ => hasSum_zero⟩
  | add _ _ a b =>
    obtain ⟨⟨M, o, a⟩, M', o', b⟩ := And.intro a b
    exact ⟨M ⊓ M', o.inter o', fun _ l o => (a _ (l.trans inf_le_left) o).add (b _ (l.trans inf_le_right) o)⟩
  | coset M₀ o cp x c =>
    refine ⟨M₀, o, fun M l o => ?_⟩
    have : Fintype (M₀.map M.mkQ) := (finite_image o cp).fintype
    have := hasSum_fintype fun _ : M₀.map M.mkQ => c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, z.card, one_mul] at this
    refine ((Equiv.subRight (M.mkQ x)).hasSum_iff.2 ((hasSum_subtype_iff_indicator (f := fun _ => c) (s := (M₀.map M.mkQ : Set (V ⧸ M)))).1 this)).congr_fun
      fun y => if_congr ?_ rfl rfl
    conv_lhs => rw [← sup_eq_right.2 l, ← Submodule.comap_map_mkQ, Submodule.mem_comap, map_sub, mkQ_out]
    rfl

theorem IntegralGraph.unique (z : IsRoot ζ) (k : IntegralGraph L h a) (k' : IntegralGraph L h' b) (e : ∀ x, h x = h' x) : a = b := by
  obtain rfl := funext e
  obtain ⟨⟨M, o, a⟩, M', o', b⟩ := And.intro (k.hasSum z) (k'.hasSum z)
  exact (a (M ⊓ M') inf_le_left (o.inter o')).unique (b (M ⊓ M') inf_le_right (o.inter o'))

theorem IntegralGraph.sum {ι : Type} (T : Finset ι) {h : ι → V → ZMod q} {a : ι → ZMod q} (k : ∀ i, IntegralGraph L (h i) (a i)) : IntegralGraph L (∑ i ∈ T, h i) (∑ i ∈ T, a i) :=
  Finset.sum_hom_rel .zero fun i _ _ => (k i).add

theorem IntegralGraph.comp (k : IntegralGraph L h a) (g : V ≃L[L] V) : IntegralGraph L (fun x => h (g x)) a := by
  induction k with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | coset M o cp x c =>
    simpa using IntegralGraph.coset (M.comap (g.toLinearMap.restrictScalars (intg L))) (o.preimage g.continuous) (g.toHomeomorph.isCompact_preimage.2 cp) (g.symm x) c

variable (L V) in
def closedBallSubmodule {r : ℝ} (r0 : 0 < r) : Submodule (intg L) V :=
  { (IsUltrametricDist.closedBall_openAddSubgroup V r0).toAddSubmonoid with
    smul_mem' := fun c x k => mem_closedBall_zero_iff.2 ((norm_smul_le c.1 x).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (mem_integers_iff_norm_le_one₂₆.1 c.2)).trans (mem_closedBall_zero_iff.1 k))) }

theorem mem_closedBallSubmodule {r : ℝ} (r0 : 0 < r) {x} : x ∈ closedBallSubmodule L V r0 ↔ ‖x‖ ≤ r := mem_closedBall_zero_iff

structure Test (h : V → ZMod q) : Prop where
  cont : Continuous h
  cpt : HasCompactSupport h
  zero : h 0 = 0

theorem Test.sub (a : Test h) (b : Test h') : Test (h - h') := ⟨a.1.sub b.1, a.2.sub b.2, by simp [a.3, b.3]⟩

theorem Test.mul (a : Test h) (b : ∀ x ≠ 0, ContinuousAt f x) : Test (h * f) := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, a.2.mul_right, by simp [a.3]⟩
  obtain rfl | k := eq_or_ne x 0
  · exact EventuallyEq.continuousAt (y := 0) ((((IsLocallyConstant.iff_continuous _).2 a.1).eventually_eq 0).mono fun y e => by simp [e, a.3])
  · exact a.1.continuousAt.mul (b x k)

structure Sec (ζ : AddChar (ZMod q) L) (f : V → ZMod q) : Prop where
  cont : ∀ x ≠ 0, ContinuousAt f x
  rot : ∀ x ≠ 0, ∀ k, f (ζ k • x) = k + f x

theorem Sec.comp (s : Sec ζ f) (g : V ≃L[L] V) : Sec ζ fun x => f (g x) :=
  ⟨fun x k => (s.1 _ (by simpa)).comp g.continuous.continuousAt, fun x n k => by rw [map_smul, s.2 _ (by simpa)]⟩

variable (V) in
theorem IsRoot.exists_sec (z : IsRoot ζ) : ∃ f : V → ZMod q, Sec ζ f ∧ ∀ x y, ‖y - x‖ < ‖x‖ → f y = f x := by
  obtain ⟨F, hF⟩ := exists_phase q (Set V)
  have near (x y : V) (k : ‖y - x‖ < ‖x‖) : F (fun j => Metric.ball (ζ j • y) ‖y‖) = F fun j => Metric.ball (ζ j • x) ‖x‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm k.ne
    rw [sub_add_cancel, max_eq_right k.le] at this
    rw [this]
    exact congrArg F (funext fun j => (IsUltrametricDist.ball_eq_of_mem (by rwa [mem_ball_iff_norm, ← smul_sub, norm_smul, z.norm, one_mul])).symm)
  refine ⟨_, ⟨fun x n => ?_, fun x n k => ?_⟩, near⟩
  · exact EventuallyEq.continuousAt (eventually_of_mem (Metric.ball_mem_nhds x (norm_pos_iff.2 n)) fun y k => near x y (mem_ball_iff_norm.1 k))
  · rw [← hF]
    · simp only [norm_smul, z.norm, one_mul, ζ.map_add_eq_mul, mul_smul]
    refine fun i j e => by_contra fun k => ?_
    have := e.subset (Metric.mem_ball_self (norm_pos_iff.2 n))
    simp only [mem_ball_iff_norm, ← sub_smul, norm_smul, z.sub i j k, one_mul, lt_irrefl] at this

theorem Test.cut (a : Test h) (s : Sec ζ f) (k) : Test fun x => if f x = k then h x else 0 := by
  simpa [Pi.mul_def] using a.mul fun x n => (continuous_of_discreteTopology (f := fun t => if t = k then 1 else 0)).continuousAt.comp (s.1 x n)

variable [ProperSpace V]

variable (L) in
theorem IntegralGraph.ball {r : ℝ} (r0 : 0 < r) (x : V) (c : ZMod q) : IntegralGraph L (fun y => if ‖y - x‖ ≤ r then c else 0) c := by
  simpa only [mem_closedBallSubmodule] using IntegralGraph.coset (closedBallSubmodule L V r0) (IsUltrametricDist.isOpen_closedBall _ r0.ne') (isCompact_closedBall 0 r) x c

variable (L) in
theorem Test.exists_integralGraph (t : Test h) : ∃ a, IntegralGraph L h a := by
  obtain ⟨r, r0, k⟩ : ∃ r > 0, ∀ x y, ‖x - y‖ ≤ r → h x = h y := by
    obtain ⟨r, r0, k⟩ := Metric.uniformContinuous_iff.1 ((t.2.comp_left (g := ZMod.val) ZMod.val_zero).uniformContinuous_of_continuous
      (continuous_of_discreteTopology.comp t.1)) 1 one_pos
    exact ⟨r / 2, half_pos r0, fun x y l => ZMod.val_injective q (by_contra fun n =>
      (k (a := x) (b := y) (by rw [dist_eq_norm]; linarith)).not_ge (Nat.pairwise_one_le_dist n))⟩
  have fin := finite_image (M := closedBallSubmodule L V r0) (IsUltrametricDist.isOpen_closedBall _ r0.ne') t.2
  have e (x) (y : V ⧸ closedBallSubmodule L V r0) : ‖x - y.out‖ ≤ r ↔ (closedBallSubmodule L V r0).mkQ x = y := by
    rw [← mem_closedBallSubmodule (L := L) r0, ← Submodule.Quotient.eq, Submodule.Quotient.mk_out]; rfl
  have := IntegralGraph.sum fin.toFinset fun y => IntegralGraph.ball L r0 y.out (h y.out)
  refine ⟨_, (congrArg (IntegralGraph L · _) (funext fun x => ?_)).mp this⟩
  simp only [Finset.sum_apply, e, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
  split_ifs with m
  exacts [(k _ _ ((e _ _).2 rfl)).symm, (image_eq_zero_of_notMem_tsupport fun n => m ⟨x, n, rfl⟩).symm]

variable (L) in
def integralOverZeroSet (f h : V → ZMod q) : ZMod q := Classical.epsilon (IntegralGraph L fun x => if f x = 0 then h x else 0)

theorem Test.itg (t : Test h) (s : Sec ζ f) : IntegralGraph L (fun x => if f x = 0 then h x else 0) (integralOverZeroSet L f h) :=
  Classical.epsilon_spec ((t.cut s 0).exists_integralGraph L)

theorem oint_sub_of_test (z : IsRoot ζ) (s : Sec ζ f) (a : Test h) (b : Test h') : integralOverZeroSet L f (h - h') = integralOverZeroSet L f h - integralOverZeroSet L f h' :=
  eq_sub_of_add_eq ((((a.sub b).itg s).add (b.itg s)).unique z (a.itg s) fun x => by by_cases k : f x = 0 <;> simp [k])

theorem oint_eq_of_sec_of_invariant (z : IsRoot ζ) (s : Sec ζ f) (s' : Sec ζ f') (t : Test h) (inv : ∀ x ≠ 0, ∀ k, h (ζ k • x) = h x) : integralOverZeroSet L f h = integralOverZeroSet L f' h := by
  have I (k) := (t.cut s' k).itg s
  obtain ⟨g, hg⟩ : ∃ g : ZMod q → V ≃L[L] V, ∀ k x, g k x = ζ k • x := ⟨fun k => .smulLeft (ζ.val_isUnit k).unit, fun _ _ => rfl⟩
  refine ((t.itg s).unique z (.sum .univ I) fun x => ?_).trans ((IntegralGraph.sum .univ fun k => (I k).comp (g k)).unique z (t.itg s') fun x => ?_)
  · simp
  obtain rfl | n := eq_or_ne x 0
  · simp [t.3]
  · simp [hg, s.2 x n, s'.2 x n, inv x n, add_eq_zero_iff_eq_neg]

def lin (g : GL (Fin N) L) : (Fin N → L) ≃L[L] Fin N → L :=
  ⟨g.toLin.toLinearEquiv, continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩

theorem lin_apply (g : GL (Fin N) L) (x) : lin g x = g.1 *ᵥ x := rfl
theorem lin_lin (g g' : GL (Fin N) L) (x) : lin g (lin g' x) = lin (g * g') x := mulVec_mulVec x g.1 g'.1
theorem lin_one (x : Fin N → L) : lin 1 x = x := one_mulVec x
theorem lin_diagonalGL_apply (s : Fin N → Lˣ) (x i) : lin (dg s) x i = s i * x i := by rw [lin_apply, val_diagonalGL, mulVec_diagonal]

def IsInt (u : GL (Fin N) L) : Prop := (∀ i j, ‖u.1 i j‖ ≤ 1) ∧ ∀ i j, ‖u⁻¹.1 i j‖ ≤ 1

theorem isInt_diagonalGL {s : Fin N → Lˣ} (k : ∀ i, ‖(s i).1‖ = 1) : IsInt (dg s) := by
  rw [IsInt, ← map_inv]
  constructor <;> intro i j <;> rw [val_diagonalGL, diagonal_apply] <;> split_ifs <;> simp [k]

def del (q) (a : GL (Fin N) L) (x : Fin N → L) : ZMod q := (if ‖lin a⁻¹ x‖ ≤ 1 then 1 else 0) - if ‖x‖ ≤ 1 then 1 else 0

theorem del_right {u : GL (Fin N) L} (k : IsInt u) (a) : del q (a * u) = del q a := by
  have le (u : GL (Fin N) L) (k : ∀ i j, ‖u.1 i j‖ ≤ 1) (x) (l : ‖x‖ ≤ 1) : ‖lin u x‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (f := fun j => u.1 i j * x j) zero_le_one fun j _ =>
      (norm_mul_le _ _).trans (mul_le_one₀ (k i j) (norm_nonneg _) ((norm_le_pi_norm x j).trans l))
  have this (x) : ‖lin u⁻¹ x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := ⟨fun l => by simpa only [lin_lin, mul_inv_cancel, lin_one] using le u k.1 _ l, le _ k.2 x⟩
  ext x; simp only [del, _root_.mul_inv_rev, ← lin_lin, this]

variable [ProperSpace L]

theorem test_del (a : GL (Fin N) L) : Test (del q a) := by
  have c : Continuous fun x : Fin N → L => if ‖x‖ ≤ 1 then (1 : ZMod q) else 0 := by
    refine ((IsUltrametricDist.isClopen_closedBall (0 : Fin N → L) one_ne_zero).continuous_indicator (continuous_const (y := (1 : ZMod q)))).congr fun x => ?_
    simp [Set.indicator_apply]
  have k : HasCompactSupport fun x : Fin N → L => if ‖x‖ ≤ 1 then (1 : ZMod q) else 0 :=
    .intro (isCompact_closedBall 0 1) fun x n => if_neg (mt mem_closedBall_zero_iff.2 n)
  exact ⟨(c.comp (lin a⁻¹).continuous).sub c, (k.comp_homeomorph (lin a⁻¹).toHomeomorph).sub k, by simp [del]⟩

def Gauss (ζ : AddChar (ZMod q) L) (s : L) (t : ZMod q) : Prop := ∃ (e : L → ZMod q) (ι : Type) (T : Finset ι) (r : ι → L) (c : ι → ZMod q), Sec ζ e ∧
  (∀ i, ‖r i‖ ≤ 1) ∧ t = ∑ i ∈ T, c i ∧ ∀ x, ‖x‖ ≤ 1 → (∑ i ∈ T, if ‖x - r i‖ < 1 then c i else 0) = if ¬ ‖x‖ < 1 ∧ e x = 0 then e (s * x) else 0

structure IsLoc (ζ : AddChar (ZMod q) L) (φ : GL (Fin N) L → GL (Fin N) L → ZMod q) : Prop where
  mul : ∀ g g' a, φ (g * g') a = φ g (g' * a) + φ g' a - φ g g'
  one : ∀ g, φ g 1 = 0
  right : ∀ g a u, IsInt u → φ g (a * u) = φ g a
  gauss : ∀ s j (ϖ : Lˣ) t, (∀ i, ‖(s i).1‖ = 1) → (∀ x, ‖ϖ.1⁻¹ * x‖ ≤ 1 ↔ ‖x‖ < 1) → Gauss ζ (s j) t → φ (dg s) (dg (Pi.mulSingle j ϖ)) = -t

theorem Sec.glue (z : IsRoot ζ) {f : (Fin N → L) → ZMod q} (s : Sec ζ f) {e : L → ZMod q} (t : Sec ζ e) (j) :
    Sec ζ fun x => if ‖x j‖ < 1 then f x else e (x j) := by
  have ne {x : L} (k : ¬ ‖x‖ < 1) : x ≠ 0 := fun e => k (by simp [e])
  have cl : IsClopen {x : Fin N → L | ‖x j‖ < 1} := by
    simpa [Set.preimage] using (IsUltrametricDist.isClopen_ball (0 : L) 1).preimage (continuous_apply (A := fun _ => L) j)
  refine ⟨fun x n => ?_, fun x n k => ?_⟩
  · by_cases k : ‖x j‖ < 1
    · exact (s.1 x n).congr (eventually_of_mem (cl.2.mem_nhds k) fun y m => (if_pos m).symm)
    · exact ((t.1 _ (ne k)).comp (f := fun x : Fin N → L => x j) (continuous_apply j).continuousAt).congr
        (eventually_of_mem (cl.compl.2.mem_nhds k) fun y m => (if_neg m).symm)
  · simp only [Pi.smul_apply, norm_smul, z.norm, one_mul]
    split_ifs with l
    exacts [s.2 x n k, t.2 _ (ne l) k]

variable (N) in
theorem IsRoot.exists_loc (z : IsRoot ζ) : ∃ φ, IsLoc (N := N) ζ φ := by
  obtain ⟨f₀, s₀, -⟩ := z.exists_sec (Fin N → L)
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin N) L → _ → ZMod q, ∀ a f, P a f = integralOverZeroSet L f₀ (del q a * f) := ⟨_, fun _ _ => rfl⟩
  have J (a) {e f f'} (s : Sec ζ e) (t : Sec ζ f) (t' : Sec ζ f') :
      IntegralGraph L (fun x => if e x = 0 then del q a x * f x - del q a x * f' x else 0) (P a f - P a f') := by
    have T := ((test_del a).mul t.1).sub ((test_del a).mul t'.1)
    rw [hP, hP, ← oint_sub_of_test z s₀ ((test_del a).mul t.1) ((test_del a).mul t'.1), oint_eq_of_sec_of_invariant z s₀ s T fun x n k => ?_]
    · exact T.itg s
    simp only [Pi.sub_apply, Pi.mul_apply, t.2 x n, t'.2 x n, del, map_smul, norm_smul, z.norm, one_mul]; ring
  obtain ⟨φ, hφ⟩ : ∃ φ : _ → _ → ZMod q, ∀ {f}, Sec ζ f → ∀ g a, φ g a = P a (fun x => f (lin g x)) + P g f - P (g * a) f := by
    refine ⟨fun g a => P a (fun x => f₀ (lin g x)) + P g f₀ - P (g * a) f₀, fun {f} s g a => ?_⟩
    have := ((J (g * a) s s s₀).comp (lin g)).unique z (((J g s s s₀).comp (lin g)).add (J a (s.comp (lin g)) (s.comp (lin g)) (s₀.comp (lin g)))) fun x => by
      simp only [Pi.add_apply, del, lin_lin, _root_.mul_inv_rev, inv_mul_cancel_right, inv_mul_cancel, lin_one]
      by_cases k : f (lin g x) = 0 <;> simp only [k, if_true, if_false] <;> ring
    linear_combination this
  have R {u} (k : IsInt u) (a f) : P (a * u) f = P a f := by rw [hP, hP, del_right k]
  refine ⟨φ, fun g g' a => ?_, fun g => ?_, fun g a u k => by simp only [hφ s₀, ← mul_assoc, R k], ?_⟩
  · rw [hφ (s₀.comp (lin g)) g']; simp only [hφ s₀, lin_lin, mul_assoc]; ring
  · rw [hφ s₀, mul_one, add_sub_cancel_right, hP]
    exact (((test_del 1).mul (s₀.comp (lin g)).1).itg s₀).unique z .zero (by simp [del, lin_one])
  rintro s j ϖ _ hs hϖ ⟨e, ι, T, r, c, se, hr, rfl, H⟩
  have t := s₀.glue z se j
  have mem (x) : ‖lin (dg (Pi.mulSingle j ϖ))⁻¹ x‖ ≤ 1 ↔ ‖x‖ ≤ 1 ∧ ‖x j‖ < 1 := by
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, ← map_inv, lin_diagonalGL_apply]
    have this (i) : ‖((Pi.mulSingle j ϖ : Fin N → Lˣ)⁻¹ i).1 * x i‖ ≤ 1 ↔ ‖x i‖ ≤ 1 ∧ (i = j → ‖x i‖ < 1) := by
      obtain rfl | n := eq_or_ne i j
      · rw [Pi.inv_apply, Pi.mulSingle_eq_same, Units.val_inv_eq_inv_val, hϖ]; grind
      · simp [n]
    simp only [this, forall_and, forall_eq]
  have sh (x : Fin N → L) (i) : ‖x - fun _ => r i‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    simp only [← mem_closedBallSubmodule (L := L) one_pos]
    exact Submodule.sub_mem_iff_left _ ((mem_closedBallSubmodule _).2 ((pi_norm_const_le _).trans (hr i)))
  have e0 := (((test_del 1).mul t.1).itg s₀).unique z .zero (by simp [del, lin_one])
  rw [← hP, ← R (isInt_diagonalGL hs), one_mul] at e0
  rw [hφ t, ← map_mul, mul_comm, map_mul, R (isInt_diagonalGL hs), e0, add_zero, ← neg_sub, neg_inj]
  refine (J _ t t (t.comp (lin (dg s)))).unique z
    (.sum T fun i => (IntegralGraph.ball L one_pos (lin (dg (Pi.mulSingle j ϖ))⁻¹ fun _ => r i) (c i)).comp (lin (dg (Pi.mulSingle j ϖ))⁻¹)) fun x => ?_
  simp only [Finset.sum_apply, ← map_sub, del, mem, sh, Pi.sub_apply, lin_diagonalGL_apply, norm_mul, hs, one_mul]
  by_cases l : ‖x‖ ≤ 1
  · simp only [l, true_and, H _ ((norm_le_pi_norm x j).trans l)]
    by_cases k : ‖x j‖ < 1 <;> simp +contextual [k]
  · simp [l]

theorem gauss_fin {k : Type} [Field k] [Fintype k] (η : AddChar (ZMod q) k) (e : k → ZMod q) (rot : ∀ r ≠ 0, ∀ j, e (η j * r) = j + e r)
    {s : k} (s0 : s ≠ 0) {T : Finset k} (hT : ∀ r, r ∈ T ↔ r ≠ 0 ∧ e r = 0) : s ^ ((Fintype.card k - 1) / q) = η (∑ r ∈ T, e (s * r)) := by
  have η0 (j) := (η.val_isUnit j).ne_zero
  obtain ⟨n, hn⟩ : ∃ n : k → k, ∀ r, n r = η (-e r) * r := ⟨_, fun _ => rfl⟩
  have mem {r} (h : r ≠ 0) : n r ∈ T := by simp [hT, hn, h, η0, rot r h]
  have back (r) : η (e r) * n r = r := by rw [hn, ← mul_assoc, ← η.map_add_eq_mul]; simp
  have fix {r} (h : r ∈ T) (j) : n (η j * r) = r := by rw [hT] at h; rw [hn, rot r h.1, h.2, ← mul_assoc, ← η.map_add_eq_mul]; simp
  have ne {r} (h : r ∈ T) := ((hT r).1 h).1
  have card : (Finset.univ.erase (0 : k)).card = (T ×ˢ (.univ : Finset (ZMod q))).card := by
    refine Finset.card_nbij' (fun r => (n r, e r)) (fun x => η x.2 * x.1) (fun r h => ?_) (fun x h => ?_) (fun r _ => back r) fun x h => ?_
    · simpa using mem (by simpa using h)
    · simpa [η0] using ne (Finset.mem_product.1 h).1
    · have h := (Finset.mem_product.1 h).1
      simp [fix h, rot _ (ne h), ((hT _).1 h).2]
  have pr : ∏ r ∈ T, n (s * r) = ∏ r ∈ T, r :=
    Finset.prod_nbij' (n <| s * ·) (n <| s⁻¹ * ·) (fun r h => mem (mul_ne_zero s0 (ne h))) (fun r h => mem (mul_ne_zero (inv_ne_zero s0) (ne h)))
      (fun r h => by rw [hn (s * r), mul_left_comm, inv_mul_cancel_left₀ s0, fix h])
      (fun r h => by rw [hn (s⁻¹ * r), mul_left_comm, mul_inv_cancel_left₀ s0, fix h]) fun _ _ => rfl
  have := Finset.prod_congr (s₁ := T) rfl fun r _ => back (s * r)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, pr, mul_left_inj' (Finset.prod_ne_zero_iff.2 fun _ => ne), Finset.prod_const] at this
  rw [show Fintype.card k - 1 = T.card * q by simpa using card, Nat.mul_div_cancel _ (NeZero.pos q), ← this]
  exact (map_prod η.toMonoidHom (fun r => .ofAdd (e (s * r))) T).symm

end ArtinAllFields.EF.Sh.Meta.Tm
