import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.InvariantOperators

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Newton
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ} (e : Bool)

section Pairs

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {S : Subalgebra ℂ (A × B)}
  {L : Matrix (Fin n) (Fin n) A} {L' : Matrix (Fin n) (Fin n) B}

lemma traceless_pair {L : Fin n → Fin n → A} {L' : Fin n → Fin n → B} (h : ∀ a b, (L a b, L' a b) ∈ S) (a b) :
    (traceless L a b, traceless L' a b) ∈ S := by
  convert traceless_mem h a b using 1
  by_cases e : a = b <;> ext <;> simp [traceless_apply, e, Prod.fst_sum, Prod.snd_sum]

variable (h : ∀ a b, (L a b, L' a b) ∈ S)
include h

lemma capAt_pair (c) : (capAt L c, capAt L' c) ∈ S := by
  convert capAt_mem (L := .of fun a b => (L a b, L' a b)) S h c using 1
  exact .symm (Prod.ext (capAt_map (.fst ℂ A B) c) (capAt_map (.snd ℂ A B) c))

lemma projector_pair (μ k) : (projector L μ k, projector L' μ k) ∈ S := by
  convert projector_mem (L := .of fun a b => (L a b, L' a b)) (μ := μ) S h k using 1
  exact .symm (Prod.ext (projector_map (.fst ℂ A B) k) (projector_map (.snd ℂ A B) k))

open Polynomial in
lemma aeval_pair (P : ℂ[X]) (a b) : (aeval L P a b, aeval L' P a b) ∈ S := by
  let K : Matrix (Fin n) (Fin n) (A × B) := .of fun a b => (L a b, L' a b)
  convert aeval_mem (L := K) h P a b using 1
  exact Prod.ext (congrFun₂ (aeval_algHom_apply (AlgHom.fst ℂ A B).mapMatrix K P) a b)
    (congrFun₂ (aeval_algHom_apply (AlgHom.snd ℂ A B).mapMatrix K P) a b)

end Pairs

def FunctionProjector (μ : Bool → Fin n → ℂ) (k : ℕ) : Module.End ℂ (Weights n) :=
  projector (leftFunDerivation false) (μ false) (k + 2 * n ^ 2) * projector (leftFunDerivation true) (μ true) (k + 2 * n ^ 2)

lemma Q_pair {S : Subalgebra ℂ (FormOperator n × Module.End ℂ (Weights n))} (h : ∀ e i j, (leftFormDerivation e i j, leftFunDerivation e i j) ∈ S)
    (μ k) : (Q μ k, FunctionProjector μ k) ∈ S := S.mul_mem (projector_pair (h false) _ _) (projector_pair (h true) _ _)

theorem HasCharacter.fixed {μ} {f : Weights n} (h : HasCharacter μ f) {k}
    (r : ∀ e, NonResonant (μ e) (k + 2 * n ^ 2)) : FunctionProjector μ k f = f :=
  (congrArg _ ((h true).projector (r true))).trans ((h false).projector (r false))

def leftVectorField (i j : Fin n) (x : Point n) : Point n := (leftField i j x.1, fun a => if a = i then x.2.1 j else 0, 0)

lemma L_apply (i j : Fin n) (W : Forms n) {x} (hx : x ∈ dom n) : (weyl e).L i j W x =
    wirtingerDeriv e W x (leftVectorField i j x) + wedge (idx e (.inl j)) (contract (idx e (.inl i)) (W x)) := by
  simp only [Weyl.L, Weyl.T, LinearMap.add_apply, Forms.add_apply, LinearMap.sum_apply, Forms.sum_apply,
    weyl_part_apply e _ _ W hx, clifford_part_apply, ← wirtinger_sum_right, ← wirtinger_add_right]
  congr 2
  ext <;> simp [leftVectorField, leftField, unit, coord, Prod.fst_sum, Prod.snd_sum, ite_and, eq_comm (a := i)]

def toForm : Weights n →ₗ[ℂ] Forms n where
  toFun f := .of (fun x => f x.1 • exteriorUnit) fun x hx =>
    (ContDiffAt.comp (g := f) x (f.smooth hx.2) contDiffAt_fst).smul contDiffAt_const
  map_add' f f' := Forms.ext fun x hx => by
    refine (Forms.of_apply hx).trans (.trans ?_ (congrArg₂ (· + ·) (Forms.of_apply hx) (Forms.of_apply hx)).symm)
    exact add_smul ..
  map_smul' c f := Forms.ext fun x hx => by
    refine (Forms.of_apply hx).trans (.trans ?_ (congrArg (c • ·) (Forms.of_apply hx)).symm)
    exact mul_smul ..

@[simp] lemma toForm_apply (f : Weights n) {x} (hx : x ∈ dom n) : toForm f x = f x.1 • exteriorUnit :=
  Set.indicator_of_mem hx fun x => f x.1 • exteriorUnit

lemma wirtinger_toForm (f : Weights n) {x} (hx : x ∈ dom n) (v : Point n) :
    wirtingerDeriv e (toForm f) x v = wirtingerDeriv e f x.1 v.1 • exteriorUnit := by
  have d := (f.diff hx.2).smul_const (exteriorUnit : ExteriorFockSpace (Idx n))
  rw [wirtinger_congr_dom (fun _ h => toForm_apply f h) hx,
    wirtinger_eq_of_eq_on_line (F := fun x : Point n => f x.1 • exteriorUnit) (w := v.1) (d.comp x differentiableAt_fst) d (fun _ => rfl),
    wirtingerDeriv_smul (f.diff hx.2) (differentiableAt_const _)]
  simp

theorem HasCharacter.eigen {μ} {f : Weights n} (h : HasCharacter μ f) : toForm f ∈ eigen μ := by
  let S : Subalgebra ℂ (FormOperator n × Module.End ℂ (Weights n)) :=
    { carrier := {B | ∀ f, B.1 (toForm f) = toForm (B.2 f)}
      mul_mem' := fun a b f => (congrArg _ (b f)).trans (a _)
      add_mem' := fun a b f => by simp [a f, b f]
      algebraMap_mem' := fun c f => by simp }
  refine mem_eigen.2 fun e => ?_
  have l := traceless_pair (S := S) (L := (weyl e).L) (L' := leftDer e) fun i j f => Forms.ext fun x hx => by
    simp [L_apply e i j _ hx, wirtinger_toForm e f hx, hx, leftDer_apply hx.2, leftVectorField]
  have r := traceless_pair (S := S) (L := (weyl e).E) (L' := leftDer e) fun i j f => by
    have a : (weyl e).dσ j (toForm f) = 0 := Forms.ext fun x hx => by
      have : (frameAt x (unit (.α j))).1 = 0 := by ext; simp [frameAt, unit]
      simp [weyl_dσ, wd_apply hx, wirtinger_toForm e f hx, this]
    have b : (weyl e).ισ j (toForm f) = 0 := Forms.ext fun x hx => by simp [Weyl.ισ, weyl, hx]
    refine Forms.ext fun x hx => ?_
    have : (frameAt x (unit (.g i j))).1 = leftField i j x.1 := by
      ext; simp [frameAt, unit, leftField, ite_and, eq_comm (a := i)]
    simp [Weyl.E, a, b, weyl_T, wd_apply hx, wirtinger_toForm e f hx, this, hx, leftDer_apply hx.2]
  have p : HasParameters (leftFormDerivation e) (μ e) (toForm f) := fun c =>
    (capAt_pair l c f).trans ((congrArg toForm (h e c)).trans (map_smul ..))
  exact ((weyl e).aeval_iff _ (toForm f)).1 fun a b =>
    ((aeval_pair r _ a b f).trans (aeval_pair l _ a b f).symm).trans (p.aeval (weyl e).hasGLCommutators_traceless a b)

def respecting (Φ : Point n → Point n) (A : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)) : Subalgebra ℂ (FormOperator n) where
  carrier := {B | ∀ W V : Forms n, (∀ x ∈ dom n, V x = A (W (Φ x))) → ∀ x ∈ dom n, B V x = A (B W (Φ x))}
  mul_mem' a b W V h := a _ _ (b W V h)
  add_mem' a b W V h x hx := by simp [a W V h x hx, b W V h x hx]
  algebraMap_mem' c W V h x hx := by simp [h x hx]

theorem leftFormDerivation_mem_respecting {Φ : Point n → Point n} {A : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)} (l : IsLinearMap ℂ Φ)
    (m : ∀ x ∈ dom n, Φ x ∈ dom n) (v : ∀ i j x, Φ (leftVectorField i j x) = leftVectorField i j (Φ x))
    (c : ∀ i j w, A (wedge (idx e (.inl j)) (contract (idx e (.inl i)) w)) =
      wedge (idx e (.inl j)) (contract (idx e (.inl i)) (A w))) (i j) : leftFormDerivation e i j ∈ respecting Φ A := by
  refine traceless_mem (S := respecting Φ A) (L := (weyl e).L) (fun i j W V h x hx => ?_) i j
  have d := W.smooth.diff (m x hx)
  have d' := d.comp x ((l.mk' Φ).toContinuousLinearMap.restrictScalars ℝ).differentiableAt
  rw [L_apply e i j _ hx, L_apply e i j _ (m x hx), map_add, c, ← h x hx, wirtinger_congr_dom h hx,
    wirtinger_clm_comp A (F := fun x => W (Φ x)) d', ← v]
  congr 2
  exact wirtinger_eq_of_eq_on_line (F := fun x => W (Φ x)) d' d (fun t => by rw [l.map_add, l.map_smul]) e

def diag (t : Idx n → ℂ) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) := .pi fun s => (∏ a ∈ s, t a) • .proj s

lemma diag_apply (t : Idx n → ℂ) (w s) : diag t w s = (∏ a ∈ s, t a) * w s := rfl

lemma diag_wedge (t : Idx n → ℂ) (a w) : diag t (wedge a w) = t a • wedge a (diag t w) := by
  ext s
  by_cases h : a ∈ s <;> simp [diag_apply, ExteriorFockSpace.wedge_apply, h]
  rw [← mul_prod_erase s t h]; ring

lemma contract_diag (t : Idx n → ℂ) (a w) : contract a (diag t w) = t a • diag t (contract a w) := by
  ext s
  by_cases h : a ∈ s <;> simp [diag_apply, ExteriorFockSpace.contract_apply, h]
  ring

lemma ne_zero_of_phase {c d u : ℂ} (a : ‖u‖ = 1) (b : c * d = u ^ 2) : c ≠ 0 ∧ d ≠ 0 :=
  mul_ne_zero_iff.1 (b ▸ pow_ne_zero 2 (norm_ne_zero_iff.1 (a ▸ one_ne_zero)))

lemma rescale_mem {c d : ℂ} (h : c ≠ 0) {x : Point n} : rescale c d x ∈ dom n ↔ x ∈ dom n := by
  simp [dom, rescale, detAt, h]

def ιE : FormOperator n := ∑ i, (weyl e).p i * (weyl e).ι (.inl i) - ∑ k, (weyl e).z (.α k) * (weyl e).ι (.inr k)

lemma ιE_apply (W : Forms n) (x) : ιE e W x = ∑ a, tw e (euler x a) • contract (idx e a) (W x) := by
  simp [ιE, weyl, Weyl.p, coord, euler, sub_eq_add_neg]

lemma isLeafForm_iff {W : Forms n} : IsLeafForm W ↔ (∀ e, ιE e W = 0) ∧ ∀ c d u : ℂ, ‖u‖ = 1 → c * d = u ^ 2 →
    ∀ x ∈ dom n, W x = diag (factorOf c d u) (W (rescale c d x)) := by
  constructor
  · refine fun h => ⟨fun e => Forms.ext fun x _ => ?_, fun c d u a b x _ => funext fun s => (h.invariant c d u a b x s).symm⟩
    rw [ιE_apply]
    cases e
    exacts [h.hol x, h.anti x]
  refine fun ⟨z, h⟩ => ⟨fun c d u a b x s => ?_, fun x => (ιE_apply false W x).symm.trans (by simp [z]),
    fun x => (ιE_apply true W x).symm.trans (by simp [z])⟩
  by_cases hx : x ∈ dom n
  · exact (congrFun (h c d u a b x hx) s).symm
  have := (ne_zero_of_phase a b).1
  simp [W.apply_of_notMem hx, W.apply_of_notMem (mt (rescale_mem this).1 hx)]

variable (n) in
def leafForms (k : ℕ) : Submodule ℂ (Forms n) where
  carrier := {W | IsLeafForm W ∧ ∀ x, HasDegree k (W x)}
  zero_mem' := ⟨isLeafForm_iff.2 (by simp), fun _ _ _ => rfl⟩
  add_mem' {W V} a b := by
    obtain ⟨p, q⟩ := isLeafForm_iff.1 a.1
    obtain ⟨r, t⟩ := isLeafForm_iff.1 b.1
    exact ⟨isLeafForm_iff.2 ⟨by simp [p, r], fun c d u h k x hx => by simp [← q c d u h k x hx, ← t c d u h k x hx]⟩,
      fun x s h => by simp [a.2 x s h, b.2 x s h]⟩
  smul_mem' z W a := by
    obtain ⟨p, q⟩ := isLeafForm_iff.1 a.1
    exact ⟨isLeafForm_iff.2 ⟨by simp [p], fun c d u h k x hx => by simp [← q c d u h k x hx]⟩,
      fun x s h => by simp [a.2 x s h]⟩

theorem isLeafForm_leftFormDerivation {W : Forms n} (h : IsLeafForm W) (i j) : IsLeafForm (leftFormDerivation e i j W) := by
  rw [isLeafForm_iff] at h ⊢
  refine ⟨fun e' => ?_, fun c d u a b => ?_⟩
  · have : Commute (ιE e') (leftFormDerivation e i j) := commute_traceless (fun i j => (commutator_eq_zero_iff_commute.1 (by
      obtain rfl | ne := eq_or_ne e e'
      · simp [ιE, bracket_sub, commutator_sum_right, bracket_mul₃, sum_add_distrib]
      · simp [ιE, bracket_sub, commutator_sum_right, bracket_mul₃, (central_L ne i j).z, (central_L ne i j).ι])).symm) i j
    rw [← Module.End.mul_apply, this.eq, Module.End.mul_apply, h.1, map_zero]
  have := (ne_zero_of_phase a b).1
  refine leftFormDerivation_mem_respecting e ⟨fun x y => by simp [rescale], fun t x => by simp [rescale, smul_comm t]⟩
    (fun _ => (rescale_mem this).2) (fun i j x => by ext <;> simp [rescale, leftVectorField]) (fun i j w => ?_) i j W W
    (h.2 c d u a b)
  rw [diag_wedge, contract_diag, map_smul]
  cases e <;> rfl

lemma hasDegree_wedge_contract {k} {w : ExteriorFockSpace (Idx n)} (h : HasDegree k w) (a b) :
    HasDegree k (wedge a (contract b w)) := by
  intro s ne
  rw [ExteriorFockSpace.wedge_apply, ExteriorFockSpace.contract_apply]
  split_ifs with p q
  · simp
  · rw [h _ (by rwa [card_insert_of_notMem q, card_erase_add_one p])]; simp
  · rfl

theorem hasDegree_leftFormDerivation {W : Forms n} {k} (h : ∀ x, HasDegree k (W x)) (i j x) : HasDegree k (leftFormDerivation e i j W x) := by
  intro s ne
  by_cases hx : x ∈ dom n
  swap
  · simp [Forms.apply_of_notMem _ hx]
  have z (i j : Fin n) : (weyl e).L i j W x s = 0 := by
    have c (v) : wirtingerDeriv e (fun x => W x s) x v = wirtingerDeriv e W x v s := wirtinger_clm_comp (.proj s) (W.smooth.diff hx) e v
    simp [L_apply e i j W hx, ← c, h _ s ne, hasDegree_wedge_contract (h x) _ _ s ne]
  by_cases q : i = j <;> simp [leftFormDerivation, traceless_apply, q, z]

theorem Q_leaf (μ k d) : Q μ k ∈ keeper (FormOperator n) (leafForms n d) :=
  Q_mem_of (S := keeper (FormOperator n) (leafForms n d)) (fun e i j _ h => ⟨isLeafForm_leftFormDerivation e h.1 i j, hasDegree_leftFormDerivation e h.2 i j⟩) μ k

lemma commute_left {B : FormOperator n} (h : ∀ k l, k ≠ l → Commute B ((weyl e).L k l)) (k l) : Commute B (leftFormDerivation e k l) := by
  obtain rfl | ne := eq_or_ne k l
  swap
  · simpa [leftFormDerivation, traceless_apply, ne] using h k l ne
  have z : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  have t : leftFormDerivation e k k = (n : ℂ)⁻¹ • ∑ l, ((weyl e).L k k - (weyl e).L l l) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub,
      inv_smul_smul₀ z, leftFormDerivation, traceless_apply, ite_eq_left rfl]
  rw [t]
  refine (Commute.sum_right _ _ _ fun l _ => ?_).smul_right _
  obtain rfl | ne := eq_or_ne k l
  · simp
  have := (weyl e).L_L l k k l
  simp only [ite_true] at this
  rw [← this]
  exact ((h l k ne.symm).mul_right (h k l ne)).sub_right ((h k l ne).mul_right (h l k ne.symm))

lemma yAt_of {x : Point n} (hx : x ∈ dom n) {π : Fin n → ℂ} (h : Matrix.of x.1 *ᵥ π = x.2.1) :
    yAt x = x.2.2 ⬝ᵥ π := by
  have : yAt x = (x.2.2 ᵥ* (Matrix.of x.1)⁻¹) ⬝ᵥ x.2.1 := by simp [yAt_eq, βC_apply, dotProduct]
  rw [this, ← Matrix.dotProduct_mulVec, ← h, Matrix.mulVec_mulVec, inv_mul hx, Matrix.one_mulVec]

lemma exists_period {x : Point n} (hx : x ∈ dom n) : ∃ π, Matrix.of x.1 *ᵥ π = x.2.1 :=
  ⟨(Matrix.of x.1)⁻¹ *ᵥ x.2.1, by rw [Matrix.mulVec_mulVec, Newton.mul_inv hx, Matrix.one_mulVec]⟩

theorem commute_base {h : Coef n} (b : ∀ x y, detAt x = detAt y → yAt x = yAt y → h x = h y) (i j) :
    Commute (mul h) (leftFormDerivation e i j) := by
  refine commute_left e (fun i j ne => FormOperator.ext fun W x hx => ?_) i j
  have z : wirtingerDeriv e h x (leftVectorField i j x) = 0 := by
    rw [wirtinger_of_affine_on_line (u := 0) (h.smooth.diff hx) fun t => ?_]
    · simp
    have d := Matrix.det_transvection_of_ne i j ne t
    have g : Matrix.of (x + t • leftVectorField i j x).1 = Matrix.transvection i j t * .of x.1 := by
      ext a l
      rw [Matrix.transvection, Matrix.add_mul, Matrix.one_mul]
      simp [leftVectorField, leftField, Matrix.mul_apply, Matrix.single_apply, ite_and, eq_comm (a := i)]
    have p : (x + t • leftVectorField i j x).2.1 = Matrix.transvection i j t *ᵥ x.2.1 := by
      ext a
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec]
      simp [leftVectorField, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_and, eq_comm (a := i)]
    have y (x : Point n) : yAt x = x.2.2 ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ x.2.1 := by
      rw [Matrix.dotProduct_mulVec]; simp [yAt_eq, βC_apply, dotProduct]
    rw [smul_zero, add_zero]
    refine b _ _ (by rw [detAt, g, Matrix.det_mul, d, one_mul, detAt]) ?_
    rw [y, y, g, p, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _ (by simp [d])]
    simp [leftVectorField]
  have : wirtingerDeriv e (mul h W) x (leftVectorField i j x) = _ := wirtingerDeriv_smul (h.smooth.diff hx) (W.smooth.diff hx) e _
  simp [L_apply e i j _ hx, this, z]

def dy : FormOperator n := ∑ i, ((weyl e).β i * (weyl e).ψ (.inl i) + (weyl e).p i * (weyl e).e i)

lemma dyWedgeOperator_eq : (dyWedgeOperator e : FormOperator n) = mul (detCoef.bar e) * dy e := FormOperator.ext fun W x _ => by
  simp only [dy, weyl_β]
  simp [dyWedgeOperator, wedgeOp, Weyl.e, Weyl.p, weyl, coord, smul_sum, smul_smul, sum_add_distrib, mul_sum, Finset.sum_smul]
  rw [sum_comm]
  simp [mul_comm]

theorem commute_eqn {b c : ℂ} {B : FormOperator n} (h : IsEqn b c B) (i j) : Commute B (leftFormDerivation e i j) := by
  cases h with
  | det e' => exact commute_base e (fun x y d _ => by simp [d]) i j
  | y e' => exact commute_base e (fun x y d z => by simp [d, z]) i j
  | dy e' =>
    rw [dyWedgeOperator_eq]
    refine (commute_base e (fun x y d _ => by simp [d]) i j).mul_left
      (commute_traceless (fun i j => (commutator_eq_zero_iff_commute.1 ?_).symm) i j)
    obtain rfl | ne := eq_or_ne e e'
    · have g (k a) : br ((weyl e).L i j) ((weyl e).γ k a) = -if j = a then (weyl e).γ k i else 0 := by
        simp [Weyl.commutator_gamma, mul_assoc, ← mul_sum, Weyl.gγ]
      have β (a) : br ((weyl e).L i j) ((weyl e).β a) = -if j = a then (weyl e).β i else 0 := by
        simp [Weyl.β, commutator_sum_right, bracket_mul₃, g]
      have ε (a) : br ((weyl e).L i j) ((weyl e).e a) = -if j = a then (weyl e).e i else 0 := by
        simp [Weyl.e, commutator_sum_right, bracket_mul₃, g]
      simp [dy, commutator_sum_right, bracket_add₄, bracket_mul₃, β, ε, sum_add_distrib]
    · have c := central_L ne i j
      simp [dy, Weyl.β, Weyl.e, commutator_sum_right, bracket_add₄, bracket_mul₃, Weyl.commutator_gamma, c.z, c.ψ]

theorem leftFormDerivation_mem_keeper (b c : ℂ) (i j) : leftFormDerivation e i j ∈ keeper (FormOperator n) (ideal n b c) := by
  refine (Submodule.span_le (p := (ideal n b c).comap (leftFormDerivation e i j))).2 ?_
  rintro _ ⟨B, V, h, rfl⟩
  exact Submodule.subset_span ⟨B, leftFormDerivation e i j V, h, (LinearMap.congr_fun (commute_eqn e h i j) V).symm⟩

end FormsAsCovers.Infinity.Capelli
