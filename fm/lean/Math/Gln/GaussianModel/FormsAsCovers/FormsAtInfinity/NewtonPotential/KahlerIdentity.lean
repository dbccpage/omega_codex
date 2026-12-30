import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SmoothKernels
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.InvariantDifferentials
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open MeasureTheory Finset

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

def isP : Idx n → ℕ := Sum.elim (Sum.elim 1 0) (Sum.elim 1 0)

@[simp] lemma isP_inl (e) (i : Fin n) : isP (idx e (.inl i)) = 1 := by cases e <;> rfl
@[simp] lemma isP_inr (e) (i : Fin n) : isP (idx e (.inr i)) = 0 := by cases e <;> rfl

def deep (n j : ℕ) : Submodule ℂ (ExteriorFockSpace (Idx n)) where
  carrier := {w | ∀ s, ∑ a ∈ s, isP a < j → w s = 0}
  zero_mem' _ _ := rfl
  add_mem' a b s h := by simp [a s h, b s h]
  smul_mem' c _ a s h := by simp [a s h]

def raises (n i : ℕ) : Submodule ℂ (FormOperator n) where
  carrier := {T | ∀ j (W : Forms n), (∀ x ∈ dom n, W x ∈ deep n j) → ∀ x ∈ dom n, T W x ∈ deep n (j + i)}
  zero_mem' _ _ _ _ _ := zero_mem _
  add_mem' a b j W w x hx := add_mem (a j W w x hx) (b j W w x hx)
  smul_mem' c _ a j W w x hx := Submodule.smul_mem _ c (a j W w x hx)

variable {A B A' B' : FormOperator n}

lemma raises_mul {i k} (a : A ∈ raises n i) (b : B ∈ raises n k) : A * B ∈ raises n (k + i) :=
  fun j W w => add_assoc j k i ▸ a _ _ (b j W w)

lemma raises_zero {i} (a : A ∈ raises n i) : A ∈ raises n 0 := fun j W w x hx s h => a j W w x hx s (by omega)
lemma one_raises : 1 ∈ raises n 0 := fun _ _ w => w
lemma mul_raises (h : Coef n) : mul h ∈ raises n 0 := fun _ _ w x hx => Submodule.smul_mem _ (h x) (w x hx)

lemma wd_raises (e X) : wd e X ∈ raises n 0 := fun j W w x hx s h => by
  rw [wd_apply hx]
  refine (wirtinger_clm_comp (.proj s) (W.smooth.diff hx) e _).symm.trans ?_
  exact (wirtinger_congr_dom (G := fun _ => 0) (fun y hy => w y hy s h) hx e _).trans (wirtingerDeriv_const _ _ _)

lemma conv_raises (k : Kernel n Ω) (R) : conv k R ∈ raises n 0 := fun j W w x hx s h => by
  rw [conv_apply k R W hx, eval_integral fun s => (conv_integrable k R W hx).eval s]
  simp [w _ ((shift_mem _ x).2 hx) s h]

lemma wedge_raises (a : Idx n) : cliff (wedge a) ∈ raises n (isP a) := fun j W w x hx s h => by
  rw [cliff_apply, ExteriorFockSpace.wedge_apply]
  split_ifs with m
  · rw [w x hx _ (by have := sum_erase_add s isP m; omega), mul_zero]
  · rfl

lemma contract_raises (e) (i : Fin n) : cliff (contract (idx e (.inr i))) ∈ raises n 0 := fun j W w x hx s h => by
  rw [cliff_apply, ExteriorFockSpace.contract_apply]
  split_ifs with m
  · rfl
  · rw [w x hx _ (by simpa [sum_insert m] using h), mul_zero]

lemma mul_bar_zero (e) : mul ((0 : Coef n).bar e) = 0 := (mul_congr (by simp)).trans (map_zero _)

lemma wedgeOp_raises (e) (a : Fin n → Coef n) : wedgeOp e (Sum.elim a 0) ∈ raises n 1 := sum_mem fun b _ => by
  rcases b with i | i
  · simpa using raises_mul (mul_raises _) (wedge_raises (idx e (.inl i)))
  · simp [mul_bar_zero]

lemma contractOp_raises (e) (a : Fin n → Coef n) : contractOp e (Sum.elim 0 a) ∈ raises n 0 := sum_mem fun b _ => by
  rcases b with i | i
  · simp [mul_bar_zero]
  · exact raises_mul (mul_raises _) (contract_raises e i)

lemma pow_of_raises (a : A ∈ raises n 1) : A ^ (2 * n + 1) = 0 := by
  have k (m) : A ^ m ∈ raises n m := by
    induction m with
    | zero => exact one_raises
    | succ m i => rw [pow_succ']; exact raises_mul a i
  refine FormOperator.ext fun W x hx => funext fun s => k _ 0 W (fun _ _ _ h => by omega) x hx s ?_
  have := sum_le_sum_of_subset (f := isP) (subset_univ s)
  have t : ∑ a : Idx n, isP a = n + n := by simp [isP]
  omega

def Near (A B : FormOperator n) : Prop := B ∈ raises n 0 ∧ A - B ∈ raises n 1

lemma Near.refl (b : B ∈ raises n 0) : Near B B := ⟨b, by simp⟩

lemma Near.add (a : Near A A') (b : Near B B') : Near (A + B) (A' + B') :=
  ⟨add_mem a.1 b.1, by rw [add_sub_add_comm]; exact add_mem a.2 b.2⟩

lemma Near.sub (a : Near A A') (b : Near B B') : Near (A - B) (A' - B') :=
  ⟨sub_mem a.1 b.1, by rw [sub_sub_sub_comm]; exact sub_mem a.2 b.2⟩

lemma Near.smul (a : Near A A') (c : ℂ) : Near (c • A) (c • A') :=
  ⟨Submodule.smul_mem _ c a.1, by rw [← smul_sub]; exact Submodule.smul_mem _ c a.2⟩

lemma Near.mul (a : Near A A') (b : Near B B') : Near (A * B) (A' * B') := ⟨raises_mul a.1 b.1, by
  convert add_mem (raises_mul a.2 (add_mem (raises_zero b.2) b.1)) (raises_mul (i := 0) (k := 1) a.1 b.2) using 1
  noncomm_ring⟩

def ddα (e : Bool) (X : Period n → SmoothVectorField n) : FormOperator n := ∑ k, cliff (wedge (idx e (.inr k))) * wd e (X (.inr k))

lemma near_differential (e) (X : Period n → SmoothVectorField n) : Near (dd e X) (ddα e X) :=
  ⟨sum_mem fun _ _ => raises_zero (raises_mul (wedge_raises _) (wd_raises _ _)), by
    rw [dd, Fintype.sum_sum_type, ddα, add_sub_cancel_right]
    exact sum_mem fun i _ => by simpa using raises_mul (wedge_raises (idx e (.inl i))) (wd_raises e _)⟩

def row (a k : Fin n) : Coef n := ∑ j, ellCoef a j * gC j k

def iota (e : Bool) (a : Fin n) : FormOperator n := contractOp e (Sum.elim 0 (row a))

def lefschetz : FormOperator n := ∑ a, iota false a * iota true a

lemma flatVectorField_inl (a : Fin n) (x : Point n) :
    flatVectorField (Pi.single (.inl a) 1) x = ∑ k, row a k x • slideVectorField (.inr k) x := by
  ext <;> simp [flatVectorField_apply, frameAt, gen, proj, row, slide, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma flatVectorField_inr (a : Fin n) (x : Point n) :
    flatVectorField (Pi.single (.inr a) 1) x = ∑ k, row a k x • constV (dir (.inr k)) x := by
  ext <;> simp [flatVectorField_apply, frameAt, gen, proj, row, dir, Pi.single_apply, Prod.fst_sum, Prod.snd_sum]

lemma row_eq (a k : Fin n) (x : Point n) : row a k x = (flatVectorField (Pi.single (.inr a) 1) x).2.2 k := by
  simp [flatVectorField_apply, frameAt, gen, proj, row, Pi.single_apply]

section
variable {X : Period n → SmoothVectorField n} (p : ∀ k, Parallel (X (.inr k))) (e : Bool)
include p

lemma commute_differential_flatDeriv (e' v) : Commute (ddα e X) (flatDeriv e' v) := .sum_left _ _ _ fun k _ =>
  .mul_left (wd_cliff _ _ _).symm ((p k).commute (parallel_flatVectorField v) e e')

lemma ddα_conv (G : Kernel n Ω) (R) : Commute (ddα e X) (conv G R) := .sum_left _ _ _ fun k _ =>
  .mul_left (commute_conv G R (cliff_mem_diffOps _) fun v => FormOperator.ext fun W x _ => by simp)
    (commute_conv G R (wd_mem_diffOps _ _) ((p k).move e))

lemma ac_ddα_iota {a : Fin n} {v : Flat n} (y : ∀ x, flatVectorField v x = ∑ k, row a k x • X (.inr k) x) (e') :
    ac (ddα e X) (iota e' a) = if e' = e then flatDeriv e v else 0 := by
  have z (k l) : mul (((row a l).bar e').der e (X (.inr k))) = 0 := (mul_congr fun x hx => by
    refine (wirtinger_tw (row a l) e e' _).trans ?_
    rw [wirtinger_of_affine_on_line (u := 0) ((row a l).smooth.diff hx) fun t => by
      rw [row_eq, row_eq, (((p k).along x).smul t).flatVectorField_add_of_along]; simp]
    simp).trans (map_zero _)
  have i : iota e' a = ∑ l, mul ((row a l).bar e') * cliff (contract (idx e' (.inr l))) := by
    simp [iota, contractOp, mul_bar_zero]
  simp only [ddα, i, ac_sum, ac_wd_mul, z, zero_mul, add_zero, ac_wedge_contract, idx_inj]
  split_ifs with c
  · rw [flatDeriv, wd_eq_sum e (row a) _ fun x _ => y x]; simp [c, apply_ite cliff]
  · simp [c]

end

theorem kahler (G : Kernel n Ω) (R : ℝ) {K : FormOperator n} (k : Near K (lefschetz * conv G R)) :
    Near (hat K) (-(conv G R * lap)) := by
  let C (a : Period n) := constV (dir a)
  obtain ⟨e₁, h₁⟩ : ∃ e₁ : FormOperator n, e₁ = ddα false C + ddα true slideVectorField := ⟨_, rfl⟩
  obtain ⟨e₂, h₂⟩ : ∃ e₂ : FormOperator n, e₂ = ddα true C - ddα false slideVectorField := ⟨_, rfl⟩
  have n₁ : Near d₁ e₁ := h₁ ▸ (near_differential false C).add (near_differential true slideVectorField)
  have n₂ : Near d₂ e₂ := h₂ ▸ (near_differential true C).sub (near_differential false slideVectorField)
  have pc : ∀ k, Parallel (C (.inr k)) := parallel_dir
  have c {B : FormOperator n} (h : ∀ X : Period n → SmoothVectorField n, (∀ k, Parallel (X (.inr k))) → ∀ e, Commute (ddα e X) B) (W) :
      B (e₁ W) = e₁ (B W) ∧ B (e₂ W) = e₂ (B W) := by
    rw [h₁, h₂]
    exact ⟨congr($(((h C pc _).add_left (h _ parallel_slide _)).eq.symm) W),
      congr($(((h C pc _).sub_left (h _ parallel_slide _)).eq.symm) W)⟩
  have g := c fun _ p e => ddα_conv p e G R
  have f (e' v) := c fun _ p e => commute_differential_flatDeriv p e e' v
  have a₁ (e a W) : e₁ (iota e a W) = flatDeriv e (Pi.single (if e then .inl a else .inr a) 1) W - iota e a (e₁ W) := by
    refine eq_sub_of_add_eq (LinearMap.congr_fun (f := ac e₁ (iota e a)) ?_ W)
    rw [h₁, ac_add_left, ac_ddα_iota pc _ (flatVectorField_inr a), ac_ddα_iota parallel_slide _ (flatVectorField_inl a)]
    cases e <;> simp
  have a₂ (e a W) : e₂ (iota e a W) = (if e then flatDeriv e (Pi.single (.inr a) 1) else -flatDeriv e (Pi.single (.inl a) 1)) W -
      iota e a (e₂ W) := by
    refine eq_sub_of_add_eq (LinearMap.congr_fun (f := ac e₂ (iota e a)) ?_ W)
    rw [h₂, ac_sub_left, ac_ddα_iota pc _ (flatVectorField_inr a), ac_ddα_iota parallel_slide _ (flatVectorField_inl a)]
    cases e <;> simp
  have l : Commute lap (conv G R) := .sum_left _ _ _ fun a _ => .mul_left
    (commute_conv G R (wd_mem_diffOps _ _) ((parallel_flatVectorField _).move _))
    (commute_conv G R (wd_mem_diffOps _ _) ((parallel_flatVectorField _).move _))
  unfold hat
  convert ((((n₁.mul n₂).mul k).sub ((n₁.mul k).mul n₂)).add ((n₂.mul k).mul n₁)).sub ((k.mul n₂).mul n₁) using 1
  rw [← l.eq]
  refine LinearMap.ext fun W => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, (g _).1, (g _).2, LinearMap.neg_apply]
  generalize conv G R W = V
  simp [lap, lefschetz, a₁, a₂, ← (f _ _ _).1, sum_add_distrib]
  abel

end FormsAsCovers.Infinity.Newton
