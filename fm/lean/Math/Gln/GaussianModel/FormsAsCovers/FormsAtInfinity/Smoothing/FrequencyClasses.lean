import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.FlatTranslation

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix
open scoped ContDiff

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {ι : Type}

def naturalVectorField (l : ℝ) (ξ : Point n) : SmoothVectorField n := ⟨fun x => natAt l x ξ, smooth_natAt l ξ⟩
def tameVectorField (l : ℝ) (ξ : Point n) : SmoothVectorField n := ⟨fun x => tameAt l x ξ, smooth_tameAt l ξ⟩

@[simp] lemma naturalVectorField_apply (l) (ξ x : Point n) : naturalVectorField l ξ x = natAt l x ξ := rfl
@[simp] lemma tameVectorField_apply (l) (ξ x : Point n) : tameVectorField l ξ x = tameAt l x ξ := rfl

def per (o : Bool) (l : ℝ) (x : Point n) : Flat n →ₗ[ℂ] Flat n where
  toFun c := Sum.elim ((if o then (l : ℂ) else (l : ℂ)⁻¹) • of (mat o x) *ᵥ (c ∘ .inl)) ((if o then (l : ℂ)⁻¹ else l) • c ∘ .inr)
  map_add' _ _ := by ext (_ | _) <;> simp only [Pi.add_comp, mulVec_add, smul_add] <;> rfl
  map_smul' c _ := by ext (_ | _) <;> simp only [Pi.smul_comp, mulVec_smul, smul_comm _ c] <;> rfl

lemma per_false (l) (x : Point n) (c) : per false l x c = Sum.elim ((l : ℂ)⁻¹ • gm x *ᵥ (c ∘ .inl)) ((l : ℂ) • c ∘ .inr) := rfl

lemma per_true (l) (x : Point n) (c) : per true l x c = Sum.elim ((l : ℂ) • (c ∘ .inl) ᵥ* (gm x)⁻¹) ((l : ℂ)⁻¹ • c ∘ .inr) := by
  rw [← mulVec_transpose]; rfl

def periodCoef (o : Bool) (l : ℝ) (c : Flat n) (a : Period n) : Coef n := .of (per o l · c a) fun x hx => by
  cases a; swap
  · exact contDiffAt_const (c := per o l x c (.inr _))
  change ContDiffAt ℝ ∞ (fun x => (if o then (l : ℂ) else (l : ℂ)⁻¹) * ∑ k, mat o x _ k * c (.inl k)) x
  refine contDiffAt_const.mul (.sum fun k _ => .mul ?_ contDiffAt_const)
  cases o; exacts [(gC _ k).smooth x hx, (invEntryCoef k _).smooth x hx]

@[simp] lemma periodCoef_apply (o l c a) (x : Point n) : periodCoef o l c a x = per o l x c a := rfl

def cl (o e : Bool) (a : Period n) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) := if o then wedge (idx e a) else contract (idx e a)

def clOp (o e : Bool) (h : Period n → Coef n) : FormOperator n := ∑ a, mul ((h a).bar e) * cliff (cl o e a)

def clAt (o e : Bool) (w : ExteriorFockSpace (Idx n)) (h : Flat n) : ExteriorFockSpace (Idx n) := ∑ a, tw e (h a) • cl o e a w

lemma clOp_apply (o e h) (W : Forms n) (x) : clOp o e h W x = clAt o e (W x) (h · x) := by
  simp [clOp, clAt, -Fintype.sum_sum_type]

lemma clAt_add (o e w) (h k : Flat n) : clAt o e w (h + k) = clAt o e w h + clAt o e w k := by
  simp only [clAt, Pi.add_apply, map_add, add_smul, sum_add_distrib]

lemma clAt_smul (o e w) (c : ℂ) (h : Flat n) : clAt o e w (c • h) = tw e c • clAt o e w h := by
  simp only [clAt, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, smul_sum]

def rot (e : Bool) (E : Mat n) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) :=
  ∑ i, ∑ j, tw e (E i j) • (wedge (idx e (.inl j)) * contract (idx e (.inl i)))

@[simp] lemma rot_zero (e) : rot e (0 : Mat n) = 0 := by ext1; simp [rot]
lemma rot_add (e) (E F : Mat n) : rot e (E + F) = rot e E + rot e F := by ext1; simp [rot, add_smul, sum_add_distrib]
lemma rot_smul (e) (c : ℂ) (E : Mat n) : rot e (c • E) = tw e c • rot e E := by simp [rot, mul_smul, smul_sum]

def lie (e : Bool) (l : ℝ) (ξ : Point n) : FormOperator n := wd e (tameVectorField l ξ) + cliff (rot e (gm ξ))

variable [Small ι] {a t j k l : ℤ} {W V : ι → Forms n} {A B : ι → FormOperator n}

def IsTranslationIndependentSymbol.coef {h : ι → Point n → ℂ} (s : IsTranslationIndependentSymbol h) (i : ι) : Coef n := .of (h i) (s.smooth i)

@[simp] lemma IsTranslationIndependentSymbol.coef_apply {h : ι → Point n → ℂ} (s : IsTranslationIndependentSymbol h) (i x) : s.coef i x = h i x := rfl

lemma Sym.plain {F : Pt ι n → ℂ} (f : Sym F) : IsTranslationIndependentSymbol fun i x => F (i, x, 0) := by
  have s {F : Pt ι n → ℂ} (f : Sym F) : IsSmoothFamily₂ fun z : Pt ι n => F (z.1, z.2.1, 0) := fun z h =>
    (f.sm (z.1, z.2.1, 0) h).comp (f := fun y : Point n × Flat n => (y.1, (0 : Flat n))) z.2 (by fun_prop)
  intro k
  induction k generalizing F with
  | zero => exact ⟨s f, fun H => (f.bdd H).imp fun _ c z w => c _ ⟨w.1, le_trans (by simp) w.2⟩⟩
  | succ k h => exact ⟨h f, fun e c => (h (f.der e (c.1, c.2.1, 0))).congr fun z m =>
      wirtinger_eq_of_eq_on_line ((s f).diff m) (f.sm.diff (z := (z.1, z.2.1, 0)) m) (fun _ => by simp [field]) e⟩

inductive Basic (a : ℤ) : ℤ → (ι → FormOperator n) → Prop
  | sym (h : ι → Coef n) : IsTranslationIndependentSymbol (fun i => h i) → Basic a 0 fun i => mul (h i)
  | cliff (o e : Bool) (c : Flat n) : Basic a 0 fun i => clOp o e (periodCoef o (lam i) c)
  | rough (e : Bool) (ξ : Point n) : Basic a (-a) fun i => wd e (naturalVectorField (lam i) ξ)

inductive Gen (a t : ℤ) : ℤ → (ι → FormOperator n) → Prop
  | basic {k : ℤ} {B : ι → FormOperator n} : Basic a k B → Gen a t k B
  | tame (e : Bool) (ξ : Point n) : Gen a t (-t) fun i => lie e (lam i) ξ

inductive Word (a t : ℤ) : ℤ → (ι → FormOperator n) → Prop
  | one : Word a t 0 1
  | snoc {k l : ℤ} {A B : ι → FormOperator n} : Word a t k A → Gen a t l B → Word a t (l + k) (A * B)

def cls (a t j : ℤ) : Submodule ℂ (ι → Forms n) where
  carrier := {W | ∀ k B, Word a t k B → Bdd fun z : Pt ι n => pw (-(j + k)) z.1 * B z.1 (W z.1) z.2.1 ∅}
  zero_mem' _ _ _ := (Sym.const 0).bdd.congr (by simp)
  add_mem' w v k B b := ((w k B b).add (v k B b)).congr (by simp [mul_add])
  smul_mem' c _ w k B b := ((Sym.const c).bdd.mul (w k B b)).congr (by simp [mul_left_comm])

lemma cls_bdd (w : W ∈ cls a t j) : Bdd fun z : Pt ι n => pw (-j) z.1 * W z.1 z.2.1 ∅ := by simpa using w _ _ .one

lemma Gen.cls (g : Gen a t l B) (w : W ∈ cls a t j) : (fun i => B i (W i)) ∈ cls a t (j + l) :=
  fun k _ b => add_assoc j l k ▸ w _ _ (b.snoc g)

lemma cls_coind (P : ℤ → (ι → Forms n) → Prop) (step : ∀ j W l B, P j W → Gen a t l B → P (j + l) fun i => B i (W i))
    (bdd : ∀ j W, P j W → Bdd fun z : Pt ι n => pw (-j) z.1 * W z.1 z.2.1 ∅) (p : P j W) : W ∈ cls a t j := by
  intro k B b
  induction b generalizing j W with
  | one => simpa using bdd j W p
  | snoc _ g h => rw [← add_assoc]; exact h (step _ _ _ _ p g)

lemma cls_mono (w : W ∈ cls a t j) (h : k ≤ j := by omega) : W ∈ cls a t k := fun l B b =>
  ((symbol_scalePow (sub_nonneg.2 h)).bdd.mul (w l B b)).congr fun _ _ => by rw [← mul_assoc, ← scalePow_add]; congr 2; ring

lemma pw_smul_mem_cls (w : W ∈ cls a t j) (k) : (fun i => pw k i • W i) ∈ cls a t (j + k) := fun l B b =>
  (w l B b).congr fun _ _ => by
    simp only [map_smul, Forms.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← scalePow_add]; congr 2; ring

lemma cls_le {a' t'} (w : W ∈ cls a t j) (h : a ≤ a') (s : t ≤ t') : W ∈ cls a' t' j := by
  refine cls_coind (fun j W => W ∈ cls a t j) ?_ (fun _ _ => cls_bdd) w
  rintro j W l B w ((⟨h, s⟩ | ⟨o, e, c⟩ | ⟨e, ξ⟩) | ⟨e, ξ⟩)
  exacts [(Gen.basic (.sym h s)).cls w, (Gen.basic (.cliff o e c)).cls w, cls_mono ((Gen.basic (.rough e ξ)).cls w),
    cls_mono ((Gen.tame e ξ).cls w)]

def gains (a t k : ℤ) : Submodule ℂ (ι → FormOperator n) where
  carrier := {B | ∀ j, ∀ W ∈ cls a t j, (fun i => B i (W i)) ∈ cls a t (j + k)}
  zero_mem' _ _ _ := zero_mem (cls _ _ _)
  add_mem' b c j W w := add_mem (b j W w) (c j W w)
  smul_mem' c _ b j W w := Submodule.smul_mem _ c (b j W w)

lemma Gen.gains (g : Gen a t l B) : B ∈ gains a t l := fun _ _ => g.cls
lemma gains_mono (b : B ∈ gains a t k) (h : l ≤ k := by omega) : B ∈ gains a t l := fun j W w => cls_mono (b j W w)
lemma gains_one : (1 : ι → FormOperator n) ∈ gains a t 0 := fun _ _ w => cls_mono w

lemma gains_mul (p : A ∈ gains a t k) (q : B ∈ gains a t l) : A * B ∈ gains a t (k + l) :=
  fun j W w => cls_mono (p _ _ (q j W w))

lemma pw_smul_mem_gains (q : B ∈ gains a t l) (k) : (fun i => pw k i • B i) ∈ gains a t (k + l) :=
  fun j W w => cls_mono (pw_smul_mem_cls (q j W w) k)

inductive IsNat (a : ℤ) : ℤ → (ι → FormOperator n) → Prop
  | basic {k : ℤ} {B : ι → FormOperator n} : Basic a k B → IsNat a k B
  | zero {k : ℤ} : IsNat a k 0
  | add {k : ℤ} {A B : ι → FormOperator n} : IsNat a k A → IsNat a k B → IsNat a k (A + B)
  | mul {k l m : ℤ} {A B : ι → FormOperator n} : IsNat a k A → IsNat a l B → m = k + l → IsNat a m (A * B)

lemma IsNat.gains (b : IsNat a k B) : B ∈ gains a t k := by
  induction b with
  | basic b => exact (Gen.basic b).gains
  | zero => exact zero_mem _
  | add _ _ p q => exact add_mem p q
  | mul _ _ e p q => exact e ▸ gains_mul p q

structure Linear (P : (ι → FormOperator n) → Prop) : Prop where
  zero : P 0
  add {A B : ι → FormOperator n} : P A → P B → P (A + B)
  mul {B : ι → FormOperator n} (h : ι → Coef n) : IsTranslationIndependentSymbol (fun i => h i) → P B → P ((fun i => mul (h i)) * B)

lemma linear_nat : Linear (IsNat (ι := ι) (n := n) a k) := ⟨.zero, .add, fun h s b => (IsNat.basic (.sym h s)).mul b (by simp)⟩

lemma linear_gains : Linear (· ∈ gains (ι := ι) (n := n) a t k) :=
  ⟨zero_mem _, add_mem, fun h s b => gains_mono (gains_mul (Gen.basic (.sym h s)).gains b)⟩

namespace Linear

variable {P : (ι → FormOperator n) → Prop} (p : Linear P)
include p

lemma neg (b : P B) : P (-B) := by
  convert p.mul (fun _ => -1) (Sym.const (-1)) b; ext1; exact FormOperator.ext (by simp)

lemma sub (a : P A) (b : P B) : P (A - B) := sub_eq_add_neg A B ▸ p.add a (p.neg b)

lemma sum {κ} [Fintype κ] {B : κ → ι → FormOperator n} (b : ∀ c, P (B c)) : P (∑ c, B c) :=
  sum_induction _ P (fun _ _ => p.add) p.zero fun c _ => b c

lemma span {U : Type} [AddCommGroup U] [Module ℂ U] {S : Set (Pt ι n → U)} {F} (f : Span S F) (e)
    (L : Forms n → Point n → U → ExteriorFockSpace (Idx n)) (a : ∀ W x u v, L W x (u + v) = L W x u + L W x v)
    (s : ∀ W x (c : ℂ) u, L W x (c • u) = tw e c • L W x u)
    (g : ∀ F ∈ S, ∃ B, P B ∧ ∀ i W, ∀ x ∈ dom n, B i W x = L W x (F (i, x, 0)))
    (b : ∀ i W, ∀ x ∈ dom n, B i W x = L W x (F (i, x, 0))) : P B := by
  suffices ∃ B, P B ∧ ∀ i W, ∀ x ∈ dom n, B i W x = L W x (F (i, x, 0)) by
    obtain ⟨A, q, k⟩ := this
    convert q; exact funext fun i => FormOperator.ext fun W x h => (b i W x h).trans (k i W x h).symm
  clear b
  induction f with
  | mem m => exact g _ m
  | zero => exact ⟨0, p.zero, fun _ W x _ => by simpa using (s W x 0 0).symm⟩
  | add _ _ f g =>
    obtain ⟨_, f, k⟩ := f; obtain ⟨_, g, l⟩ := g
    exact ⟨_, p.add f g, fun i W x h => by simp [a, k i W x h, l i W x h]⟩
  | smul c _ f => obtain ⟨_, f, k⟩ := f; exact ⟨_, p.mul (c.bar e).plain.coef (c.bar e).plain f, fun i W x h => by simp [s, k i W x h]⟩
  | congr _ c f => exact f.imp fun _ k => ⟨k.1, fun i W x h => by rw [c _ h, k.2 i W x h]⟩

lemma field {S : Set (Pt ι n → Point n)} {X : ι → SmoothVectorField n} (f : Span S fun z => X z.1 z.2.1) (e)
    (g : ∀ F ∈ S, ∃ Y : ι → SmoothVectorField n, (P fun i => wd e (Y i)) ∧ ∀ z, F z = Y z.1 z.2.1) : P fun i => wd e (X i) :=
  p.span f e (fun W => wirtingerDeriv e W) (fun _ _ => wirtinger_add_right e) (fun _ _ => wirtinger_smul_right e)
    (fun F m => let ⟨_, y, k⟩ := g F m; ⟨_, y, fun _ _ _ h => by rw [k, wd_apply h]⟩) fun _ _ _ h => wd_apply h ..

end Linear

lemma Span.isNat {X : ι → SmoothVectorField n} (f : Span (naturalFields ι n) fun z => X z.1 z.2.1) (e) : IsNat a (-a) fun i => wd e (X i) :=
  linear_nat.field f e fun _ ⟨ξ, k⟩ => ⟨_, .basic (.rough e ξ), fun _ => k ▸ rfl⟩

lemma Span.gains {X : ι → SmoothVectorField n} (f : Span (flats ι n) fun z => X z.1 z.2.1) (e) : (fun i => wd e (X i)) ∈ gains a t (-t) :=
  linear_gains.field f e fun _ ⟨w, s, k⟩ =>
    ⟨fun i => tameVectorField (lam i) (mk 0 w s), by simpa [lie] using (Gen.tame (ι := ι) (a := a) (t := t) e (mk 0 w s)).gains, fun _ => k ▸ rfl⟩

def IsNaturalVectorOrDifferential (ι) [Small ι] (o : Bool) (h : Period n → Coef n) : Prop := ∃ s t : Pt ι n → Fin n → ℂ, IsVectorSymbol s ∧ IsVectorSymbol t ∧
  ∀ z : Pt ι n, z.2.1 ∈ dom n → (h · z.2.1) = per o (lam z.1) z.2.1 (Sum.elim (s z) (t z))

lemma span_flat {U : Type} [AddCommGroup U] [Module ℂ U] {S : Set (Pt ι n → U)} {s t} (a : IsVectorSymbol s) (b : IsVectorSymbol t)
    (L : Pt ι n → Flat n →ₗ[ℂ] U) (g : ∀ c, Span S fun z => L z c) : Span S fun z => L z (Sum.elim (s z) (t z)) :=
  (Span.sum univ fun j : Period n => (g (Pi.single j 1)).smul (c := fun z => Sum.elim (s z) (t z) j) (j.rec a b)).congr
    fun z _ => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']

lemma IsNaturalVectorOrDifferential.isNat {o} {h : Period n → Coef n} (c : IsNaturalVectorOrDifferential ι o h) (e) : IsNat a 0 fun _ : ι => clOp o e h := by
  obtain ⟨s, t, p, q, k⟩ := c
  exact linear_nat.span ((span_flat (S := .range fun c (z : Pt ι n) => per o (lam z.1) z.2.1 c) p q _ fun c => .mem ⟨c, rfl⟩).congr k) e
    (fun W x => clAt o e (W x)) (fun _ _ => clAt_add _ _ _) (fun _ _ => clAt_smul _ _ _)
    (fun _ ⟨c, k⟩ => ⟨_, .basic (.cliff o e c), fun _ _ _ _ => k ▸ clOp_apply ..⟩) fun _ _ _ _ => clOp_apply ..

end FormsAsCovers.Infinity.Tail
