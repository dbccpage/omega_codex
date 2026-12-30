import Gln.GaussianModel.AllRanks.Ample.Order
import Gln.GaussianModel.AllRanks.Ample.SmoothCutoff
namespace Grand.Ample.Inner
open Limit
variable {ι B B' : Type} (R ε : ι → ℝ) (T : ι → Set B)

def Mild {J : ι → Type} [∀ i, Fintype (J i)] (m : ∀ i, J i → B → ℝ) (F : ι → B → ℝ) : Prop :=
  AuxOrderCondition R fun i M => ∀ x ∈ T i, |F i x| ≤ M ∧ ∃ c : J i → ℝ, (∀ j, |c j| ≤ M) ∧
    ∀ y ∈ T i, |F i y - F i x - ∑ j, c j * (m i j y - m i j x)| ≤ M * (∑ j, (m i j y - m i j x) ^ 2 + ε i)

def Bdd (f : ι → B → ℝ) : Prop := AuxOrderCondition R fun i M => ∀ x ∈ T i, |f i x| ≤ M

structure Alg where
  Mem : (ι → B → ℝ) → Prop
  ε_nonneg (i) : 0 ≤ ε i
  ε_le (i) : ε i ≤ 1
  zero : Mem fun _ _ => 0
  add {f g} : Mem f → Mem g → Mem fun i x => f i x + g i x
  bdd {f} : Mem f → Bdd R T f
  mild {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] {m : ∀ i, J i → B → ℝ} {F} : (Bounded R fun i => (Fintype.card (J i) : ℝ)) →
    (∀ s : ∀ i, J i, Mem fun i => m i (s i)) → Mild R ε T m F → Mem F

variable {R ε T} {f g F : ι → B → ℝ} {b : ι → ℝ}

theorem Bdd.add (h : Bdd R T f) (h' : Bdd R T g) : Bdd R T fun i x => f i x + g i x :=
  (h.and h').poly (fun M => M + M) fun _ _ _ h _ l x m => (abs_add_le _ _).trans ((add_le_add (h.1 x m) (h.2 x m)).trans l)

namespace Mild
variable {J : ι → Type} [∀ i, Fintype (J i)] {m : ∀ i, J i → B → ℝ}
theorem bdd (h : Mild R ε T m F) : Bdd R T F := h.mono fun _ _ _ h x m => (h x m).1

theorem comp (h : Mild R ε T m F) {T' : ι → Set B'} (φ : ι → B' → B) (H : ∀ i, ∀ x ∈ T' i, φ i x ∈ T i) :
    Mild R ε T' (fun i j x => m i j (φ i x)) fun i x => F i (φ i x) :=
  h.mono fun i _ _ h x m => (h _ (H i x m)).imp_right (.imp fun _ => .imp_right fun h y m => h _ (H i y m))
end Mild

theorem taylor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → ℝ} {D : Set V} (h : ∀ v ∈ D, ContDiffAt ℝ 2 Φ v) (hD : Convex ℝ D) {M : ℝ}
    (H : ∀ v ∈ D, ‖iteratedFDeriv ℝ 2 Φ v‖ ≤ M) {x y} (hx : x ∈ D) (hy : y ∈ D) : |Φ y - Φ x - fderiv ℝ Φ x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  refine (hD.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_fderiv_le' (fun v m => (h v m.1).differentiableAt two_ne_zero) (fun v hv => ?_)
    ⟨hx, by simp⟩ ⟨hy, mem_closedBall_iff_norm.2 le_rfl⟩
  refine (hD.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun v m => ((h v m).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) (fun v hv => ?_)
    hx hv.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hv.2) ((norm_nonneg _).trans (H x hx)))
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact H v hv

namespace Alg
variable {A : Alg R ε T}
namespace Mem
theorem add (h : A.Mem f) (h' : A.Mem g) : A.Mem fun i x => f i x + g i x := A.add h h'

theorem bdd (h : A.Mem f) : Bdd R T f := A.bdd h

theorem unary (h : A.Mem f) (H : AuxOrderCondition R fun i M => ∀ x ∈ T i, |F i x| ≤ M ∧ ∃ c, |c| ≤ M ∧
    ∀ y ∈ T i, |F i y - F i x - c * (f i y - f i x)| ≤ M * ((f i y - f i x) ^ 2 + ε i)) : A.Mem F :=
  A.mild (m := fun i (_ : Unit) => f i) (.const _) (fun _ => h) <| H.mono fun _ _ _ h x m =>
    let ⟨a, c, h⟩ := h x m; ⟨a, fun _ => c, by simpa using h⟩

theorem close (h : A.Mem f) (H : AuxOrderCondition R fun i M => ∀ x ∈ T i, |g i x - f i x| ≤ M * ε i) : A.Mem g := by
  refine h.unary ((H.and h.bdd).poly (fun M => M + M) fun i M m ⟨H, k⟩ M' l x hx => ⟨?_, 1, by simp; linarith, fun y hy => ?_⟩)
  · nlinarith [H x hx, k x hx, A.ε_le i, abs_sub_abs_le_abs_sub (g i x) (f i x)]
  · have := A.ε_nonneg i
    grw [← l, ← sq_nonneg, show g i y - g i x - 1 * (f i y - f i x) = (g i y - f i y) - (g i x - f i x) by ring, abs_sub, H x hx, H y hy]
    linarith

theorem congr (h : A.Mem f) (H : ∀ i, ∀ x ∈ T i, f i x = g i x) : A.Mem g :=
  h.close (.of_forall fun i M m x hx => by have := A.ε_nonneg i; rw [H i x hx, sub_self, abs_zero]; positivity)

theorem const (hb : Bounded R b) : A.Mem fun i _ => b i :=
  unary A.zero (.of_bounded hb.abs fun i M m l _ _ => ⟨l, 1, by simpa, fun _ _ => by have := A.ε_nonneg i; simp; positivity⟩)

theorem sq (h : A.Mem f) : A.Mem fun i x => f i x ^ 2 := by
  refine h.unary (h.bdd.poly (fun M => 2 * M ^ 2) fun i M m k M' l x hx => ⟨?_, 2 * f i x, ?_, fun y hy => ?_⟩)
  · grw [abs_pow, k x hx]; nlinarith
  · grw [abs_mul, k x hx, abs_two]; nlinarith
  · have := A.ε_nonneg i
    grw [← show 1 ≤ M' by nlinarith, abs_of_nonneg (by nlinarith [sq_nonneg (f i y - f i x)])]; linarith

theorem smul (h : A.Mem f) (hb : Bounded R b) : A.Mem fun i x => b i * f i x := by
  refine h.unary ((h.bdd.and (.le hb.abs)).poly (fun M => M * M) fun i M m ⟨k, e⟩ M' l x hx => ⟨?_, b i, by nlinarith, fun y hy => ?_⟩)
  · grw [abs_mul, k x hx, e, l]
  · have := A.ε_nonneg i
    grw [← l, mul_sub, sub_self, abs_zero]; positivity

theorem neg (h : A.Mem f) : A.Mem fun i x => -f i x := by simpa using h.smul (.const (-1))

theorem sub (h : A.Mem f) (h' : A.Mem g) : A.Mem fun i x => f i x - g i x := h.add h'.neg

theorem mul (h : A.Mem f) (h' : A.Mem g) : A.Mem fun i x => f i x * g i x :=
  (((h.add h').sq.sub (h.sub h').sq).smul (.const (1 / 4))).congr fun _ _ _ => by ring

theorem div (h : A.Mem f) (hb : ∀ i, 1 ≤ b i) : A.Mem fun i x => f i x / b i := h.mul (const (.inv_of_le one_pos hb))

theorem finsum {J : Type} [Fintype J] {m : J → ι → B → ℝ} (h : ∀ j, A.Mem (m j)) : A.Mem fun i x => ∑ j, m j i x :=
  (Finset.sum_induction (s := .univ) m A.Mem (fun _ _ => A.add) A.zero fun j _ => h j).congr (by simp)

theorem finprod {J : Type} [Fintype J] {m : J → ι → B → ℝ} (h : ∀ j, A.Mem (m j)) : A.Mem fun i x => ∏ j, m j i x :=
  (Finset.prod_induction (s := .univ) m A.Mem (fun _ _ => mul) (const (.const 1)) fun j _ => h j).congr (by simp)

theorem select {J : Type} [Fintype J] {m : J → ι → B → ℝ} (h : ∀ j, A.Mem (m j)) (s : ι → J) : A.Mem fun i => m (s i) i := by
  classical
  exact (finsum fun j => (h j).smul (b := fun i => if s i = j then 1 else 0) (.ite (.const _) (.const _))).congr (by simp)

section
variable {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] {m : ∀ i, J i → B → ℝ}
theorem sum (hJ : Bounded R fun i => (Fintype.card (J i) : ℝ)) (h : ∀ s : ∀ i, J i, A.Mem fun i => m i (s i)) :
    A.Mem fun i x => ∑ j, m i j x := by
  refine A.mild hJ h (((AuxOrderCondition.uniform (P := fun i j M => ∀ x ∈ T i, |m i j x| ≤ M) fun s => (h s).bdd).and (.le hJ)).poly (fun M => M * M)
    fun i M m ⟨k, e⟩ M' l x hx => ⟨(abs_sum_le e (by linarith) fun j => k j x hx).trans l, 1, fun _ => by simp; nlinarith, fun y _ => ?_⟩)
  have := A.ε_nonneg i
  grw [← l]; simp; positivity

open Classical in
theorem discrete (hJ : Bounded R fun i => (Fintype.card (J i) : ℝ)) {p : ∀ i, J i → B → Prop}
    (h : ∀ s : ∀ i, J i, A.Mem fun i x => if p i (s i) x then 1 else 0) (hF : Bdd R T F)
    (H : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (∀ j, p i j y ↔ p i j x) → F i y = F i x) : A.Mem F := by
  refine A.mild (m := fun i j x => if p i j x then 1 else 0) hJ h (hF.poly (fun M => M + M) fun i M m k M' l x hx =>
    ⟨by linarith [k x hx], 0, fun _ => by simp; linarith, fun y hy => ?_⟩)
  have := A.ε_nonneg i
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  grw [← l]
  by_cases! e : ∀ j, p i j y ↔ p i j x
  · rw [H i x hx y hy e, sub_self, abs_zero]; positivity
  obtain ⟨j, e⟩ := e
  have : 1 ≤ ∑ j, ((if p i j y then 1 else 0) - (if p i j x then 1 else 0) : ℝ) ^ 2 :=
    le_trans (by rcases e with e | e <;> simp [e]) (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  grw [abs_sub, k x hx, k y hy]; nlinarith
end
end Mem

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : ι → B → V}

variable (A) in
def Vec (v : ι → B → V) : Prop := ∀ l : V →ₗ[ℝ] ℝ, A.Mem fun i x => l (v i x)

theorem Vec.of_equiv {J : Type} [Fintype J] (e : V ≃ₗ[ℝ] J → ℝ) (h : ∀ j, A.Mem fun i x => e (v i x) j) : A.Vec v := fun l => by
  classical
  refine (Mem.finsum fun j => (h j).mul (.const (.const (l (e.symm fun k => if j = k then 1 else 0))))).congr fun i x _ => ?_
  simpa using ((l ∘ₗ e.symm.toLinearMap).pi_apply_eq_sum_univ (e (v i x))).symm

theorem Mem.vec (h : A.Mem f) : A.Vec f := .of_equiv (LinearEquiv.funUnique Unit ℝ ℝ).symm fun _ => h

variable [FiniteDimensional ℝ V]
theorem Vec.tangent (h : A.Vec v) (H : AuxOrderCondition R fun i M => ∀ x ∈ T i, |F i x| ≤ M ∧ ∃ L : V →L[ℝ] ℝ, ‖L‖ ≤ M ∧
    ∀ y ∈ T i, |F i y - F i x - L (v i y - v i x)| ≤ M * ‖v i y - v i x‖ ^ 2) : A.Mem F := by
  let e := Module.finBasis ℝ V
  let m (j : Option (Fin (Module.finrank ℝ V))) (i x) : ℝ := j.elim 0 (e.repr (v i x))
  refine A.mild (m := fun i j => m j i) (.const _) (Mem.select (m := m) (Option.rec A.zero fun j => h (e.coord j))) ?_
  refine ((H.and (.le (.const (∑ j, ‖e j‖ ^ 2)))).and (.all fun j => .le (.const ‖e j‖))).poly (fun M => M * M) fun i M m1 ⟨⟨H, k⟩, k'⟩ M' l x hx => ?_
  obtain ⟨h1, L, h2, h3⟩ := H x hx
  refine ⟨by nlinarith, fun j => j.elim 0 fun j => L (e j), Option.rec (by simp; nlinarith) fun j => (L.le_of_opNorm_le_of_le h2 (k' j)).trans l, fun y hy => ?_⟩
  have E : v i y - v i x = ∑ j, (e.repr (v i y) j - e.repr (v i x) j) • e j := by simp [sub_smul]
  have N : ‖v i y - v i x‖ ^ 2 ≤ (∑ j, (e.repr (v i y) j - e.repr (v i x) j) ^ 2) * M := by
    grw [E, norm_sum_le, ← k]; simp only [norm_smul]; grw [Finset.sum_mul_sq_le_sq_mul_sq]; simp
  have := A.ε_nonneg i
  simp only [Fintype.sum_option, m, Option.elim, zero_mul, zero_add]
  grw [← l, show ∑ j, L (e j) * (e.repr (v i y) j - e.repr (v i x) j) = L (v i y - v i x) by simp [E, mul_comm], h3 y hy, N]
  nlinarith [mul_nonneg (mul_self_nonneg M) this]

theorem Vec.comp (h : A.Vec v) {Φ : ι → V → ℝ} {D : ι → Set V} (hΦ : ∀ i, ∀ u ∈ D i, ContDiffAt ℝ 2 (Φ i) u) (hD : ∀ i, Convex ℝ (D i))
    (hv : ∀ i, ∀ x ∈ T i, v i x ∈ D i) (hb : Bounded R b) (H : ∀ i, ∀ k ≤ 2, ∀ u ∈ D i, ‖iteratedFDeriv ℝ k (Φ i) u‖ ≤ b i) :
    A.Mem fun i x => Φ i (v i x) :=
  h.tangent <| .of_bounded hb fun i M _ l x hx => ⟨by simpa using (H i 0 zero_le_two _ (hv i x hx)).trans l, fderiv ℝ (Φ i) (v i x),
    by simpa using (H i 1 one_le_two _ (hv i x hx)).trans l,
    fun y hy => taylor (hΦ i) (hD i) (fun u m => (H i 2 le_rfl u m).trans l) (hv i x hx) (hv i y hy)⟩

theorem Mem.mul_exp (h : A.Mem f) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hb : Bounded R b) (H : ∀ i, ∀ x ∈ T i, c i * Real.exp (f i x) ≤ b i) :
    A.Mem fun i x => c i * Real.exp (f i x) :=
  h.vec.comp (Φ := fun i u => c i * Real.exp u) (D := fun i => {u | c i * Real.exp u ≤ b i}) (fun _ _ _ => by fun_prop)
    (fun i => (Real.exp_monotone.const_mul (hc i)).convex_le _) H hb fun i k _ u m => by
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (mul_nonneg (hc i) (Real.exp_nonneg _))]

theorem Mem.exp_nonpos (h : A.Mem f) (H : ∀ i, ∀ x ∈ T i, f i x ≤ 0) : A.Mem fun i x => Real.exp (f i x) := by
  simpa using h.mul_exp (fun _ => zero_le_one) (.const 1) (by simpa using H)

theorem Vec.schwartz (h : A.Vec v) (Φ : SchwartzMap V ℝ) : A.Mem fun i x => Φ (v i x) :=
  h.comp (fun _ _ _ => (Φ.smooth 2).contDiffAt) (fun _ => convex_univ) (by simp) (.const (∑ k ∈ Finset.Iic 2, SchwartzMap.seminorm ℝ 0 k Φ)) fun _ k l u _ =>
    (Φ.norm_iteratedFDeriv_le_seminorm ℝ k u).trans
      (Finset.single_le_sum (f := fun k => SchwartzMap.seminorm ℝ 0 k Φ) (fun _ _ => apply_nonneg _ _) (Finset.mem_Iic.2 l))

theorem Mem.hat (h : A.Mem f) : A.Mem fun i x => hat (f i x) :=
  h.vec.schwartz (HasCompactSupport.toSchwartzMap (f := Ample.hat) (ContDiffBump.hasCompactSupport _) contDiff_hat)

variable (R T) in
def lipschitz (h0 : ∀ i, 0 ≤ ε i) (h1 : ∀ i, ε i ≤ 1) (d : B → B → ℝ → Prop) : Alg R ε T where
  Mem f := Bdd R T f ∧ AuxOrderCondition R fun i M => ∀ x ∈ T i, ∀ y ∈ T i, ∀ t ≥ 0, d x y t → |f i y - f i x| ≤ M * (t + ε i)
  ε_nonneg := h0
  ε_le := h1
  zero := ⟨.of_forall fun _ _ _ _ _ => by simp; linarith, .of_forall fun i _ _ _ _ _ _ _ _ _ => by have := h0 i; simp; positivity⟩
  add h h' := ⟨h.1.add h'.1, (h.2.and h'.2).poly (fun M => M + M) fun i M _ ⟨h, h'⟩ M' l x hx y hy t ht D => by
    have := h0 i
    grw [add_sub_add_comm, abs_add_le, h x hx y hy t ht D, h' x hx y hy t ht D, ← l]; linarith⟩
  bdd := And.left
  mild {J _ _ m F} hJ h H := ⟨H.bdd, by
    have a := AuxOrderCondition.uniform (P := fun i j M => ∀ x ∈ T i, |m i j x| ≤ M) fun s => (h s).1
    have b := AuxOrderCondition.uniform (P := fun i j M => ∀ x ∈ T i, ∀ y ∈ T i, ∀ t ≥ 0, d x y t → |m i j y - m i j x| ≤ M * (t + ε i)) fun s => (h s).2
    refine ((H.and (.le hJ)).and (a.and b)).poly (fun M => M ^ 3 + 2 * M ^ 4 + M) fun i M _ ⟨⟨H, k⟩, a, b⟩ M' l x hx y hy t ht D => ?_
    have := h0 i
    obtain ⟨-, c, hc, H⟩ := H x hx
    have s1 : |∑ j, c j * (m i j y - m i j x)| ≤ M * (M * (M * (t + ε i))) :=
      abs_sum_le k (by positivity) fun j => by grw [abs_mul, hc, b j x hx y hy t ht D]
    have s2 : |∑ j, (m i j y - m i j x) ^ 2| ≤ M * ((M + M) * (M * (t + ε i))) := abs_sum_le k (by positivity) fun j => by
      rw [abs_pow, sq]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (a j y hy) (a j x hx))) (b j x hx y hy t ht D) (abs_nonneg _) (by positivity)
    have H := (abs_sub_abs_le_abs_sub _ _).trans (H y hy)
    grw [(le_abs_self _).trans s2] at H
    grw [← l]; linarith [show 0 ≤ M * t by positivity]⟩
end Alg
end Grand.Ample.Inner
