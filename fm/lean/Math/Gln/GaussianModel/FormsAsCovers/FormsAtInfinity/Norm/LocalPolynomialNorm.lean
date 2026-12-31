import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.DivisorCoordinates
import Gln.GaussianModel.FormsAsCovers.SheafTests.GluingLabels
import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Sheaves Filter Topology
open MvPolynomial (X aeval)

variable {P : Type} {Y : Space P}

structure Setup (Y : Space P) extends Fibre Y where
  C : ℕ
  R : ℝ
  one_le : 1 ≤ R

def ThickAlong (z : P → ℝ) (T : Sheaves P) : Prop :=
  ∀ M, T.LiesOn z M → ∀ R, ∀ ε > 0, ∃ δ > (0 : ℝ), ∀ D, T.Dom R D → 0 ≤ D → D ≤ δ • z → T.mass (T.cone D M) ≤ ε

namespace Setup

variable (F : Setup Y) {S S' : Set P} {ζ ξ : Poly P} {a c : ℝ} {u v : P → ℝ}

structure Fits (T : Sheaves P) : Prop where
  dim : T.C = F.C
  nef : F.R • T.H - F.H ∈ T.Nef
  thick : ThickAlong F.z T

def theories : Filter (Sheaves P) := Y.rich ⊓ 𝓟 {T | F.Fits T}

instance : CountableInterFilter F.theories := inferInstanceAs (CountableInterFilter (_ ⊓ _))

theorem rich {p : Sheaves P → Prop} (h : ∀ᶠ T in Y.rich, p T) : ∀ᶠ T in F.theories, p T := h.filter_mono inf_le_left

theorem fits : ∀ᶠ T in F.theories, F.Fits T := mem_inf_of_right (mem_principal_self _)

def Bound (S : Set P) (ζ : Poly P) (c : ℝ) : Prop := 0 ≤ c ∧ ∀ D ∈ Y.Div, (∀ p, 0 < D p → D p ≤ F.z p ∧ p ∈ S) →
  ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn D) b χ → T.IsTest (T.LiesOn D) (c * b) (T.op ζ χ)

theorem bound_const (c : ℝ) : F.Bound S (.C c) |c| := ⟨abs_nonneg c, fun _ _ _ => .of_forall fun _ _ _ t => by simpa using t.smul c⟩

variable {F}

theorem Bound.mono (h : F.Bound S ζ a) (s : S' ⊆ S) (l : a ≤ c) : F.Bound S' ζ c :=
  ⟨h.1.trans l, fun D d k => (h.2 D d fun p m => (k p m).imp_right (@s p)).mono fun _ h b χ t =>
    (h b χ t).of_le (mul_le_mul_of_nonneg_right l t.2)⟩

theorem Bound.add (h : F.Bound S ζ a) (k : F.Bound S' ξ c) : F.Bound (S ∩ S') (ζ + ξ) (a + c) :=
  ⟨add_nonneg h.1 k.1, fun D d l => by
    filter_upwards [(h.mono Set.inter_subset_left le_rfl).2 D d l, (k.mono Set.inter_subset_right le_rfl).2 D d l] with T h k b χ t
    simpa [add_mul] using (h b χ t).add (k b χ t)⟩

theorem Bound.mul (h : F.Bound S ζ a) (k : F.Bound S' ξ c) : F.Bound (S ∩ S') (ζ * ξ) (a * c) :=
  ⟨mul_nonneg h.1 k.1, fun D d l => by
    filter_upwards [(h.mono Set.inter_subset_left le_rfl).2 D d l, (k.mono Set.inter_subset_right le_rfl).2 D d l] with T h k b χ t
    simpa [mul_assoc] using h _ _ (k b χ t)⟩

theorem Bound.smul (h : F.Bound S ζ a) (c : ℝ) : F.Bound S (c • ζ) (|c| * a) := by
  simpa [MvPolynomial.smul_eq_C_mul] using (F.bound_const (S := S) c).mul h

theorem bound_null (h : ζ ∈ Y.null F.z) : F.Bound .univ ζ 0 :=
  ⟨le_rfl, fun D d l => (F.rich (h D d fun p m => (l p m).1)).mono fun _ h _ _ t =>
    ⟨(thick_liesOn D).additive_op t.1 ζ, by simp, fun m => by simp [h t m]⟩⟩

theorem exists_aeval_le (L : Polynomial ℝ) {a : ℝ} (p : 0 ≤ a) : ∃ K ≥ 0, ∀ (T : Sheaves P) Q (x : T.Ring),
    (∀ b χ, T.IsTest Q b χ → T.IsTest Q (a * b) (T.act x χ)) →
    ∀ b χ, T.IsTest Q b χ → T.IsTest Q (K * b) (T.act (Polynomial.aeval x L) χ) := by
  induction L using Polynomial.induction_on with
  | C c => exact ⟨|c|, abs_nonneg c, fun T Q x _ b χ t => by rw [Polynomial.aeval_C, AlgHom.commutes]; exact t.smul c⟩
  | add _ _ h k =>
    obtain ⟨⟨K, p, h⟩, L, q, k⟩ := And.intro h k
    exact ⟨K + L, add_nonneg p q, fun T Q x s b χ t => by rw [map_add, map_add, add_mul]; exact (h T Q x s b χ t).add (k T Q x s b χ t)⟩
  | monomial n c h =>
    obtain ⟨K, q, h⟩ := h
    exact ⟨K * a, mul_nonneg q p, fun T Q x s b χ t => by
      rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X, map_mul T.act, mul_assoc]
      exact h T Q x s _ _ (s b χ t)⟩

variable (F)

theorem exists_K : ∃ K > 0, ∀ S, ∀ u ∈ Y.Div, Y.ConvexOn S (F.H + u) → Y.ConvexOn S (F.H - u) → F.Bound S (X u) K := by
  have r := F.one_le
  obtain ⟨K, k, h⟩ := exists_aeval_le (P := P) ((1 - .X) * (exists_logPoly (2 * F.C)).choose.comp (1 - .X))
    (a := (2 * F.R) ^ F.C) (by positivity)
  refine ⟨K + 1, by positivity, fun S u d ⟨v, mv, ev⟩ ⟨w, mw, ew⟩ => Bound.mono ⟨k, fun D e l => ?_⟩ subset_rfl (by simp)⟩
  have dH := Space.mem_div F.convex
  filter_upwards [F.fits, F.rich (Space.eventually_div d), F.rich (Space.eventually_nef mv), F.rich (Space.eventually_nef mw),
    F.rich (Space.eventually_twist e (neg_mem d) (sub_mem (Space.mem_div mw) dH) fun p m => by simp [← ew (l p m).2]),
    F.rich (Space.eventually_twist e (neg_mem d) (sub_mem dH (Space.mem_div mv)) fun p m => by simp [← ev (l p m).2])]
    with T f d nv nw p q b χ t
  have := h T (T.LiesOn D) (T.shift (-u)) (fun b χ t => ⟨(thick_liesOn D).additive_act t.1 _, by have := t.2; positivity, fun {M} m => by
    rw [act_shift (neg_mem d), mul_comm _ b, mul_assoc, ← f.dim, p M m]
    exact (t.le ((thick_liesOn D).twist _ m)).trans (mul_le_mul_of_nonneg_left (T.mass_twist r
      (by convert add_mem f.nef nw using 1; abel) (by convert add_mem f.nef nv using 1; abel) ((p M m).symm.trans (q M m))) t.2)⟩) b χ t
  rw [op_X, log, todd, congrArg (fun C => (exists_logPoly (2 * C)).choose) f.dim]
  simpa only [map_mul, map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_comp] using this

def K : ℝ := F.exists_K.choose

theorem K_pos : 0 < F.K := F.exists_K.choose_spec.1

variable {F}

theorem bound_X (d : u ∈ Y.Div) (p : 0 < c) (h : Y.ConvexOn S (c • F.H + u)) (k : Y.ConvexOn S (c • F.H - u)) :
    F.Bound S (X u) (c * F.K) := by
  have b : F.Bound S _ F.K := F.exists_K.choose_spec.2 S (c⁻¹ • u) (Y.Div.smul_mem _ d)
    (by simpa [p.ne'] using on_smul h (inv_pos.2 p).le) (by simpa [smul_sub, p.ne'] using on_smul k (inv_pos.2 p).le)
  have n : X u - c • X (c⁻¹ • u) ∈ Y.null F.z := by
    have := Space.cls_smul (Y := Y) (D := F.z) c (Y.Div.smul_mem c⁻¹ d)
    rw [smul_inv_smul₀ p.ne'] at this
    rw [MvPolynomial.smul_eq_C_mul, Space.mem_null, map_sub, sub_eq_zero, map_mul, Space.mk_C]
    exact this
  have := (b.smul c).add (bound_null n)
  rwa [abs_of_pos p, add_sub_cancel, add_zero, Set.inter_univ] at this

theorem bound_dom (p : 0 < c) (d : F.Dom c u) : F.Bound S (X u) (c * F.K) := bound_X d.div p (on_of_mem d.1) (on_of_mem d.2)

variable (F)

def polys : Subalgebra ℝ (Poly P) := MvPolynomial.supported ℝ F.Tame

variable {F}

theorem X_mem (h : u ∈ F.Tame) : X u ∈ F.polys := MvPolynomial.X_mem_supported.2 h

theorem tame_div (h : u ∈ F.Tame) : u ∈ Y.Div := let ⟨_, _, d⟩ := h; d.div

theorem exists_bound (h : ζ ∈ F.polys) : ∃ c, F.Bound .univ ζ c := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨u, ⟨R, r, d⟩, rfl⟩ := h; exact ⟨_, bound_dom (c := R + 1) (by positivity) (d.mono (by simp))⟩
  | algebraMap c => exact ⟨_, F.bound_const c⟩
  | add _ _ _ _ h k => exact ⟨_, by simpa using h.choose_spec.add k.choose_spec⟩
  | mul _ _ _ _ h k => exact ⟨_, by simpa using h.choose_spec.mul k.choose_spec⟩

variable (F) (l : Filter P)

def size (ζ : Poly P) : ℝ := sInf {c | ∃ S ∈ l, F.Bound S ζ c}

variable {F l}

theorem size_nonneg : 0 ≤ F.size l ζ := Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h.1

theorem size_le (m : S ∈ l) (h : F.Bound S ζ c) : F.size l ζ ≤ c := csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h.1⟩ ⟨S, m, h⟩

theorem exists_of_size (h : ζ ∈ F.polys) (lt : F.size l ζ < c) : ∃ S ∈ l, F.Bound S ζ c :=
  let ⟨_, ⟨S, m, b⟩, k⟩ := exists_lt_of_csInf_lt (s := {c | ∃ S ∈ l, F.Bound S ζ c}) ((exists_bound h).imp fun _ b => ⟨_, univ_mem, b⟩) lt
  ⟨S, m, b.mono subset_rfl k.le⟩

theorem le_of_eps {f : ℝ → ℝ} (h : ∀ ε > 0, a ≤ f ε) (e : f 0 = c := by simp) (k : Continuous f := by fun_prop) : a ≤ c :=
  e ▸ ge_of_tendsto ((k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall h)

variable (F l)

def Germs (_ : Filter P) : Type := F.polys

instance : CommRing (F.Germs l) := inferInstanceAs (CommRing F.polys)
instance : Algebra ℝ (F.Germs l) := inferInstanceAs (Algebra ℝ F.polys)

theorem size_smul (h : ζ ∈ F.polys) (c : ℝ) : F.size l (c • ζ) ≤ |c| * F.size l ζ :=
  le_of_eps (f := fun ε => |c| * (F.size l ζ + ε)) fun _ e => let ⟨_, m, b⟩ := exists_of_size h (lt_add_of_pos_right _ e); size_le m (b.smul c)

def seminorm : RingSeminorm F.polys where
  toFun ζ := F.size l ζ.1
  map_zero' := size_nonneg.antisymm' (size_le univ_mem (bound_null (zero_mem _)))
  add_le' x y := le_of_eps (f := fun ε => F.size l x + ε + (F.size l y + ε)) fun _ e =>
    let ⟨_, m, b⟩ := exists_of_size x.2 (lt_add_of_pos_right _ e)
    let ⟨_, n, c⟩ := exists_of_size y.2 (lt_add_of_pos_right _ e)
    size_le (inter_mem m n) (b.add c)
  mul_le' x y := le_of_eps (f := fun ε => (F.size l x + ε) * (F.size l y + ε)) fun _ e =>
    let ⟨_, m, b⟩ := exists_of_size x.2 (lt_add_of_pos_right _ e)
    let ⟨_, n, c⟩ := exists_of_size y.2 (lt_add_of_pos_right _ e)
    size_le (inter_mem m n) (b.mul c)
  neg' x := le_antisymm (by simpa using F.size_smul l x.2 (-1)) (by simpa using F.size_smul l (-x).2 (-1))

instance : SeminormedCommRing (F.Germs l) :=
  { (RingSeminorm.toSeminormedRing (R := F.Germs l) (F.seminorm l)) with mul_comm := mul_comm }

instance : NormedAlgebra ℝ (F.Germs l) where
  norm_smul_le c x := F.size_smul l (Subtype.prop x) c

def Local : Type := SeparationQuotient (F.Germs l)

instance : NormedCommRing (F.Local l) := inferInstanceAs (NormedCommRing (SeparationQuotient _))
instance : NormedAlgebra ℝ (F.Local l) := inferInstanceAs (NormedAlgebra ℝ (SeparationQuotient _))

theorem exists_cls : ∃ e : Poly P →ₐ[ℝ] F.Local l, ∀ ζ ∈ F.polys, ‖e ζ‖ = F.size l ζ := by
  classical
  let m : F.polys →ₐ[ℝ] F.Local l := ⟨SeparationQuotient.mkRingHom (R := F.Germs l), fun _ => rfl⟩
  let e : Poly P →ₐ[ℝ] F.polys := aeval fun u => if h : u ∈ F.Tame then ⟨X u, X_mem h⟩ else 0
  refine ⟨m.comp e, fun ζ h => congrArg (F.size l) ?_⟩
  exact AlgHom.adjoin_le_equalizer (F.polys.val.comp e) (.id ℝ _) (by rintro _ ⟨u, (h : u ∈ F.Tame), rfl⟩; simp [e, h]) h

def cls : Poly P →ₐ[ℝ] F.Local l := (F.exists_cls l).choose

variable {F l}

theorem norm_cls_le (h : ζ ∈ F.polys) (m : S ∈ l) (b : F.Bound S ζ c) : ‖F.cls l ζ‖ ≤ c :=
  ((F.exists_cls l).choose_spec ζ h).trans_le (size_le m b)

theorem exists_of_norm (h : ζ ∈ F.polys) (lt : ‖F.cls l ζ‖ < c) : ∃ S ∈ l, F.Bound S ζ c :=
  exists_of_size h (((F.exists_cls l).choose_spec ζ h).ge.trans_lt lt)

theorem cls_null (h : ζ ∈ F.polys) (n : ζ ∈ Y.null F.z) : F.cls l ζ = 0 := norm_le_zero_iff.1 (norm_cls_le h univ_mem (bound_null n))

theorem cls_add (h : u ∈ F.Tame) (k : v ∈ F.Tame) : F.cls l (X (u + v)) = F.cls l (X u) + F.cls l (X v) := by
  simpa [sub_eq_zero] using cls_null (l := l) (sub_mem (X_mem (add_mem h k)) (add_mem (X_mem h) (X_mem k)))
    (Space.mem_null.2 (by simp [Space.cls_add (tame_div h) (tame_div k)]))

theorem cls_smul (h : u ∈ F.Tame) (c : ℝ) : F.cls l (X (c • u)) = c • F.cls l (X u) := by
  simpa [sub_eq_zero] using cls_null (l := l) (sub_mem (X_mem (F.Tame.smul_mem c h)) (F.polys.smul_mem (X_mem h) c))
    (Space.mem_null.2 (by simp [MvPolynomial.smul_eq_C_mul, Space.cls_smul c (tame_div h)]))

variable (F l)

def Above (c : ℝ) (u : P → ℝ) : Prop := ∃ S ∈ l, Y.ConvexOn S (c • F.H + u)

def Semi (u : P → ℝ) : Prop := ∀ ε > 0, F.Above l ε u

def Flat (u : P → ℝ) : Prop := F.Semi l u ∧ F.Semi l (-u)

variable {F l}

theorem norm_X_le (t : u ∈ F.Tame) (p : 0 < c) (h : F.Above l c u) (k : F.Above l c (-u)) : ‖F.cls l (X u)‖ ≤ c * F.K :=
  let ⟨_, m, h⟩ := h; let ⟨_, n, k⟩ := k
  norm_cls_le (X_mem t) (inter_mem m n) (bound_X (tame_div t) p (on_mono h Set.inter_subset_left) (on_mono k Set.inter_subset_right))

theorem Flat.cls (h : F.Flat l u) (t : u ∈ F.Tame) : F.cls l (X u) = 0 :=
  norm_le_zero_iff.1 (le_of_eps (f := (· * F.K)) fun ε e => norm_X_le t e (h.1 ε e) (h.2 ε e))

theorem Above.add (h : F.Above l a u) (k : F.Above l c v) : F.Above l (a + c) (u + v) :=
  let ⟨_, m, h⟩ := h; let ⟨_, n, k⟩ := k
  ⟨_, inter_mem m n, on_congr (on_add (on_mono h Set.inter_subset_left) (on_mono k Set.inter_subset_right)) fun p _ => by simp; ring⟩

theorem Above.congr (h : F.Above l a u) (e : v =ᶠ[l] u) (le : a ≤ c) : F.Above l c v :=
  let ⟨_, m, h⟩ := h
  ⟨_, inter_mem m e, on_congr (on_add (on_mono h Set.inter_subset_left) (on_smul (on_of_mem F.convex) (sub_nonneg.2 le)))
    fun p s => by simp [show v p = u p from s.2]; ring⟩

theorem Semi.congr (h : F.Semi l u) (e : v =ᶠ[l] u) : F.Semi l v := fun ε p => (h ε p).congr e le_rfl

theorem semi_of_mul (K : ℝ) (h : ∀ c > 0, F.Above l (K * c) u) : F.Semi l u := fun _ e =>
  let ⟨c, p, lt⟩ := exists_pos_mul_lt e K; (h c p).congr .rfl lt.le

theorem Above.smul (h : F.Above l a u) (p : 0 ≤ c) : F.Above l (c * a) (c • u) :=
  let ⟨S, m, h⟩ := h; ⟨S, m, by simpa [smul_smul] using on_smul h p⟩

theorem Semi.smul (h : F.Semi l u) (p : 0 ≤ c) : F.Semi l (c • u) := semi_of_mul c fun ε e => (h ε e).smul p

theorem semi_zero : F.Semi l 0 := fun _ e => ⟨_, univ_mem, by simpa using on_smul (on_of_mem F.convex) e.le⟩

theorem Flat.congr (h : F.Flat l u) (e : v =ᶠ[l] u) : F.Flat l v := ⟨h.1.congr e, h.2.congr e.neg⟩

theorem flat_zero (e : u =ᶠ[l] 0) : F.Flat l u := Flat.congr ⟨semi_zero, by simpa using semi_zero⟩ e

theorem Flat.cls_eq (f : F.Flat l (u - v)) (h : u ∈ F.Tame) (k : v ∈ F.Tame) : F.cls l (X u) = F.cls l (X v) := by
  simpa [f.cls (sub_mem h k)] using cls_add (l := l) (sub_mem h k) k

end Setup

end FormsAsCovers.Infinity.Norm
