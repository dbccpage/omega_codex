import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.LeafProjector
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FlatTranslations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.FockAnticommutation

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Newton Topology
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ}

abbrev Mat (n : ℕ) := Fin n → Fin n → ℂ

lemma isOpen_det : IsOpen {g : Mat n | (Matrix.of g).det ≠ 0} :=
  isOpen_ne_fun (Continuous.matrix_det (A := Matrix.of) continuous_id) continuous_const

def weights (n : ℕ) : Submodule ℂ (Mat n → ℂ) where
  carrier := {f | (∀ g, (Matrix.of g).det ≠ 0 → ContDiffAt ℝ ∞ f g) ∧ ∀ g, (Matrix.of g).det = 0 → f g = 0}
  zero_mem' := ⟨fun _ _ => contDiffAt_const, fun _ _ => rfl⟩
  add_mem' a b := ⟨fun g h => (a.1 g h).add (b.1 g h), fun g h => by simp [a.2 g h, b.2 g h]⟩
  smul_mem' c _ a := ⟨fun g h => (a.1 g h).const_smul c, fun g h => by simp [a.2 g h]⟩

def Weights (n : ℕ) : Type := weights n

instance : AddCommGroup (Weights n) := inferInstanceAs (AddCommGroup (weights n))
instance : Module ℂ (Weights n) := inferInstanceAs (Module ℂ (weights n))
instance : FunLike (Weights n) (Mat n) ℂ := ⟨Subtype.val, Subtype.val_injective⟩

namespace Weights

def of (f : Mat n → ℂ) (s : ∀ g, (Matrix.of g).det ≠ 0 → ContDiffAt ℝ ∞ f g) : Weights n :=
  ⟨{g : Mat n | (Matrix.of g).det ≠ 0}.indicator f, fun g h => (s g h).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_det.mem_nhds h) fun _ m => Set.indicator_of_mem m f),
    fun _ h => Set.indicator_of_notMem (not_not.2 h) f⟩

variable (f f' : Weights n) {g : Mat n}

lemma smooth (h : (Matrix.of g).det ≠ 0) : ContDiffAt ℝ ∞ f g := (Subtype.property f).1 g h
lemma diff (h : (Matrix.of g).det ≠ 0) : DifferentiableAt ℝ f g := (f.smooth h).differentiableAt (by simp)
lemma eq_zero (h : (Matrix.of g).det = 0) : f g = 0 := (Subtype.property f).2 g h
lemma of_apply {f : Mat n → ℂ} {s} (h : (Matrix.of g).det ≠ 0) : of f s g = f g :=
  Set.indicator_of_mem (s := {g : Mat n | (Matrix.of g).det ≠ 0}) h f

@[simp] lemma zero_apply : (0 : Weights n) g = 0 := rfl
@[simp] lemma add_apply : (f + f') g = f g + f' g := rfl
@[simp] lemma sub_apply : (f - f') g = f g - f' g := rfl
@[simp] lemma smul_apply (c : ℂ) : (c • f) g = c * f g := rfl
@[simp] lemma sum_apply {ι} (s : Finset ι) (f : ι → Weights n) : (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (AddMonoidHom.mk' (fun f : Weights n => f g) fun _ _ => rfl) f s

@[ext] lemma ext {f f' : Weights n} (h : ∀ g, (Matrix.of g).det ≠ 0 → f g = f' g) : f = f' :=
  DFunLike.ext _ _ fun g => by
    by_cases z : (Matrix.of g).det = 0
    exacts [by rw [f.eq_zero z, f'.eq_zero z], h g z]

end Weights

def leftField (i j : Fin n) (g : Mat n) : Mat n := fun a l => (if a = i then 1 else 0) * g j l

lemma smooth_left (e i j) (f : Weights n) (g : Mat n) (h : (Matrix.of g).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun g => wirtingerDeriv e f g (leftField i j g)) g := by
  have d : ContDiffAt ℝ ∞ (fderiv ℝ f) g := (f.smooth h).fderiv_right (by simp)
  have l : ContDiffAt ℝ ∞ (leftField i j) g := by unfold leftField; fun_prop
  exact ((d.clm_apply l).sub
    ((d.clm_apply (l.const_smul Complex.I)).const_smul (tw e Complex.I))).const_smul (2⁻¹ : ℂ)

def leftDer (e : Bool) (i j : Fin n) : Module.End ℂ (Weights n) where
  toFun f := .of (fun g => wirtingerDeriv e f g (leftField i j g)) (smooth_left e i j f)
  map_add' f f' := Weights.ext fun g h => by
    rw [Weights.add_apply, Weights.of_apply h, Weights.of_apply h, Weights.of_apply h]
    exact wirtingerDeriv_add (f.diff h) (f'.diff h) e _
  map_smul' c f := Weights.ext fun g h => by
    rw [Weights.smul_apply, Weights.of_apply h, Weights.of_apply h]
    exact wirtinger_const_smul (f.diff h) c e _

lemma leftDer_apply {g : Mat n} (h : (Matrix.of g).det ≠ 0) (e i j) (f : Weights n) :
    leftDer e i j f g = wirtingerDeriv e f g (leftField i j g) := by
  simp only [leftDer, LinearMap.coe_mk, AddHom.coe_mk, Weights.of_apply h]

def leftFunDerivation (e : Bool) : Matrix (Fin n) (Fin n) (Module.End ℂ (Weights n)) := traceless (leftDer e)

def HasCharacter (μ : Bool → Fin n → ℂ) (f : Weights n) : Prop := ∀ e, HasParameters (leftFunDerivation (n := n) e) (μ e) f

def coord : CoordinateIndex₂ n → Coef n
  | .g a l => gC a l
  | .p a => pC a
  | .α l => αC l

def unit (c : CoordinateIndex₂ n) : Point n :=
  (fun a l => if c = .g a l then 1 else 0, fun a => if c = .p a then 1 else 0, fun l => if c = .α l then 1 else 0)

def qC (a : Fin n) : Coef n := reciprocalLengthCoef ^ 2 * (pC a).bar true

lemma qC_apply (a) (x : Point n) : qC a x = (len x.2.1 : ℂ)⁻¹ ^ 2 * conj (x.2.1 a) := rfl

lemma qC_dot {x : Point n} (h : x ∈ dom n) : ∑ a, x.2.1 a * qC a x = 1 := by
  have : (len x.2.1 : ℂ) ≠ 0 := by simpa using (len_pos h.1).ne'
  simp only [qC_apply, mul_comm (x.2.1 _), mul_assoc, ← mul_sum, ← len_sq]
  field_simp

lemma commutator_deriv_mul_of_affine (e e') (X : SmoothVectorField n) (h : Coef n) (u : ℂ) (a : ∀ x ∈ dom n, ∀ t : ℂ, h (x + t • X x) = h x + t * u) :
    br (wd e X) (mul (h.bar e')) = if e = e' then algebraMap ℂ _ (tw e u) else 0 := by
  rw [br, wd_mul, add_sub_cancel_left]
  refine FormOperator.ext fun W x hx => ?_
  have : (h.bar e').der e X x = _ := wirtinger_tw h e e' (X x)
  rw [Newton.mul_apply, this, wirtinger_of_affine_on_line (h.smooth.diff hx) (a x hx)]
  by_cases z : e = e' <;> simp [z]

lemma commutator_deriv_mul_coord (e e') (a b : CoordinateIndex₂ n) :
    br (wd e (constV (unit a))) (mul ((coord b).bar e')) = if e = e' ∧ a = b then 1 else 0 := by
  rw [commutator_deriv_mul_of_affine e e' _ _ (if a = b then 1 else 0) fun x _ t => by cases b <;> rfl]
  split_ifs <;> simp_all

lemma commutator_deriv_const_const (e e') (u v : Point n) : br (wd e (constV u)) (wd e' (constV v)) = 0 := by
  rw [br, wd_wd, wd_eq_zero, wd_eq_zero, sub_self] <;> exact fun _ _ => wirtingerDeriv_const _ _ _

lemma commutator_deriv_mul_qC (e e') {u : Point n} (z : u.2.1 = 0) (a) : br (wd e (constV u)) (mul ((qC a).bar e')) = 0 := by
  rw [commutator_deriv_mul_of_affine e e' _ _ 0 fun x _ t => by simp [qC_apply, z]]
  simp

lemma commutator_mul_mul₂ (h k : Coef n) : br (mul h) (mul k) = 0 := commutator_eq_zero_iff_commute.2 ((Commute.all h k).map _)

lemma cliff_ιψ (a b : Idx n) : cliff (contract a) * cliff (wedge b) =
    (if a = b then 1 else 0) - cliff (wedge b) * cliff (contract a) := by
  refine eq_sub_of_add_eq (FormOperator.ext fun W x _ => (ExteriorFockSpace.contract_wedge a b (W x)).trans ?_)
  split_ifs <;> rfl

lemma cliff_ψψ (a b : Idx n) : cliff (wedge a) * cliff (wedge b) = -(cliff (wedge b) * cliff (wedge a)) :=
  FormOperator.ext fun W x _ => ExteriorFockSpace.wedge_wedge a b (W x)

lemma cliff_ιι (a b : Idx n) :
    cliff (contract a) * cliff (contract b) = -(cliff (contract b) * cliff (contract a)) :=
  FormOperator.ext fun W x _ => ExteriorFockSpace.contract_contract a b (W x)

def weyl (e : Bool) : Weyl n (FormOperator n) where
  z c := mul ((coord c).bar e)
  d c := wd e (constV (unit c))
  ψ a := cliff (wedge (idx e a))
  ι a := cliff (contract (idx e a))
  γ k i := mul ((invEntryCoef k i).bar e)
  q a := mul ((qC a).bar e)
  dz a b := by simp [commutator_deriv_mul_coord]
  zz _ _ := commutator_mul_mul₂ _ _
  dd _ _ := commutator_deriv_const_const ..
  zψ _ _ := commutator_eq_zero_iff_commute.2 (cliff_mul_comm _ _).symm
  zι _ _ := commutator_eq_zero_iff_commute.2 (cliff_mul_comm _ _).symm
  dψ _ _ := commutator_eq_zero_iff_commute.2 (wd_cliff ..)
  dι _ _ := commutator_eq_zero_iff_commute.2 (wd_cliff ..)
  ιψ a b := by simp [cliff_ιψ]
  ψψ _ _ := cliff_ψψ _ _
  ιι _ _ := cliff_ιι _ _
  γg k l := by
    simp only [← map_mul, ← map_sum]
    rw [mul_congr (k := if k = l then 1 else 0) fun x hx => ?_]
    · split_ifs <;> simp
    have := congrArg (fun m => tw e (m k l)) (inv_mul hx)
    rw [Matrix.one_apply] at this
    by_cases h : k = l <;> simpa [Matrix.mul_apply, h, coord] using this
  gγ k l := by
    simp only [← map_mul, ← map_sum]
    rw [mul_congr (k := if k = l then 1 else 0) fun x hx => ?_]
    · split_ifs <;> simp
    have := congrArg (fun m => tw e (m k l)) (Newton.mul_inv hx)
    rw [Matrix.one_apply] at this
    by_cases h : k = l <;> simpa [Matrix.mul_apply, h, coord] using this
  pq := by
    simp only [← map_mul, ← map_sum]
    rw [mul_congr (k := 1) fun x hx => by simpa [coord] using congrArg (tw e) (qC_dot hx), map_one]
  qq _ _ := commutator_mul_mul₂ _ _
  zq _ _ := commutator_mul_mul₂ _ _
  ψq _ _ := commutator_eq_zero_iff_commute.2 (cliff_mul_comm _ _)
  ιq _ _ := commutator_eq_zero_iff_commute.2 (cliff_mul_comm _ _)
  gq _ _ _ := commutator_deriv_mul_qC _ _ (by ext; simp [unit]) _
  αq _ _ := commutator_deriv_mul_qC _ _ (by ext; simp [unit]) _

def leftFormDerivation (e : Bool) : Matrix (Fin n) (Fin n) (FormOperator n) := traceless (weyl e).L

def Q (μ : Bool → Fin n → ℂ) (k : ℕ) : FormOperator n :=
  projector (leftFormDerivation false) (μ false) (k + 2 * n ^ 2) * projector (leftFormDerivation true) (μ true) (k + 2 * n ^ 2)

def eigen (μ : Bool → Fin n → ℂ) : Submodule ℂ (Forms n) :=
  ⨅ (e) (a) (b), LinearMap.ker (Polynomial.aeval (traceless (weyl (n := n) e).R)ᵀ (rooted (μ e)) a b)

lemma mem_eigen {μ : Bool → Fin n → ℂ} {W : Forms n} : W ∈ eigen μ ↔
    ∀ e a b, Polynomial.aeval (traceless (weyl (n := n) e).R)ᵀ (rooted (μ e)) a b W = 0 := by simp [eigen]

def qRow (x : Point n) (l : Fin n) : ℂ := ∑ a, qC a x * x.1 a l

structure Slides (T : Forms n) : Prop where
  leaf : IsLeafForm T
  period : ∀ x ∈ dom n, ∀ t : ℂ, T (x.1, x.2.1, x.2.2 + t • qRow x) = T x
  lattice : ∀ x ∈ dom n, ∀ t : ℂ, t ≠ 0 →
    (t * conj t) ^ (n - 1) • T (fun i l => x.1 i l + (t - 1) * (x.2.1 i * qRow x l), x.2) = T x
  contract : ∀ x ∈ dom n, ∀ e, ∑ l, tw e (qRow x l) • contract (idx e (.inr l)) (T x) = 0

end FormsAsCovers.Infinity.Capelli
