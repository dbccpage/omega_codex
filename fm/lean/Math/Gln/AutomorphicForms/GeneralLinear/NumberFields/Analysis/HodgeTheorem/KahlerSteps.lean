import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Comparison

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext
open Complex (I)
open scoped ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge
variable {n : ℕ}

abbrev E (n : ℕ) := Fin n → ℂ
abbrev Cov (n : ℕ) := E n →L[ℝ] ℂ
abbrev RealCoordinateIndex (n : ℕ) := Fin n × Bool

def bs (j : RealCoordinateIndex n) : E n := Pi.single j.1 (if j.2 then I else 1)
def co (j : RealCoordinateIndex n) : Cov n := Complex.ofRealCLM.comp ((if j.2 then Complex.imCLM else Complex.reCLM).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) j.1))
def cj (w : Cov n) : Cov n := Complex.conjCLE.toContinuousLinearMap.comp w
def dot (w w' : Cov n) : ℂ := ∑ j, w (bs j) * w' (bs j)
def con (w : Cov n) : Module.End ℂ (Ext (E n)) := ∑ j, w (bs j) • contract (bs j)
def om (n : ℕ) : Ext (E n) := ∑ k, ι (co (k, false)) * ι (co (k, true))
def lam : Module.End ℂ (Ext (E n)) := ∑ k, contract (bs (k, true)) * contract (bs (k, false))
def num (a : Ext (E n)) : Ext (E n) := ∑ j, ι (co j) * contract (bs j) a
def ip (a b : Ext (E n)) : ℂ := ∑ r ∈ Finset.range (2 * n + 1), (r.factorial : ℂ)⁻¹ * ∑ l : Fin r → RealCoordinateIndex n, conj (pair (.ofFn (bs ∘ l)) a) * pair (.ofFn (bs ∘ l)) b
def top (a : Ext (E n)) : ℂ := ip (om n ^ n) a
def Tight {κ : Type} [Fintype κ] (w : κ → Cov n) : Prop := ∀ i j, ∑ k, conj (w k (bs i)) * w k (bs j) = if i = j then 1 else 0
def mono {r : ℕ} (w : Fin r → Cov n) : Ext (E n) := (List.ofFn fun s => ι (w s)).prod

structure ExteriorInnerProductProperties (n : ℕ) : Prop where
  definite (a : Ext (E n)) : ip a a = 0 → a = 0
  ext (a : Ext (E n)) : (∀ l, pair l a = 0) → a = 0
  one (a : Ext (E n)) : ip 1 a = Ext.const a
  adj (w : Cov n) (a b) : ip (ι w * a) b = ip a (con (cj w) b)
  car (w w' : Cov n) (a) : con w (ι w' * a) = dot w w' • a - ι w' * con w a
  anti (w w' : Cov n) : con w * con w' = -(con w' * con w)
  tight {κ : Type} [Fintype κ] (w : κ → Cov n) : Tight w → ∀ a b,
    ip a b = ∑ r ∈ Finset.range (2 * n + 1), (r.factorial : ℂ)⁻¹ * ∑ l : Fin r → κ, ip a (mono (w ∘ l)) * ip (mono (w ∘ l)) b

structure St_top (n : ℕ) : Prop where
  central (a) : om n * a = a * om n
  lam_ι (w : Cov n) (a) : lam (ι w * a) = ι w * lam a - con (w.comp (I • .id ℝ _)) a
  lam_con (w : Cov n) : Commute lam (con w)
  adjointLefschetzKahlerFormMul (a) : lam (om n * a) = om n * lam a + (n : ℂ) • a - num a
  lam_pow (k : ℕ) : lam (om n ^ (k + 1)) = ((k + 1) * (n - k) : ℂ) • om n ^ k
  num_ι (w : Cov n) (a) : num (ι w * a) = ι w * a + ι w * num a
  num_lam (a : Ext (E n)) : num (lam a) = lam (num a) - (2 : ℂ) • lam a
  nil : (lam : Module.End ℂ (Ext (E n))) ^ (n + 1) = 0
  scaleKahlerForm (z : ℂ) : scale z (om n) = (z * conj z) • om n
  lam_scale (z : ℂ) (a : Ext (E n)) : lam (scale z a) = (z * conj z) • scale z (lam a)
  ne : top (om n ^ n) ≠ 0
  vol_mul (a) : om n ^ n * a = Ext.const a • om n ^ n
  line (a : Ext (E n)) : scale 2 a = (2 : ℂ) ^ (2 * n) • a → ∃ c : ℂ, a = c • om n ^ n
  top_map (T : E n →L[ℝ] E n) (a) : top (Ext.map T a) = T.det * top a
  top_con (w : Cov n) (a) : top (con w a) = 0
  top_comm (a b : Ext (E n)) : top (a * b) = top (scale (-1) b * a)
  trace : ∃ c : ℂ, ∀ a, Ext.const (lam a) = c * top (om n ^ (n - 1) * a)

structure Chart (n : ℕ) (X : Type) [TopologicalSpace X] where
  y : OpenPartialHomeomorph X (E n)
  T : X → E n ≃L[ℂ] E n

namespace Chart
variable {X : Type} [TopologicalSpace X] (c : Chart n X)
def B (t : E n) : E n →L[ℝ] E n := (c.T (c.y.symm t)).symm.toContinuousLinearMap.restrictScalars ℝ
def loc (a : X → Ext (E n)) (t : E n) : Ext (E n) := Ext.map (c.B t) (a (c.y.symm t))
end Chart

structure Kahler (n : ℕ) (X : Type) [TopologicalSpace X] : Type 1 where
  Ω : Subalgebra ℂ (X → Ext (E n))
  D : Module.End ℂ Ω
  chart : X → Chart n X
  mem (x) : x ∈ (chart x).y.source
  smooth (x) (a : Ω) : ContDiffOn ℝ ∞ ((chart x).loc a.1) (chart x).y.target
  d_eq (x) (a : Ω) : EqOn ((chart x).loc (D a).1) (Arakelov.Hodge.d ((chart x).loc a.1)) (chart x).y.target
  extend (x) (f : E n → ℂ) : ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ (chart x).y.target →
    (fun z => (chart x).y.source.indicator (f ∘ (chart x).y) z • (1 : Ext (E n))) ∈ Ω
  k : Ω
  k_eq (x) : k.1 x = om n
  closed : D k = 0
  frame : ∃ (m : ℕ) (w : X → Fin m → Cov n), (∀ x, Tight (w x)) ∧ ∀ i, (fun x => ι (w x i)) ∈ Ω

def lebesgueMeasureCoordinates (n : ℕ) : Measure (E n) := .map (fun t : RealCoordinateIndex n → ℝ => ∑ j, t j • bs j) volume
def size (m : RealCoordinateIndex n → ℤ) : ℝ := √(1 + ∑ j, (m j : ℝ) ^ 2)

namespace Kahler
variable {X : Type} [TopologicalSpace X] (M : Kahler n X)

def Fn (f : X → ℂ) : Prop := (fun x => f x • (1 : Ext (E n))) ∈ M.Ω
def df (f : X → ℂ) (x : X) : Cov n := (fderiv ℝ (f ∘ (M.chart x).y.symm) ((M.chart x).y x)).comp (((M.chart x).T x).toContinuousLinearMap.restrictScalars ℝ)
def IsType (p q : ℕ) (a : M.Ω) : Prop := ∀ z x, scale z (a.1 x) = (z ^ p * conj z ^ q) • a.1 x
def IsDeg (r : ℕ) (a : M.Ω) : Prop := ∀ x, scale 2 (a.1 x) = (2 : ℂ) ^ r • a.1 x

structure Local : Prop where
  mem (a) : (∀ x, ∃ o U, IsOpen U ∧ x ∈ (M.chart o).y.source ∧ (M.chart o).y x ∈ U ∧ ContDiffOn ℝ ∞ ((M.chart o).loc a) U) → a ∈ M.Ω
  cont {f} : M.Fn f → Continuous f
  d_fn {f} (h : M.Fn f) (x) : (M.D ⟨_, h⟩).1 x = ι (M.df f x)
  df_eq {f} (o) : M.Fn f → ∀ t ∈ (M.chart o).y.target, (M.df f ((M.chart o).y.symm t)).comp ((M.chart o).B t) = fderiv ℝ (f ∘ (M.chart o).y.symm) t
  comp {f} {F : ℂ → ℂ} : M.Fn f → (∀ x, ContDiffAt ℝ ∞ F (f x)) → M.Fn (F ∘ f) ∧ ∀ x, M.df (F ∘ f) x = (fderiv ℝ F (f x)).comp (M.df f x)
  unity (U : X → Set X) : (∀ x, U x ∈ nhds x) → ∃ (s : Finset X) (χ : X → X → ℝ), (∀ o ∈ s, M.Fn (χ o ·) ∧ tsupport (χ o) ⊆ U o) ∧ ∀ x, ∑ o ∈ s, χ o x ^ 2 = 1
  induction (P : M.Ω → Prop) : (∀ f (h : M.Fn f), P ⟨_, h⟩) → (∀ a b, P a → P b → P (a + b)) → (∀ f (h : M.Fn f) a, P a → P (M.D ⟨_, h⟩ * a)) → ∀ a, P a

structure Ops where
  S : ℂ → M.Ω →ₐ[ℂ] M.Ω
  Λ : Module.End ℂ M.Ω
  S_eq (z a x) : (S z a).1 x = scale z (a.1 x)
  Λ_eq (a x) : (Λ a).1 x = lam (a.1 x)
  con_mem (w : X → Cov n) (a : M.Ω) : (fun x => ι (w x)) ∈ M.Ω → (fun x => con (w x) (a.1 x)) ∈ M.Ω
  innerProductMem (a b : M.Ω) : M.Fn fun x => ip (a.1 x) (b.1 x)
  density (o) : ContDiffOn ℝ ∞ (fun t => ((M.chart o).B t).det) (M.chart o).y.target ∧ ∀ t, 0 < ((M.chart o).B t).det
  leibniz (a b) : M.D (a * b) = M.D a * b + S (-1) a * M.D b
  sq (a) : M.D (M.D a) = 0
  const (a x) : Ext.const ((M.D a).1 x) = 0
  turn (z a) : S z (M.D a) = (z.re : ℂ) • M.D (S z a) + (z.im : ℂ) • S I (M.D (S (-I) (S z a)))
  types : Submodule.span ℂ {a | ∃ p q, M.IsType p q a} = ⊤

def Dirac (Q : Module.End ℂ M.Ω) : Prop := ∀ f (h : M.Fn f) a x, (Q (⟨_, h⟩ * a)).1 x = f x • (Q a).1 x + ι (M.df f x) * a.1 x - con (M.df f x) (a.1 x)

def Packets (Q : Module.End ℂ M.Ω) : Prop := ∀ (y : RealCoordinateIndex n → X → ℝ) (θ : X → ℝ) (a : M.Ω), (∀ j, M.Fn (y j ·)) → M.Fn (θ ·) → (∀ x, θ x ≠ 0 → a.1 x = 0) →
  (∀ x, θ x = 0 → LinearIndependent ℝ fun j => M.df (y j ·) x) → ∀ r : ℕ, ∃ C : ℝ, ∀ m : RealCoordinateIndex n → ℤ, ∃ b b' : M.Ω, ∀ x, ‖ip (b.1 x) (b.1 x)‖ ≤ C ∧ ‖ip (b'.1 x) (b'.1 x)‖ ≤ C ∧
    ((size m : ℂ) ^ r * Complex.exp (2 * Real.pi * I * ∑ j, (m j : ℂ) * y j x)) • a.1 x = ((Q ^ r) b + b').1 x

structure Hodge : Prop where
  span (r a) : M.D a = 0 → M.IsDeg r a → a ∈ LinearMap.range M.D ⊔ .span ℂ {b | M.D b = 0 ∧ ∃ p q, p + q = r ∧ M.IsType p q b}
  dual (r a) : M.D a = 0 → M.IsDeg r a → a ∉ LinearMap.range M.D →
    ∃ p q b f, M.D b = 0 ∧ M.IsType p q b ∧ M.D f = 0 ∧ M.IsType 0 0 f ∧ f ≠ 0 ∧ b * a - f * M.k ^ n ∈ LinearMap.range M.D

variable [MeasurableSpace X] (μ : Measure X)

def inn (a b : M.Ω) : ℂ := ∫ x, ip (a.1 x) (b.1 x) ∂μ

structure Volume : Prop where
  finite : IsFiniteMeasure μ
  pos : μ.IsOpenPosMeasure
  chart (o) (f : X → ℂ) : Continuous f → tsupport f ⊆ (M.chart o).y.source → ∫ x, f x ∂μ = ∫ t in (M.chart o).y.target, ((M.chart o).B t).det • f ((M.chart o).y.symm t) ∂lebesgueMeasureCoordinates n
  stokes (a) : ∫ x, top ((M.D a).1 x) ∂μ = 0

structure Adjoint (O : M.Ops) (δ : Module.End ℂ M.Ω) : Prop where
  adj (a b) : M.inn μ (M.D a) b = M.inn μ a (δ b)
  dirac : M.Dirac (M.D + δ)
  vol : δ (M.k ^ n) = 0
  turn (z) : z ≠ 0 → Commute (O.S z).toLinearMap (M.D * δ + δ * M.D)
end Kahler

def Elliptic {V : Type} [AddCommGroup V] [Module ℂ V] (g : V → V → ℂ) (Q : Module.End ℂ V) : Prop := ∃ (J : Type) (w : J → V) (t : J → ℝ), (∀ i, 1 ≤ t i) ∧
  (∃ r : ℕ, Summable fun i => (t i ^ r)⁻¹) ∧ (∀ a b, HasSum (fun i => g a (w i) * g (w i) b) (g a b)) ∧
  (∀ c : J → ℂ, (∀ r : ℕ, ∃ C, ∀ i, t i ^ r * ‖c i‖ ≤ C) → ∃ u, ∀ a, HasSum (fun i => g a (w i) * c i) (g a u)) ∧
  ∀ r : ℕ, ∃ C, ∀ i, ∃ b b', ‖g b b‖ ≤ C ∧ ‖g b' b'‖ ≤ C ∧ (t i : ℂ) ^ r • w i = (Q ^ r) b + b'

def Always (P : ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X], Kahler n X → Prop) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (M : Kahler n X), ExteriorInnerProductProperties n → St_top n → P M

def St_local : Prop := Always fun M => M.Local
def St_ops : Prop := Always fun M => M.Local → Nonempty M.Ops
def St_volume : Prop := Always fun M => M.Local → M.Ops → ∃ μ, M.Volume μ
def St_adjoint : Prop := Always fun M => M.Local → ∀ O μ, M.Volume μ → ∃ δ, M.Adjoint μ O δ
def St_packets : Prop := Always fun M => M.Local → M.Ops → ∀ Q, M.Dirac Q → M.Packets Q
def St_frame : Prop := Always fun M => M.Local → M.Ops → ∀ μ Q, M.Volume μ → M.Packets Q → Elliptic (M.inn μ) Q
def St_fredholm : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Q : Module.End ℂ V), Q.IsSymmetric → Elliptic (fun a b => ⟪a, b⟫_ℂ) Q →
  ∀ a, ∃ h u, Q h = 0 ∧ a = h + Q u
def St_harmonic : Prop := St_fredholm → Always fun M => M.Local → ∀ O μ δ, M.Volume μ → M.Adjoint μ O δ → Elliptic (M.inn μ) (M.D + δ) → ∀ a, M.D a = 0 →
  ∃ (s : Finset (ℕ × ℕ)) (h : ℕ × ℕ → M.Ω), a - ∑ t ∈ s, h t ∈ LinearMap.range M.D ∧ ∀ t ∈ s, M.D (h t) = 0 ∧ δ (h t) = 0 ∧ M.IsType t.1 t.2 (h t) ∧ ∀ r, M.IsDeg r a → t.1 + t.2 = r
def St_hodge : Prop := St_local → St_ops → St_volume → St_adjoint → St_packets → St_frame → St_fredholm → St_harmonic → Always fun M => M.Hodge

end GeneralLinearForms.KahlerHodge
