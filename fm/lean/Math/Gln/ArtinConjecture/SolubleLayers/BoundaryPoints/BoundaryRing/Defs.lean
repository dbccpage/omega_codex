import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryField

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology IsLocalRing P

variable {p : ℕ} [Fact p.Prime] {C σ T : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [Fintype σ] [CommRing T]

structure IsSteep (ξ : ℕ → Chars p σ) : Prop where
  tendsto : ∀ s, Tendsto (fun i => ‖coord (ξ i) s‖) atTop (𝓝 1)
  ne : ∀ m m' : σ → ℕ, m ≠ m' → ∀ᶠ i in atTop, ∏ s, ‖coord (ξ i) s‖ ^ m s ≠ ∏ s, ‖coord (ξ i) s‖ ^ m' s

def xi (z : Roots p) (k : σ → ℕ) (i : ℕ) : Chars p σ := z.θ (fun s => 1 / (p : ℚ_[p]) ^ (i * (k s + 1) + 1)) 0

def gauss {F : Type} [Norm F] (φ : Chars p σ → F) : ℝ := ⨆ χ, ‖φ χ‖

def mahler (m : σ →₀ ℕ) (g : Multiplicative (σ → ℤ_[p])) : PadicAlgCl p :=
  algebraMap ℚ_[p] _ ((m.prod fun s k => Ring.choose (g.toAdd s) k : ℤ_[p]) : ℚ_[p])

def IsMeasure {G : Type} [TopologicalSpace G] (μ : (G → PadicAlgCl p) →ₗ[PadicAlgCl p] C) : Prop :=
  ∀ φ, Continuous φ → ∀ r : ℝ, (∀ g, ‖φ g‖ ≤ r) → ‖μ φ‖ ≤ r

variable (T) in
structure Over (B : Boundary p C) where
  W : Subring C
  [isDVR : IsDiscreteValuationRing W]
  [complete : IsAdicComplete (maximalIdeal W) W]
  gen : ∃ s : Finset C, (∀ c ∈ s, B.j.IsIntegralElem c) ∧ W = Subring.closure (Set.range B.j ∪ s)
  e : ℕ
  str : MvPowerSeries (Fin e) W →+* T
  injective : Function.Injective str
  finite : str.Finite
  residue : ∀ a, ∃ w, ¬ IsUnit (a - str (.C w))

attribute [instance] Over.isDVR Over.complete

variable {B : Boundary p C} (O : Over T B)

@[ext] structure Over.Pt where
  hom : T →+* C
  lin : ∀ w, hom (O.str (.C w)) = w
  root : ∀ s, ∃ n : ℕ, (1 + hom (O.str (.X s))) ^ p ^ n = 1

instance : CoeFun O.Pt fun _ => T → C := ⟨fun x => x.hom⟩

instance : Algebra T (O.Pt → B.F) := (RingHom.pi fun x : O.Pt => (algebraMap C B.F).comp x.hom).toAlgebra

def Over.tens : Subalgebra T (O.Pt → B.F) := Algebra.adjoin T (Set.range fun w _ => B.wit w)

def Over.IsCoeff [IsLocalRing T] (g : O.Pt → B.F) : Prop :=
  ∃ u : ℕ → O.tens, (∀ n, u (n + 1) - u n ∈ maximalIdeal T ^ n • (⊤ : Submodule T O.tens)) ∧
    ∀ x, Tendsto (fun n => (u n).1 x) atTop (𝓝 (g x))

variable (σ) in
def Over.ring [IsLocalRing T] : Subring (O.Pt → Chars p σ → B.F) :=
  .closure {f | ∃ a : O.Pt → MvPowerSeries σ B.F, (∀ m, O.IsCoeff fun x => (a x).coeff m) ∧ f = fun x => ev (a x)}

variable {O}

def limitNorm (x : ℕ → O.Pt) (a : T) : ℝ := limUnder (hyperfilter ℕ) fun j => ‖x j a‖

def val (x : ℕ → O.Pt) (f : O.Pt → Chars p σ → B.F) : ℝ := limUnder (hyperfilter ℕ) fun j => gauss (f (x j))

def IsGeneric (x : ℕ → O.Pt) : Prop :=
  ∃ κ : ℕ → Chars p (Fin O.e), IsSteep κ ∧ ∀ j a, x j (O.str a) = ev (a.map O.W.subtype) (κ j)

end ArtinSoluble.D.BoundaryPointRing
