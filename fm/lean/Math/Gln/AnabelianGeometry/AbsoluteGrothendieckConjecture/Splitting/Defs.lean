import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.WeightTowerSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def evA {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : ℂ_[p] := MvPowerSeries.constantCoeff (shift p ζ f)
def Lev (h k : ℕ) : Set (Fin h → ℂ_[p]) := {ζ | ∀ i, ζ i ^ p ^ k = 1}

structure ChainFormData where
  h : ℕ
  R : ℕ
  δ : Fin R → Fin h → ℤ_[p]
  ρ : Fin R → padicIntMvPowerSeries p h
  B : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)
  J : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)

variable {p}
namespace ChainFormData
variable (A : ChainFormData p)
abbrev P : Type := Fin A.R → padicIntMvPowerSeries p A.h
def d (z : A.P) : padicIntMvPowerSeries p A.h := dZ p A.δ z
def b (z w : A.P) : padicIntMvPowerSeries p A.h := (fun j => inv p A.h (w j)) ⬝ᵥ (A.B *ᵥ z)
def Nil (z : A.P) : Prop := ∃ c : padicIntMvPowerSeries p A.h, z = c • A.ρ
def Ok : Prop := (∀ a : Fin A.h → ℤ_[p], ∃ c : Fin A.R → ℤ_[p], a = ∑ r, c r • A.δ r) ∧ IsUnit A.B.det ∧
  (∀ w, A.b A.ρ w = inv p A.h (A.d w)) ∧ (∀ v, A.b v A.ρ = -A.d v) ∧
  (∀ v w, A.b v w + inv p A.h (A.b w v) = -(A.d v * inv p A.h (A.d w))) ∧ A.ρ ∈ A.J ∧ ∀ z ∈ A.J, A.d z = 0
def rad : Submodule (padicIntMvPowerSeries p A.h) A.P := A.J ⊓ Submodule.span (padicIntMvPowerSeries p A.h) {v | ∀ w ∈ A.J, A.b v w = 0}
def kg : ℕ := Module.finrank (padicIntMvPowerSeries p A.h) A.J - Module.finrank (padicIntMvPowerSeries p A.h) A.rad
def dz (ζ : Fin A.h → ℂ_[p]) : Fin A.R → ℂ_[p] := fun r => ev p ζ (th p (A.δ r) - 1)
def ρz (ζ : Fin A.h → ℂ_[p]) : Fin A.R → ℂ_[p] := fun r => ev p ζ (A.ρ r)
def bz (ζ : Fin A.h → ℂ_[p]) (v w : Fin A.R → ℂ_[p]) : ℂ_[p] := w ⬝ᵥ (A.B.map (ev p ζ) *ᵥ v)
def SpanOfValuesAt (ζ : Fin A.h → ℂ_[p]) : Submodule ℂ_[p] (Fin A.R → ℂ_[p]) :=
  Submodule.span ℂ_[p] {v | ∃ z ∈ A.J, v = fun r => ev p ζ (z r)}
def orthogonalComplementAt (ζ : Fin A.h → ℂ_[p]) : Submodule ℂ_[p] (Fin A.R → ℂ_[p]) :=
  Submodule.span ℂ_[p] {v | ∀ w ∈ A.SpanOfValuesAt ζ⁻¹, A.bz ζ v w = 0}
def radicalAt (ζ : Fin A.h → ℂ_[p]) : Submodule ℂ_[p] (Fin A.R → ℂ_[p]) := A.SpanOfValuesAt ζ ⊓ A.orthogonalComplementAt ζ
def kz (ζ : Fin A.h → ℂ_[p]) : ℕ := Module.finrank ℂ_[p] (A.SpanOfValuesAt ζ) - Module.finrank ℂ_[p] (A.radicalAt ζ)

variable (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
def EigR (ζ : Fin A.h → ℂ_[p]) (k : ℤ) (a : Fin A.R → ℂ_[p]) : Prop := a ⬝ᵥ A.ρz ζ = 0 ∧
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ ∀ σ ∈ H, ∀ z : Fin A.R → ℂ_[p],
    A.dz ζ ⬝ᵥ z = 0 → (a ᵥ* (U σ).map (ev p ζ)) ⬝ᵥ z =
      chi p (σ : padicAbsGaloisGroup p) ^ k * ((fun r => (σ : padicAbsGaloisGroup p) • a r) ⬝ᵥ z)
open Classical in
def HasWeightBasisAt (s : ℤ → ℕ) (ζ : Fin A.h → ℂ_[p]) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Fin A.R → ℂ_[p]) (k : Fin m → ℤ) (I : Finset (Fin m)),
    (∀ i, A.EigR act U ζ (k i) (a i)) ∧
    (∀ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), ∑ i, c i • a i = e • A.dz ζ → c = 0) ∧
    (∀ x, x ⬝ᵥ A.ρz ζ = 0 → ∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), x = ∑ i, c i • a i + e • A.dz ζ) ∧
    (∀ w : ℤ, (Finset.univ.filter fun i => k i = w).card =
      s w + if ζ = 1 then (if w = 0 then 1 else 0) + (if w = 1 then 1 else 0) else 0) ∧
    (∀ x : Fin A.R → ℂ_[p], (∀ z ∈ A.SpanOfValuesAt ζ, x ⬝ᵥ z = 0) ↔
      ∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), (∀ i ∉ I, c i = 0) ∧ x = ∑ i, c i • a i + e • A.dz ζ) ∧
    (∀ i, k i = 1 → i ∈ I) ∧ ∀ i ∈ I, 0 ≤ k i
def Act0 (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) : Prop :=
  OpenSubgroupModule.Sen p act N U T ∧ (∀ σ ∈ act.G, ∀ x, A.d (auxiliaryActionDatum p act U σ x) = openActionSubst p act σ (A.d x)) ∧
  (∀ σ ∈ act.G, auxiliaryActionDatum p act U σ A.ρ = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) : padicIntMvPowerSeries p A.h) • A.ρ) ∧
  (∀ σ ∈ act.G, ∀ v w, A.d v = 0 → A.d w = 0 → A.b (auxiliaryActionDatum p act U σ v) (auxiliaryActionDatum p act U σ w) =
    MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * openActionSubst p act σ (A.b v w)) ∧
  (∀ ζ, Tor p ζ → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ ∀ σ ∈ H,
    ∀ v w : Fin A.R → ℂ_[p], A.dz ζ ⬝ᵥ v = 0 → A.dz ζ⁻¹ ⬝ᵥ w = 0 →
      A.bz ζ ((U σ).map (ev p ζ) *ᵥ v) ((U σ).map (ev p ζ⁻¹) *ᵥ w) = chi p (σ : padicAbsGaloisGroup p) * A.bz ζ v w) ∧
  ∀ σ ∈ act.G, ∀ z ∈ A.J, auxiliaryActionDatum p act U σ z ∈ A.J
def Gal (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ) : Prop :=
  A.Ok ∧ A.Act0 act U N T ∧ {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧ 1 ≤ s 0 ∧
    ∀ ζ, Tor p ζ → A.HasWeightBasisAt act U s ζ
def Plus : Prop := (∀ (w : ℤ) (c : Fin A.h → ℂ_[p]), WtF p act w c → c ≠ 0 → 1 ≤ w) ∧
  ∀ x : Fin A.R → ℂ_[p], (∃ c : Fin A.h → ℂ_[p], x = fun r => form c (A.δ r)) ↔
    (∀ z ∈ A.SpanOfValuesAt 1, x ⬝ᵥ z = 0) ∧ ∀ z ∈ A.orthogonalComplementAt 1, x ⬝ᵥ z = 0
def Clean : Prop := (∀ (w : ℤ) (c : Fin A.h → ℂ_[p]), WtF p act w c → c ≠ 0 → 0 ≤ w) ∧
  (∀ x, A.EigR act U 1 1 x → ∃ c : Fin A.h → ℂ_[p], x = fun r => form c (A.δ r)) ∧
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : Fin A.h → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ act.G →
    (∀ σ ∈ H, acZ p act σ a = a) → a = 0

def Proj : Prop := ∃ c : ℕ, ∀ y, A.d y = 0 → ∃ z, (∃ a : padicIntMvPowerSeries p A.h, a ≠ 0 ∧ a • z ∈ A.J) ∧
  ∀ w ∈ A.J, A.b ((p : padicIntMvPowerSeries p A.h) ^ c • y - z) w = 0
def Spl (r : ℕ) : Prop :=
  4 ≤ A.h ∧ Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1 ∧ (∀ z ∈ A.J, (∀ w ∈ A.J, A.b z w = 0) → A.Nil z) ∧
  ∃ (c : ℕ) (E : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P), (∀ y, A.d (E y) = 0) ∧ E A.ρ = 0 ∧
    (∀ y, E (E y) = (p : padicIntMvPowerSeries p A.h) ^ c • E y) ∧ (∀ y z, A.b (E y) z = A.b y (E z)) ∧
    (∀ y, ∃ a : padicIntMvPowerSeries p A.h, a ≠ 0 ∧ a • E y ∈ A.J) ∧ (∀ z ∈ A.J, A.Nil (E z - (p : padicIntMvPowerSeries p A.h) ^ c • z)) ∧
    ∀ z, A.d z = 0 → (∀ w ∈ A.J, A.b z w = 0) → E z = 0
def WedgeDeterminantFactorisation (r : ℕ) (m : Fin r → A.P) (a : padicIntMvPowerSeries p A.h) (lam : (Fin (r + 1) → Fin A.R) → padicIntMvPowerSeries p A.h)
    (g : padicIntMvPowerSeries p A.h) : Prop :=
  (∀ i, m i ∈ A.J) ∧ a ≠ 0 ∧ g ≠ 0 ∧
  (∀ I, (Matrix.of fun i j => (Fin.cons A.ρ m : Fin (r + 1) → A.P) i (I j)).det = a * lam I) ∧
  (∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ I, ¬ π ∣ lam I) ∧
  (Matrix.of fun i j => A.b (m i) (m j)).det = a * inv p A.h a * g
end ChainFormData

variable (p)
def WtU {h : ℕ} (u : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (ζ : Fin h → ℂ_[p]) (γ : ℤ) : Prop :=
  ∃ (H : Subgroup (padicInertiaSubgroup p)) (x : ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ x ≠ 0 ∧
    ∀ σ ∈ H, ev p ζ (u σ) * (σ : padicAbsGaloisGroup p) • x = chi p (σ : padicAbsGaloisGroup p) ^ γ * x

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def Sys (W : Subgroup F) (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → W) : Prop :=
  SurfSys p W g (fun i => s (ProPSurfaceGroupDuality.ga i)) (fun i => s (ProPSurfaceGroupDuality.gb i))
def Chr (W : Subgroup F) {h : ℕ} (ab : F → Fin h → ℤ_[p]) (ψ : W →* (padicIntMvPowerSeries p h)ˣ) : Prop :=
  (∀ i, IsHom p W fun y => ab y i) ∧ (∀ a : Fin h → ℤ_[p], ∃ v ∈ W, ab v = a) ∧
    ∀ v : W, (ψ v : padicIntMvPowerSeries p h) = th p (ab v)
def eG (g : ℕ) : ProPSurfaceGroupDuality.Gen g 0 ≃ Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) := Fintype.equivFin _
def IsChainOf₂ {W : Subgroup F} {g h : ℕ} (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ψ : W →* (padicIntMvPowerSeries p h)ˣ) (y : W)
    (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) : Prop :=
  ∀ φ : W → padicIntMvPowerSeries p h, ProPSurfaceGroupDuality.IsCoc ψ φ → φ y = ∑ r, φ (s ((eG g).symm r)) * k r
def al {W : Subgroup F} {g h : ℕ} (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ab : F → Fin h → ℤ_[p]) (ψ : W →* (padicIntMvPowerSeries p h)ˣ)
    (N : Subgroup F) : ChainFormData p where
  h := h
  R := Fintype.card (ProPSurfaceGroupDuality.Gen g 0)
  δ := fun r => ab (s ((eG g).symm r))
  ρ := fun r => ProPSurfaceGroupDuality.rho (ψ ∘ s) ((eG g).symm r)
  B := Matrix.reindex (eG g) (eG g) (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s))
  J := Submodule.span (padicIntMvPowerSeries p h) {k | ∃ y : W, (y : F) ∈ N ∧ IsChainOf₂ p s ψ y k}
def FormsVanishingOn (M N : Subgroup F) : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M) :=
  Submodule.span ℂ_[p] {φ | ∀ y : M, (y : F) ∈ N → (φ : M → ℂ_[p]) y = 0}
def Rad (M N : Subgroup F) : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M) :=
  Submodule.span ℂ_[p] {φ | φ ∈ FormsVanishingOn p M N ∧ ∀ φ' ∈ FormsVanishingOn p M N, ∀ (g : ℕ) (a b : Fin g → M), SurfSys p M g a b →
    ∑ i, ((φ : M → ℂ_[p]) (a i) * (φ' : M → ℂ_[p]) (b i) - (φ : M → ℂ_[p]) (b i) * (φ' : M → ℂ_[p]) (a i)) = 0}
def kap (M N : Subgroup F) : ℕ :=
  Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p M) - Module.finrank ℂ_[p] (FormsVanishingOn p M N) - Module.finrank ℂ_[p] (Rad p M N)
end

end
end AbsoluteGrothendieck.WeightTowerSplitting
