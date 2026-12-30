import Mathlib

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

def dzBar (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

structure Surf where
  C : Type
  [top : TopologicalSpace C]
  [sep : T2Space C]
  [cpt : CompactSpace C]
  [conn : ConnectedSpace C]
  [chart : ChartedSpace ℂ C]
  [mf : IsManifold 𝓘(ℂ) ω C]

attribute [instance] Surf.top Surf.sep Surf.cpt Surf.conn Surf.chart Surf.mf

namespace Surf
variable (S : Surf)

instance : MeasurableSpace S.C := borel _
instance : BorelSpace S.C := ⟨rfl⟩

def loc (P : S.C) : ℂ → S.C := (chartAt ℂ P).symm

def pt (P : S.C) : ℂ := chartAt ℂ P P

structure Param (ψ : ℂ → S.C) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  inj : InjOn ψ U
  cont : ContinuousOn ψ U
  an : ∀ z ∈ U, AnalyticAt ℂ (chartAt ℂ (ψ z) ∘ ψ) z

def jac (ψ : ℂ → S.C) (z : ℂ) : ℂ := deriv (chartAt ℂ (ψ z) ∘ ψ) z

def pull (p q : ℤ) (a : S.C → ℂ) (ψ : ℂ → S.C) (z : ℂ) : ℂ := a (ψ z) * S.jac ψ z ^ p * conj (S.jac ψ z) ^ q

def rd (p q : ℤ) (a : S.C → ℂ) (P : S.C) : ℂ → ℂ := S.pull p q a (S.loc P)

def del (q : ℤ) (a : S.C → ℂ) (P : S.C) : ℂ := dz (S.rd 0 q a P) (S.pt P)

def delBar₂ (p : ℤ) (a : S.C → ℂ) (P : S.C) : ℂ := dzBar (S.rd p 0 a P) (S.pt P)

def SmoothAt (p q : ℤ) (a : S.C → ℂ) (P : S.C) : Prop := ∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ ∞ (S.rd p q a P) z

def HolAt (p : ℤ) (a : S.C → ℂ) (P : S.C) : Prop := AnalyticAt ℂ (S.rd p 0 a P) (S.pt P)

def IsMeromorphicTensorAt (p : ℤ) (a : S.C → ℂ) (P : S.C) : Prop := MeromorphicAt (S.rd p 0 a P) (S.pt P)

def ord (p : ℤ) (a : S.C → ℂ) (P : S.C) : WithTop ℤ := meromorphicOrderAt (S.rd p 0 a P) (S.pt P)

def IsBase (b : S.C → S.C) : Prop := (range b).Finite ∧
  ∀ Q, MeasurableSet (b ⁻¹' {Q}) ∧ closure (b ⁻¹' {Q}) ⊆ (chartAt ℂ Q).source

def base : S.C → S.C := @Classical.epsilon _ ⟨id⟩ S.IsBase

def area : Measure S.C :=
  Measure.sum fun Q => (volume.restrict (chartAt ℂ Q '' (S.base ⁻¹' {Q}))).map
    fun z => open Classical in if z ∈ (chartAt ℂ Q).target then S.loc Q z else Q

def dens (h : S.C → ℂ) (P : S.C) : ℂ := S.rd 1 1 h (S.base P) (chartAt ℂ (S.base P) P)

def int (h : S.C → ℂ) : ℂ := ∫ P, S.dens h P ∂S.area

def nsq (a : S.C → ℂ) : ℝ := (S.int fun P => a P * conj (a P)).re

def energy (ν : S.C → ℂ) : ℝ := sInf (S.nsq '' {a | (∀ P, S.SmoothAt 1 0 a P) ∧ S.delBar₂ 1 a = ν})

end Surf

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

def sy (x y : W) : ℝ := (⟪x, y⟫_ℂ).im

def Principal (Λ : AddSubgroup W) : Prop := DiscreteTopology Λ ∧ ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ∃ n : ℤ, sy x y = n

def Splits (Λ : AddSubgroup W) (K : Submodule ℂ W) : Prop := ∀ l ∈ Λ, K.starProjection l ∈ Λ

def Product (Λ : AddSubgroup W) : Prop := ∃ K : Submodule ℂ W, K ≠ ⊥ ∧ K ≠ ⊤ ∧ Splits Λ K

structure Curve (Λ : AddSubgroup W) extends Surf where
  lf : C → ℂ → W
  an : ∀ P, AnalyticAt ℂ (lf P) (toSurf.pt P)
  glue : ∀ P, ∀ᶠ z in 𝓝 (toSurf.pt P), lf P z - lf (toSurf.loc P z) (toSurf.pt (toSurf.loc P z)) ∈ Λ

namespace Curve
variable {Λ : AddSubgroup W} (c : Curve Λ)

def x (P : c.C) : W := c.lf P (c.pt P)

def vel (P : c.C) : W := deriv (c.lf P) (c.pt P)

def form (w : W) (P : c.C) : ℂ := ⟪w, c.vel P⟫_ℂ

def mu (P : c.C) : ℂ := (‖c.vel P‖ ^ 2 : ℝ)

def gram (v w : W) : ℂ := c.int fun P => c.form v P * conj (c.form w P)

def image : Set W := {y | ∃ P, y - c.x P ∈ Λ}

def MinimalIn (K : Submodule ℂ W) : Prop := ∀ v w, c.gram v w = ⟪v, K.starProjection w⟫_ℂ

def Minimal : Prop := ∀ v w, c.gram v w = ⟪v, w⟫_ℂ

end Curve

def Jac (Λ : AddSubgroup W) : Prop := ∃ c : Curve Λ, c.Minimal

structure Cycle (Λ : AddSubgroup W) where
  n : ℕ
  c : Fin n → Curve Λ
  K : Fin n → Submodule ℂ W
  ne : ∀ v, K v ≠ ⊥
  sum : ∀ w, ∑ v, (K v).starProjection w = w
  splits : ∀ v, Splits Λ (K v)
  min : ∀ v, (c v).MinimalIn (K v)

def Sec (Λ : AddSubgroup W) (n : ℕ) (χ s : W → ℂ) : Prop :=
  ∀ l ∈ Λ, ‖χ l‖ = 1 ∧ ∀ x, s (x + l) = χ l * exp (π * I * n * sy l x) * s x

def Hol (n : ℕ) (s : W → ℂ) : Prop := Differentiable ℂ fun z : W => exp (π * n * (‖z‖ ^ 2 : ℝ) / 2) * s z

def Theta (Λ : AddSubgroup W) (s : W → ℂ) : Prop := (∃ χ, Sec Λ 1 χ s) ∧ Hol 1 s ∧ s ≠ 0 ∧ ∀ x, s (-x) = s x

def Sym (Λ : AddSubgroup W) (Z : Set W) : Prop :=
  ∀ y : Fin (Module.finrank ℂ W - 1) → W, (∀ i, y i ∈ Z) →
    ∃ y' : Fin (Module.finrank ℂ W - 1) → W, (∀ i, y' i ∈ Z) ∧ ∑ i, y i + ∑ i, y' i ∈ Λ

variable (W) in
structure Fam (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] where
  D : Set B
  z : B → W →L[ℝ] W
  M : B → W →L[ℂ] W
  ℓ : W →L[ℝ] W →L[ℂ] ℂ
  isOpen : IsOpen D
  conn : IsPreconnected D
  an : ∀ x, AnalyticOnNhd ℂ (z · x) D
  cont : ContinuousOn M D
  symp : ∀ b ∈ D, ∀ x y, sy (M b (z b x)) (M b (z b y)) = sy x y
  gauge : ∀ b ∈ D, ∀ x y, ℓ x (z b y) - ℓ y (z b x) = -(π * I * sy x y)

namespace Fam
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (F : Fam W B) (Λ : AddSubgroup W)

def U (b : B) : W →L[ℝ] W := ((F.M b).restrictScalars ℝ).comp (F.z b)

def lat (b : B) : AddSubgroup W := Λ.map (F.U b).toLinearMap.toAddMonoidHom

def flat (n : ℕ) (ϑ : B × W → ℂ) (b : B) (x : W) : ℂ := exp (n * F.ℓ x (F.z b x)) * ϑ (b, F.z b x)

def IsSec (n : ℕ) (χ : W → ℂ) (ϑ : B × W → ℂ) : Prop :=
  AnalyticOnNhd ℂ ϑ (F.D ×ˢ univ) ∧ ∀ b ∈ F.D, Sec Λ n χ (F.flat n ϑ b)

def Fibre (b : B) (Z : Set W) : Prop := ∃ c : Curve (F.lat Λ b), c.Minimal ∧ Z = F.U b ⁻¹' c.image

structure Thetas where
  ϑ : B × W → ℂ
  sec : ∃ χ, F.IsSec Λ 1 χ ϑ
  ne : ∀ b ∈ F.D, ∃ z, ϑ (b, z) ≠ 0
  even : ∀ b z, ϑ (b, -z) = ϑ (b, z)
  n : ℕ
  pos : 0 < n
  N : ℕ
  f : Fin N → B × W → ℂ
  isSection₂ : ∃ χ, ∀ j, F.IsSec Λ n χ (f j)
  free : ∀ b ∈ F.D, ∀ z, (fun j => f j (b, z)) ≠ 0
  inj : ∀ b ∈ F.D, ∀ x y, (∃ r : ℂ, ∀ j, f j (b, F.z b x) = r * f j (b, F.z b y)) → x - y ∈ Λ
  immersion₂ : ∀ b ∈ F.D, ∀ z v (r : ℂ), (∀ j, fderiv ℂ (fun w => f j (b, w)) z v = r * f j (b, z)) → v = 0
  d : ℕ
  pts : Finset W
  eqs : ∀ b ∈ F.D, ∀ w : Fin N → ℂ, (∀ P : MvPolynomial (Fin N) ℂ, P.IsHomogeneous d →
    (∀ x ∈ pts, P.eval (fun j => f j (b, F.z b x)) = 0) → P.eval w = 0) ↔ ∃ z, ∃ r : ℂ, ∀ j, w j = r * f j (b, z)

end Fam

def img (T : W →L[ℝ] W) (Λ : AddSubgroup W) : AddSubgroup W := Λ.map T.toLinearMap.toAddMonoidHom

def Symp (T : W →L[ℝ] W) : Prop := ∀ x y, sy (T x) (T y) = sy x y

def Curve.map {Λ Λ' : AddSubgroup W} (c : Curve Λ) (u : W →L[ℂ] W) (w : W) (h : ∀ l ∈ Λ, u l ∈ Λ') : Curve Λ' where
  toSurf := c.toSurf
  lf P z := u (c.lf P z) + w
  an P := ((u.analyticAt _).comp (c.an P)).add analyticAt_const
  glue P := (c.glue P).mono fun z hz => by simpa [← map_sub] using h _ hz

def HasTheta : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W), Principal Λ → ∃ s, Theta Λ s

end AbcNumberFields.Torelli
