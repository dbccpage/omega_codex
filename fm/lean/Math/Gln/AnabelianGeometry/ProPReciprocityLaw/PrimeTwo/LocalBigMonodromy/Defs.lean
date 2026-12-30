import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Mochizuki

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology PowerSeries Laplace Descent Density
open AnabelianReciprocityLaw.DeRham (LocalGroup act)
open Forms.Rigidity.MochizukiProPIsomorphism (IsCharacter IsGaussValuation RootSystem)
open scoped PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime]

def IsSidonFamily {ι A : Type} [Add A] (q : ι → A) : Prop := ∀ i j k l, q i + q l = q j + q k → i = j ∨ i = k

variable (p) in
structure GaussPointField where
  K : Type
  G : Type
  [field : NontriviallyNormedField K]
  [complete : CompleteSpace K]
  [ultrametric : IsUltrametricDist K]
  [charZero : CharZero K]
  [algebra : NormedAlgebra ℂ_[p] K]
  [group : Group G]
  [topology : TopologicalSpace G]
  [topologicalGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [disconnected : TotallyDisconnectedSpace G]
  [action : MulSemiringAction G K]
  norm_smul (g : G) (x : K) : ‖g • x‖ = ‖x‖
  continuous_smul (x : K) : Continuous fun g : G => g • x
  res : G →* LocalGroup p
  map_nhds : Filter.map res (𝓝 1) = 𝓝 1
  smul_algebraMap (g : G) (c : ℂ_[p]) : g • algebraMap ℂ_[p] K c = algebraMap ℂ_[p] K (act (res g) c)
  t : K
  smul_t (g : G) : g • t = t
  t_ne (c : ℂ_[p]) : t ≠ algebraMap ℂ_[p] K c
  kummer : G → ℂ_[p]
  continuous_kummer : Continuous kummer
  kummer_mul (g h : G) : kummer (g * h) = kummer g + cyclotomicValue (res g) * kummer h
  act_kummer (σ : LocalGroup p) (g : G) : act σ (kummer g) = kummer g
  ax : ∃ C > 0, ∀ H ≤ res.ker, ∀ x : K, ∀ δ > 0, (∀ g ∈ H, ‖g • x - x‖ ≤ δ) →
    ∃ y, (∀ g ∈ H, g • y = y) ∧ ‖x - y‖ ≤ C * δ
  tate (U : OpenSubgroup G) : ∃ C > 0, ∀ w x : K, ∀ δ > 0,
    (∀ g ∈ U, res g = 1 → g • w = w ∧ ‖g • x - x - kummer g • w‖ ≤ δ) → ‖w‖ ≤ C * δ
  twist (n : ℕ) (x : K) : n ≠ 0 → (∀ᶠ g in 𝓝 1, cyclotomicValue (res g) ^ n • g • x = x) → x = 0

namespace GaussPointField
attribute [instance] field complete ultrametric charZero algebra group topology topologicalGroup compact disconnected
  action

variable (D : GaussPointField p)

def geometric : Filter D.G := 𝓝 1 ⊓ 𝓟 D.res.ker

def const : PadicAlgCl p →+* D.K := (algebraMap ℂ_[p] D.K).comp (algebraMap (PadicAlgCl p) ℂ_[p])

def HasImage (c : D.G → D.K) (w : D.K) : Prop :=
  ∃ x : D.K, ∀ᶠ g in D.geometric, g • w = w ∧ g • x - x = c g - D.kummer g • w

def series (g : D.G) : D.K⟦X⟧ →+* D.K⟦X⟧ :=
  (rescale (algebraMap ℂ_[p] D.K (cyclotomicValue (D.res g)))).comp (PowerSeries.map (MulSemiringAction.toRingHom _ _ g))

structure Embedding {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] (t : Ω) (R : RootSystem p (PadicAlgCl p)) where
  hom : Ω →+* D.K
  hom_algebraMap (c : PadicAlgCl p) : hom (algebraMap _ Ω c) = D.const c
  hom_t : hom t = D.t
  isGauss : IsGaussValuation (PadicAlgCl p) t ((NormedField.toAbsoluteValue D.K).comp hom.injective)
  aut : D.G →* Ω ≃+* Ω
  hom_aut (g : D.G) (x : Ω) : hom (aut g x) = g • hom x
  eventually_aut_eq (x : Ω) : ∀ᶠ g in 𝓝 1, aut g x = x
  kummer_eq (g : D.G) : D.res g = 1 → ∃ a : ℤ_[p], D.kummer g = algebraMap ℚ_[p] _ a ∧
    ∀ n y, y ^ p ^ n = t → aut g y = R.pow n a • y

end GaussPointField

variable {P : Type} [Group P] [TopologicalSpace P] (Y : Curve p (PadicAlgCl p) P)

def KeepsFiltration (ψ : Character p P) : Prop := ∀ᶠ σ in 𝓝 1, ∀ β ∈ weightZero (localAut Y) ψ.ker, IsEigenclass ψ β →
  β ∘ localAut Y σ ∈ weightZero (localAut Y) ψ.ker

def IsScalarAt [IsTopologicalGroup P] (ψ : Character p P) : Prop :=
  ∀ n ∈ torelli Y, ∃ c : PadicAlgCl p, memberAction ψ n = c • 1

structure Leaf (r : ℕ) extends GaussPointField p where
  α₀ : P → ℂ_[p]
  α₁ : P → ℂ_[p]
  weight₀ : IsSemiInvariant (localAut Y) ⊤ (fun σ => (cyclotomicValue σ)⁻¹) α₀
  weight₁ : IsSemiInvariant (localAut Y) ⊤ (fun σ => (cyclotomicValue σ)⁻¹) α₁
  ne_zero : α₀ ≠ 0
  κ : Fin r → G → P
  cocycle : ∃ U : OpenSubgroup G, ∀ i, ContinuousOn (κ i) U ∧
    ∀ g ∈ U, ∀ h ∈ U, κ i (g * h) = κ i g * localAut Y (res g) (κ i h)
  exists_image (i : Fin r) (M : OpenNormalSubgroup P) (β : P → ℂ_[p]) : IsCharacter M.toSubgroup β →
    ∃ w, toGaussPointField.HasImage (fun g => algebraMap _ K (β (κ i g))) w ∧
      (w = 0 ↔ β ∈ weightZero (localAut Y) M.toSubgroup)
  q : Fin r → K
  isSidon : IsSidonFamily q
  image₀ (i : Fin r) : toGaussPointField.HasImage (fun g => algebraMap _ K (α₀ (κ i g))) (q i)
  image₁ (i : Fin r) : toGaussPointField.HasImage (fun g => algebraMap _ K (α₁ (κ i g))) (t * q i)

namespace Leaf
variable {Y} {r : ℕ} (L : Leaf Y r) (ψ θ : Character p P)

def ω (y : P) : L.K := algebraMap _ _ (L.α₁ y) - L.t * algebraMap _ _ (L.α₀ y)

def Contains : Prop := ∃ ε > 0, ∀ y, ‖L.ω y‖ ≤ ε → θ y = 1

def value (f : L.K⟦X⟧) : L.K := integral L.ω (fun y => L.const (θ y)) f

def character (y : P) : L.K⟦X⟧ := C (L.const (ψ y)) * expSeries (L.ω y)

def rational : Subring L.K⟦X⟧ := (Subring.closure (Set.range (L.character ψ))).topologicalClosure

structure IsCocycle (c : P → L.K⟦X⟧) : Prop where
  continuous : Continuous c
  map_mul (x y : P) : c (x * y) = c x + L.character ψ x * c y

structure IsRationalCocycle (c : P → L.K⟦X⟧) : Prop extends L.IsCocycle ψ c where
  mem (y : P) : c y ∈ L.rational ψ

def Cohomologous (c c' : P → L.K⟦X⟧) : Prop := ∃ b, ∀ y, c y = c' y + b * (L.character ψ y - 1)

def conj (g : L.G) (c : P → L.K⟦X⟧) (y : P) : L.K⟦X⟧ := L.series g (c ((localAut Y (L.res g))⁻¹ y))

structure Frame where
  y : P
  ne_one : ψ y ≠ 1
  z : Fin r → P
  mem_commutator (k : Fin r) : z k ∈ commutator P
  c : Fin r → P → L.K⟦X⟧
  isRational (k : Fin r) : L.IsRationalCocycle ψ (c k)
  apply_eq (k l : Fin r) : c l (z k) = if k = l then (L.character ψ y - 1) ^ 2 else 0
  expand {f : P → L.K⟦X⟧} : L.IsCocycle ψ f → ∀ x, (L.character ψ y - 1) ^ 2 * f x =
    ∑ k, f (z k) * c k x + (L.character ψ y - 1) * f y * (L.character ψ x - 1)

structure IsHodgeTateEvaluationForm (i : Fin r) (ρ : (P → L.K⟦X⟧) → L.K⟦X⟧) : Prop where
  map_add {c c'} : L.IsRationalCocycle ψ c → L.IsRationalCocycle ψ c' → ρ (c + c') = ρ c + ρ c'
  map_mul {a c} : a ∈ L.rational ψ → L.IsRationalCocycle ψ c → ρ (fun y => a * c y) = a * ρ c
  map_coboundary : ρ (fun y => L.character ψ y - 1) = 0
  map_conj {c} : L.IsRationalCocycle ψ c → ∀ᶠ g in 𝓝 1,
    cyclotomicValue (L.res g) • ρ (L.conj g c) = expSeries (L.ω (L.κ i g)) * L.series g (ρ c)
  isAnalytic {c} : L.IsRationalCocycle ψ c → IsAnalytic L.ω (ρ c)
  hasImage {c θ} : L.IsRationalCocycle ψ c → L.Contains θ →
    L.HasImage (fun g => L.value θ (c (L.κ i g))) (L.value θ (ρ c))
  eq_zero {c} : L.IsRationalCocycle ψ c → (∀ θ, L.Contains θ → L.value θ (ρ c) = 0) → ρ c = 0

structure IsOperator (D : (P → L.K⟦X⟧) → P → L.K⟦X⟧) : Prop where
  isCocycle {c} : L.IsCocycle ψ c → L.IsCocycle ψ (D c)
  map_add {c c'} : L.IsCocycle ψ c → L.IsCocycle ψ c' → D (c + c') = D c + D c'
  map_mul {c} (a) : L.IsCocycle ψ c → D (fun y => a * c y) = fun y => a * D c y
  map_coboundary : D (fun y => L.character ψ y - 1) = 0
  isAnalytic {c} (y) : L.IsRationalCocycle ψ c → IsAnalytic L.ω (D c y)
  map_conj : ∀ᶠ g in 𝓝 1, ∃ (u : L.K) (a : L.K⟦X⟧), ∀ c, L.IsCocycle ψ c →
    L.Cohomologous ψ (L.conj g (D c)) fun y => C u * D (L.conj g c) y + a * L.conj g c y

def IsScalar [IsTopologicalGroup P] : Prop :=
  ∀ n ∈ torelli Y, ∃ a, ∀ c, L.IsCocycle ψ c → L.Cohomologous ψ (c ∘ n) fun y => a * c y

def IsBig [IsTopologicalGroup P] : Prop := ∀ V : OpenSubgroup P, ∃ θ, L.Contains θ ∧ (∃ y ∈ V, (ψ * θ) y ≠ 1) ∧
  HasGram (adjoint (memberTrace (ψ * θ))) (r ^ 2 - 1) (torelli Y)

end Leaf
end MainClauses.AnabelianReciprocity.ProP.Two
