import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open Filter Topology Matrix MvPowerSeries

variable {p g : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) (ε : ℕ → ℂ_[p])

def Fixes (σ : ℂ_[p] ≃+* ℂ_[p]) : Prop := (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ x ∈ K, σ x = x

def FixesResidues (σ : ℂ_[p] ≃+* ℂ_[p]) : Prop :=
  (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ x ∈ integers K, ‖σ x - x‖ < 1

def IsRootSystem : Prop := ∀ n, IsPrimitiveRoot (ε n) (p ^ n) ∧ ε (n + 1) ^ p = ε n

def ofInt : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom

structure PeriodRing where
  B : Type
  [ring : NormedCommRing B]
  [algebra : NormedAlgebra K B]
  [ultrametric : IsUltrametricDist B]
  [normOne : NormOneClass B]
  [complete : CompleteSpace B]
  radius : ℝ
  radius_mem : radius ∈ Set.Ioo 0 1
  θ : B →ₐ[K] ℂ_[p]
  norm_θ : ∀ b, ‖θ b‖ ≤ ‖b‖
  A : Subring B
  isClosed : IsClosed (A : Set B)
  algebraMap_mem : ∀ x : K, ‖x‖ ≤ 1 → algebraMap K B x ∈ A
  norm_le : ∀ a ∈ A, ‖a‖ ≤ max radius ‖θ a‖
  exists_lift : ∀ x, ‖x‖ ≤ 1 → ∃ a ∈ A, θ a = x
  gal : (ℂ_[p] ≃+* ℂ_[p]) → B →ₐ[K] B
  gal_one : ∀ b, gal 1 b = b
  gal_mul : ∀ σ τ, FixesResidues K σ → FixesResidues K τ → ∀ b, gal (σ * τ) b = gal σ (gal τ b)
  norm_gal : ∀ σ, FixesResidues K σ → ∀ b, ‖gal σ b‖ ≤ ‖b‖
  gal_mem : ∀ σ, FixesResidues K σ → ∀ a ∈ A, gal σ a ∈ A ∧ ‖θ (gal σ a) - σ (θ a)‖ ≤ radius
  θ_gal : ∀ σ, Fixes K σ → ∀ b, θ (gal σ b) = σ (θ b)
  t : B
  tendsto_t : ∀ a : ℕ → B, (∀ n, a n ∈ A ∧ θ (a n) = ε n) →
    Tendsto (fun n => p ^ n • logAt K (a n)) atTop (𝓝 t)
  gal_t : ∀ σ, FixesResidues K σ → gal σ t = ofInt K (cyclotomicCharacter ℂ_[p] p σ) • t
  isRegular_t : IsRegular t
  pow_notMem : ∀ m : ℕ, t ^ m ∉ RingHom.ker θ ^ (m + 1)
  eq_smul_pow : ∀ (m : ℕ) (b : B),
    (∀ σ, Fixes K σ → gal σ b = ofInt K (cyclotomicCharacter ℂ_[p] p σ) ^ m • b) →
    ∃ c : K, b = c • t ^ m

attribute [instance] PeriodRing.ring PeriodRing.algebra PeriodRing.ultrametric PeriodRing.normOne
  PeriodRing.complete

def PeriodRingExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) (ε : ℕ → ℂ_[p]), p ≠ 2 →
    FiniteDimensional ℚ_[p] K → Normal ℚ_[p] K → IsRootSystem ε → Nonempty (PeriodRing K ε)

variable (F : ThetaLaw ℂ_[p] g)

structure Torsion where
  T : Submodule ℤ_[p] (Fin (g + g) → ℤ_[p])
  point : ℕ → T → Fin g → ℂ_[p]
  norm_lt : ∀ n t, ‖point n t‖ < 1
  point_zero : ∀ t, point 0 t = 0
  point_succ : ∀ n t, point (n + 1) (p • t) = point n t
  point_add : ∀ n s t i, point n (s + t) i = evalAt (Sum.elim (point n s) (point n t)) (F.add i)
  weil : ∀ (n : ℕ) (s t : T), ∃ ϑ : ℤ × ℤ → ℂ_[p], (∀ v, ϑ v ≠ 0) ∧ ϑ 0 = 1 ∧
    (∀ v w, ϑ (v + w) * ϑ (v - w) = ϑ v ^ 2 * ϑ w ^ 2 * evalAt
      (Sum.elim (point n (v.1 • s + v.2 • t)) (point n (w.1 • s + w.2 • t))) F.parallelogram) ∧
    ϑ (p ^ n, 1) * ϑ (1, 0) * ϑ (0, p ^ n) = ϑ (1, p ^ n) * ϑ (0, 1) * ϑ (p ^ n, 0) *
      ε n ^ (PadicInt.toZModPow n (s.1 ⬝ᵥ Family.riemannForm ℤ_[p] g *ᵥ t.1)).val

variable {K ε F} in
structure IsPeriodMap (P : PeriodRing K ε) (D : Torsion ε F) (period : D.T → Fin (g + g) → P.B) :
    Prop where
  map_add : ∀ s t, period (s + t) = period s + period t
  map_smul : ∀ (c : ℤ_[p]) t, period (c • t) = ofInt K c • period t
  legendre : ∀ s t : D.T, period s ⬝ᵥ Family.riemannForm P.B g *ᵥ period t =
    ofInt K (s.1 ⬝ᵥ Family.riemannForm ℤ_[p] g *ᵥ t.1) • P.t
  gal : ∀ σ s t, Fixes K σ → (∀ n, σ ∘ D.point n s = D.point n t) → P.gal σ ∘ period s = period t
  tendsto : ∀ σ t i, FixesResidues K σ →
    Tendsto (fun n => p ^ n • evalAt (σ ∘ D.point n t) (F.quasiLog i)) atTop
      (𝓝 (P.θ (P.gal σ (period t i))))
  natural : ∀ (φ : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (M : Matrix (Fin (g + g)) (Fin (g + g)) K)
    (r : ℝ) (s t : D.T), (∀ i, constantCoeff (φ i) = 0 ∧ HasCoeffsIn (integers K) (φ i)) →
    (∀ i, IsBounded (subst φ (F.quasiLog i) - ∑ j, (M i j : ℂ_[p]) • F.quasiLog j)) → r < 1 →
    (∀ n i, ‖evalAt (D.point n s) (φ i) - D.point n t i‖ ≤ r) →
    ∀ i, period t i = ∑ j, M i j • period s j

def PeriodMapExists : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) (ε : ℕ → ℂ_[p])
    (F : ThetaLaw ℂ_[p] g) (P : PeriodRing K ε) (D : Torsion ε F), IsRootSystem ε →
    F.IsOver (integers K) → ∃ period, IsPeriodMap P D period

end MainClauses.AnabelianReciprocity.ProP.Comparison
