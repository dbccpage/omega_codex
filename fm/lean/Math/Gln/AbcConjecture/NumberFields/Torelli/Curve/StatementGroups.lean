import Gln.AbcConjecture.NumberFields.Torelli.Curve.DivisorSystems

set_option linter.unusedVariables false
noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real
open Module (finrank)

class PushforwardLemmas : Prop where
  Surf_push_int : ∀ {S : Surf} {h : S.C → ℂ} {x : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) (hi : S.AreaIntegrable h),
    Integrable (fun t : ℂ => ∑ᶠ P ∈ x ⁻¹' {t}, h P / (‖S.del 0 x P‖ ^ 2 : ℝ)) ∧
      S.int h = ∫ t : ℂ, ∑ᶠ P ∈ x ⁻¹' {t}, h P / (‖S.del 0 x P‖ ^ 2 : ℝ)
  Surf_push_lintegral : ∀ {S : Surf} {h : S.C → ℂ} {x : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) (hm : AEStronglyMeasurable (S.dens h) S.area) {V : Set ℂ} (hV : MeasurableSet V),
    ∫⁻ P in x ⁻¹' V, ‖S.dens h P‖ₑ ∂S.area =
      ∫⁻ t in V, ∑ᶠ P ∈ x ⁻¹' {t}, ‖h P / (‖S.del 0 x P‖ ^ 2 : ℝ)‖ₑ

class UptoPush : Prop where
  this : PushforwardLemmas

attribute [instance] UptoPush.this

def PushforwardLemmasOf : Prop := PushforwardLemmas

class SurfaceIsoLemmas : Prop where
  Surf_IsIso_symm : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ),
    S'.IsIso S σ.symm
  Surf_IsIso_pull_back : ∀ {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ} (hψ : S.Param ψ U) {z : ℂ} (hz : z ∈ U),
    S.pull p q (S.back S' σ p q a') ψ z = S'.pull p q a' (σ ∘ ψ) z
  Surf_IsIso_back_back : ∀ {S : Surf} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S'.back S σ.symm p q (S.back S' σ p q a') = a'
  Surf_IsIso_back_zero : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.back S' σ 0 0 a' = fun P => a' (σ P)
  Surf_IsIso_back_mul : ∀ {S : Surf} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ} {b' : S'.C → ℂ} {p' : ℤ} {q' : ℤ},
    S.back S' σ (p + p') (q + q') (fun Q => a' Q * b' Q) =
    fun P => S.back S' σ p q a' P * S.back S' σ p' q' b' P
  Surf_IsIso_holAt_iff : ∀ {S : Surf} {P : S.C} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.HolAt p (S.back S' σ p 0 a') P ↔ S'.HolAt p a' (σ P)
  Surf_IsIso_meromorphicAt_iff : ∀ {S : Surf} {P : S.C} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.IsMeromorphicTensorAt p (S.back S' σ p 0 a') P ↔ S'.IsMeromorphicTensorAt p a' (σ P)
  Surf_IsIso_ord_eq : ∀ {S : Surf} {P : S.C} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.ord p (S.back S' σ p 0 a') P = S'.ord p a' (σ P)
  Surf_IsIso_contDiffAt_iff : ∀ {S : Surf} {P : S.C} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ} {n : ℕ},
    S.SurfaceContDiffAt n p q (S.back S' σ p q a') P ↔ S'.SurfaceContDiffAt n p q a' (σ P)
  Surf_IsIso_smoothAt_iff : ∀ {S : Surf} {P : S.C} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.SmoothAt p q (S.back S' σ p q a') P ↔ S'.SmoothAt p q a' (σ P)
  Surf_IsIso_del_back : ∀ {S : Surf} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.del q (S.back S' σ 0 q a') = S.back S' σ 1 q (S'.del q a')
  Surf_IsIso_delBar_pullback : ∀ {S : Surf} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.delBar₂ p (S.back S' σ p 0 a') = S.back S' σ p 1 (S'.delBar₂ p a')

class UptoIso : Prop where
  prev : UptoPush
  this : SurfaceIsoLemmas

attribute [instance] UptoIso.prev UptoIso.this

def SurfaceIsoLemmasOf : Prop := ∀ [UptoPush], SurfaceIsoLemmas

class SurfaceIsoIntegralLemmas : Prop where
  Surf_IsIso_integrable_iff : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.AreaIntegrable (S.back S' σ 1 1 a') ↔ S'.AreaIntegrable a'
  Surf_IsIso_int_back : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.int (S.back S' σ 1 1 a') = S'.int a'
  Surf_IsIso_normSq_pullback : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.nsq (S.back S' σ 1 0 a') = S'.nsq a'
  Surf_IsIso_energy_back : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.energy (S.back S' σ 1 1 a') = S'.energy a'

class UptoIsoInt : Prop where
  prev : UptoIso
  this : SurfaceIsoIntegralLemmas

attribute [instance] UptoIsoInt.prev UptoIsoInt.this

def SurfaceIsoIntegralLemmasOf : Prop := ∀ [UptoIso], SurfaceIsoIntegralLemmas

class OsgoodLemmas : Prop where
  osgood : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U) (h : DifferentiableOn ℂ f U),
    AnalyticOnNhd ℂ f U
  osgood_lines : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U) (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0),
    AnalyticOnNhd ℂ f U

class UptoOsgood : Prop where
  prev : UptoIsoInt
  this : OsgoodLemmas

attribute [instance] UptoOsgood.prev UptoOsgood.this

def OsgoodLemmasOf : Prop := ∀ [UptoIsoInt], OsgoodLemmas

class ParameterLemmas : Prop where
  osgood_prod : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ × E → F} {U : Set (ℂ × E)} (hU : IsOpen U) (hc : ContinuousOn f U) (h1 : ∀ x ∈ U, DifferentiableAt ℂ (fun t => f (t, x.2)) x.1) (h2 : ∀ x ∈ U, DifferentiableAt ℂ (fun y => f (x.1, y)) x.2),
    AnalyticOnNhd ℂ f U
  circle_param : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ × E → F} {c : ℂ} {r : ℝ} {e : E} (hr : 0 ≤ r) (h : ∀ z ∈ sphere c r, AnalyticAt ℂ f (z, e)),
    AnalyticAt ℂ (fun y => ∮ z in C(c, r), f (z, y)) e ∧
      ∀ v, fderiv ℂ (fun y => ∮ z in C(c, r), f (z, y)) e v = ∮ z in C(c, r), fderiv ℂ f (z, e) (0, v)
  isPreconnected_ne_zero : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ} (h : Differentiable ℂ f),
    IsPreconnected {z | f z ≠ 0}

class UptoParam : Prop where
  prev : UptoOsgood
  this : ParameterLemmas

attribute [instance] UptoParam.prev UptoParam.this

def ParameterLemmasOf : Prop := ∀ [UptoOsgood], ParameterLemmas

class DiscSumLemmas : Prop where
  disc_sum : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : ℂ × E → ℂ} {c : ℂ} {e : E} {m : ℕ} (h : AnalyticAt ℂ f (c, e)) (hm : analyticOrderAt (fun z => f (z, e)) c = m),
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ A : E → Multiset ℂ,
      A e = Multiset.replicate m c ∧ (∀ᶠ y in 𝓝 e, (A y).card = m ∧ (∀ z ∈ A y, z ∈ ball c r) ∧
        ∀ z ∈ closedBall c r, analyticOrderAt (fun u => f (u, y)) z = ((A y).count z : ℕ)) ∧
      ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) → AnalyticAt ℂ (fun y => ((A y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A y).map g).sum) e v =
          -planeResidue (fun z => fderiv ℂ f (z, e) (0, v) / f (z, e) * deriv g z) c

class UptoDiscSum : Prop where
  prev : UptoParam
  this : DiscSumLemmas

attribute [instance] UptoDiscSum.prev UptoDiscSum.this

def DiscSumLemmasOf : Prop := ∀ [UptoParam], DiscSumLemmas

class MultisetDivisorLemmas : Prop where
  multisetDivisor_apply : ∀ {X : Type} (T : Multiset X) (P : X),
    divisorOfMultiset T P = (open Classical in T.count P : ℕ)
  multisetDivisor_add : ∀ {X : Type} (T T' : Multiset X),
    divisorOfMultiset (T + T') = divisorOfMultiset T + divisorOfMultiset T'
  multisetDivisor_degree : ∀ {X : Type} (T : Multiset X),
    (divisorOfMultiset T).degree = T.card
  multisetDivisor_injective : ∀ {X : Type},
    Function.Injective (divisorOfMultiset (X := X))
  exists_multisetDivisor : ∀ {X : Type} {D : X →₀ ℤ},
    (∃ T, divisorOfMultiset T = D) ↔ 0 ≤ D

class UptoMultisetDivisor : Prop where
  prev : UptoDiscSum
  this : MultisetDivisorLemmas

attribute [instance] UptoMultisetDivisor.prev UptoMultisetDivisor.this

def MultisetDivisorLemmasOfDiscSum : Prop := ∀ [UptoDiscSum], MultisetDivisorLemmas

class AvoidanceLemmas : Prop where
  avoid : ∀ {X A ι : Type} [AddCommGroup A] [Countable ι] (φ : X → A) (Θ : Set A) (h : ∀ a, {P | a + φ P ∈ Θ}.Finite ∨ ∀ P, a + φ P ∈ Θ) (m : ℕ) (O : Fin m → Set X) (hO : ∀ j, ¬(O j).Countable) (a : ι → A) (ha : ∀ i, ∃ y ∈ sums φ m, a i + y ∉ Θ),
    ∃ P : Fin m → X, Function.Injective P ∧ (∀ j, P j ∈ O j) ∧ ∀ i, a i + ∑ j, φ (P j) ∉ Θ
  mem_sums : ∀ {X A : Type} [AddCommGroup A] (φ : X → A) (m : ℕ) (a : A),
    a ∈ sums φ m ↔ ∃ P : Fin m → X, ∑ j, φ (P j) = a
  mem_sums_add : ∀ {X A : Type} [AddCommGroup A] (φ : X → A) (m n : ℕ) (a : A),
    a ∈ sums φ (m + n) ↔ ∃ b ∈ sums φ m, ∃ c ∈ sums φ n, b + c = a

class UptoAvoid : Prop where
  prev : UptoMultisetDivisor
  this : AvoidanceLemmas

attribute [instance] UptoAvoid.prev UptoAvoid.this

def AvoidanceLemmasOf : Prop := ∀ [UptoMultisetDivisor], AvoidanceLemmas

class FunctionFieldPlaceLemmas : Prop where
  Places_mem_L : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {f : F},
    f ∈ V.L D ↔ f = 0 ∨ 0 ≤ V.dv f + D
  Places_divisor_inv₂ : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F),
    V.dv f⁻¹ = -V.dv f
  Places_divisor_neg₂ : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F),
    V.dv (-f) = V.dv f
  Places_divisor_zpow₂ : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F) (n : ℤ),
    V.dv (f ^ n) = n • V.dv f
  Places_divisor_smul₂ : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F) {r : ℂ} (hr : r ≠ 0),
    V.dv (r • f) = V.dv f
  Places_divisor_add_of_lt₂ : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {f : F} {g : F} {P : X} (hf : f ≠ 0) (hg : g ≠ 0) (h : V.dv f P < V.dv g P),
    f + g ≠ 0 ∧ V.dv (f + g) P = V.dv f P
  Places_L_mono : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} (h : D ≤ E),
    V.L D ≤ V.L E
  Places_L_inf : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (D E : X →₀ ℤ),
    V.L (D ⊓ E) = V.L D ⊓ V.L E
  Places_mul_mem_L : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} {f : F} {g : F} (hf : f ∈ V.L D) (hg : g ∈ V.L E),
    f * g ∈ V.L (D + E)
  Places_L_eq_bot : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} (h : D.degree < 0),
    V.L D = ⊥
  Places_finite_L : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] (D : X →₀ ℤ),
    FiniteDimensional ℂ (V.L D)
  Places_l_mono : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} [Nonempty X] (h : D ≤ E),
    V.l D ≤ V.l E
  Places_l_add_single : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] (D : X →₀ ℤ) (P : X),
    V.l (D + Finsupp.single P 1) ≤ V.l D + 1
  Places_l_le_add : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} [Nonempty X] (h : D ≤ E),
    (V.l E : ℤ) ≤ V.l D + (E - D).degree
  Places_dimension_add_divisor : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {f : F} (hf : f ≠ 0) (D : X →₀ ℤ),
    V.l (D + V.dv f) = V.l D
  Places_L_zero : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {f : F} [Nonempty X],
    f ∈ V.L 0 ↔ ∃ r : ℂ, f = algebraMap ℂ F r
  Places_l_zero : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X],
    V.l 0 = 1
  Places_l_pos_iff : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X],
    0 < V.l D ↔ ∃ f ≠ 0, 0 ≤ V.dv f + D
  Places_l_lt_iff : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X] (P : X),
    V.l (D - Finsupp.single P 1) < V.l D ↔ ∃ f ≠ 0, 0 ≤ V.dv f + D ∧ V.dv f P + D P = 0
  Places_l_inf_sup : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] (D E : X →₀ ℤ),
    V.l D + V.l E ≤ V.l (D ⊓ E) + V.l (D ⊔ E)

class UptoPlaces : Prop where
  prev : UptoAvoid
  this : FunctionFieldPlaceLemmas

attribute [instance] UptoPlaces.prev UptoPlaces.this

def FunctionFieldPlaceLemmasOf : Prop := ∀ [UptoAvoid], FunctionFieldPlaceLemmas

class RiemannRochLemmas : Prop where
  Places_riemannRoch_of : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Infinite X] {g : ℕ} (hg : 0 < g) (K : X →₀ ℤ) (h1 : ∀ D : X →₀ ℤ, D.degree = g → 0 < V.l D) (h2 : ∀ P, V.L (K + Finsupp.single P 1) ≤ V.L K) (h3 : V.l K = g),
    V.PlacesRiemannRoch g K
  Places_riemannRoch_large : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (hD : 2 * (g : ℤ) - 2 < D.degree),
    (V.l D : ℤ) = D.degree + 1 - g
  Places_riemannRoch_dim_canonical : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K),
    V.l K = g
  Places_riemannRoch_canonical : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (hD : D.degree = 2 * g - 2) (hl : g ≤ V.l D),
    ∃ f ≠ 0, V.dv f + K = D
  Places_riemannRoch_approx : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (D : X →₀ ℤ) (T : Finset X) (R : X) (hR : R ∉ T),
    ∃ f ≠ 0, (∀ P ∈ T, V.dv f P = D P) ∧ ∀ P ≠ R, D P ≤ V.dv f P

class UptoRoch : Prop where
  prev : UptoPlaces
  this : RiemannRochLemmas

attribute [instance] UptoRoch.prev UptoRoch.this

def RiemannRochLemmasOf : Prop := ∀ [UptoPlaces], RiemannRochLemmas

class DivisorDegreeLemmas : Prop where
  Places_riemannRoch_finrank_adjoin : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) {x : F} (hx : V.dv x ≠ 0),
    Transcendental ℂ x ∧ FiniteDimensional (IntermediateField.adjoin ℂ {x}) F ∧
      (finrank (IntermediateField.adjoin ℂ {x}) F : ℤ) = ((-V.dv x) ⊔ 0).degree

class UptoDegree : Prop where
  prev : UptoRoch
  this : DivisorDegreeLemmas

attribute [instance] UptoDegree.prev UptoDegree.this

def DivisorDegreeLemmasOf : Prop := ∀ [UptoRoch], DivisorDegreeLemmas

class DivisorClassLemmas : Prop where
  Places_exists_sys : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {A : Type} [AddCommGroup A] [Uncountable X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (φ : X → A) (hi : Function.Injective φ) (hj : sums φ g = univ) (ha : ∀ D : X →₀ ℤ, D.degree = 0 → ((∃ f ≠ 0, V.dv f = D) ↔ (D.sum fun P n => n • φ P) = 0)),
    ∃ M : Sys X A g, M.φ = φ ∧ M.k = (K.sum fun P n => n • φ P) ∧
      ∀ D : X →₀ ℤ, M.h D.degree (D.sum fun P n => n • φ P) = V.l D

class UptoClasses : Prop where
  prev : UptoDegree
  this : DivisorClassLemmas

attribute [instance] UptoClasses.prev UptoClasses.this

def DivisorClassLemmasOf : Prop := ∀ [UptoDegree], DivisorClassLemmas

class DivisorClassSystemLemmas : Prop where
  Sys_sums_top : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)),
    sums M.φ (g + 1) = univ
  Sys_symm : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (a : A),
    a ∈ sums M.φ g ↔ M.k - a ∈ sums M.φ g
  Sys_unique : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) {T T' : Multiset X} (h : M.h T.card (T.map M.φ).sum = 1) (hc : T'.card = T.card) (hs : (T'.map M.φ).sum = (T.map M.φ).sum),
    T' = T
  Sys_meet : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) {T : Multiset X} (hc : T.card = g + 1),
    (∀ P, (T.map M.φ).sum - M.φ P ∈ sums M.φ g) ∨
    (M.h (g + 1) (T.map M.φ).sum = 1 ∧ ∀ P, (T.map M.φ).sum - M.φ P ∈ sums M.φ g ↔ P ∈ T)
  Sys_finite_or_all : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (a : A),
    {P | a + M.φ P ∈ sums M.φ g}.Finite ∨ ∀ P, a + M.φ P ∈ sums M.φ g
  Sys_mem_iff : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) {r m : ℕ} (h : r + m = g) (a : A),
    a ∈ sums M.φ r ↔ ∀ y ∈ sums M.φ m, a + y ∈ sums M.φ g
  Sys_exists_neg : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)),
    ∃ N : Sys X A (g + 1), N.φ = fun P => -M.φ P

class UptoSys : Prop where
  prev : UptoClasses
  this : DivisorClassSystemLemmas

attribute [instance] UptoSys.prev UptoSys.this

def DivisorClassSystemLemmasOf : Prop := ∀ [UptoClasses], DivisorClassSystemLemmas

class ClassSystemDescentLemmas : Prop where
  Sys_descent : ∀ {X : Type} {X' : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (M' : Sys X' A (g + 1)) {c a : A} (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g) {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 ≤ g) (ha : ∀ Q, M'.φ Q - a ∈ sums M.φ (r + 1)),
    ∃ b, (∀ Q, M'.φ Q - b ∈ sums M.φ r) ∨ ∀ Q, b - M'.φ Q ∈ sums M.φ r

class UptoDescent : Prop where
  prev : UptoSys
  this : ClassSystemDescentLemmas

attribute [instance] UptoDescent.prev UptoDescent.this

def ClassSystemDescentLemmasOf : Prop := ∀ [UptoSys], ClassSystemDescentLemmas

class MartensLemmas : Prop where
  Sys_martens : ∀ {X : Type} {X' : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (M' : Sys X' A (g + 1)) {c : A} (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g),
    ∃ e, range M'.φ = (· + e) '' range M.φ ∨ range M'.φ = (e - ·) '' range M.φ

class UptoMartens : Prop where
  prev : UptoDescent
  this : MartensLemmas

attribute [instance] UptoMartens.prev UptoMartens.this

def MartensLemmasOf : Prop := ∀ [UptoDescent], MartensLemmas

class TraceAmGmLemmas : Prop where
  eq_one_of_trace_le : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (hs : Submodule.span ℝ (Λ : Set W) = ⊤) {α : W →L[ℂ] W} (hp : α.IsPositive) (hi : Function.Injective α) (hl : ∀ l ∈ Λ, α l ∈ Λ) (ht : (LinearMap.trace ℂ W α.toLinearMap).re ≤ finrank ℂ W),
    α = 1

class UptoAmGm : Prop where
  prev : UptoMartens
  this : TraceAmGmLemmas

attribute [instance] UptoAmGm.prev UptoAmGm.this

def TraceAmGmLemmasOf : Prop := ∀ [UptoMartens], TraceAmGmLemmas

class OrthogonalIdempotentLemmas : Prop where
  projection_of_le_one : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (hs : Submodule.span ℝ (Λ : Set W) = ⊤) {α : W →L[ℂ] W} (hp : α.IsPositive) (hq : (1 - α).IsPositive) (hl : ∀ l ∈ Λ, α l ∈ Λ),
    ∃ K : Submodule ℂ W, α = K.starProjection
  orth_of_sum : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {n : ℕ} (K : Fin n → Submodule ℂ W) (h : ∀ w, ∑ k, (K k).starProjection w = w),
    (∀ k l, k ≠ l → K k ⟂ K l) ∧ ∑ k, finrank ℂ (K k) = finrank ℂ W

class UptoIdem : Prop where
  prev : UptoAmGm
  this : OrthogonalIdempotentLemmas

attribute [instance] UptoIdem.prev UptoIdem.this

def OrthogonalIdempotentLemmasOf : Prop := ∀ [UptoAmGm], OrthogonalIdempotentLemmas

class SurfaceStokesLemmas : Prop where
  Surf_stokes : ∀ {S : Surf} {a : S.C → ℂ} (T : Finset S.C) (hc : ∀ P ∉ T, S.SurfaceContDiffAt 1 1 0 a P) (hi : S.AreaIntegrable (S.delBar₂ 1 a)) (r : S.C → ℂ) (hr : ∀ P ∈ T, S.HasRes a P (r P)),
    S.int (S.delBar₂ 1 a) = -π * ∑ P ∈ T, r P

class UptoStokes : Prop where
  prev : UptoIdem
  this : SurfaceStokesLemmas

attribute [instance] UptoStokes.prev UptoStokes.this

def SurfaceStokesLemmasOf : Prop := ∀ [UptoIdem], SurfaceStokesLemmas

class IntegrationByPartsLemmas : Prop where
  Surf_integral_delBar : ∀ {S : Surf} {a : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 1 1 0 a P),
    S.int (S.delBar₂ 1 a) = 0
  Surf_int_del : ∀ {S : Surf} {a : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 1 0 1 a P),
    S.int (S.del 1 a) = 0
  Surf_integral_mul_delBar : ∀ {S : Surf} {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} (ha : ∀ P, S.SurfaceContDiffAt 1 p 0 a P) (hb : ∀ P, S.SurfaceContDiffAt 1 (1 - p) 0 b P),
    S.int (fun P => a P * S.delBar₂ (1 - p) b P) = -S.int fun P => S.delBar₂ p a P * b P
  Surf_int_mul_del : ∀ {S : Surf} {a : S.C → ℂ} {b : S.C → ℂ} {q : ℤ} (ha : ∀ P, S.SurfaceContDiffAt 1 0 q a P) (hb : ∀ P, S.SurfaceContDiffAt 1 0 (1 - q) b P),
    S.int (fun P => a P * S.del (1 - q) b P) = -S.int fun P => S.del q a P * b P
  Surf_stokes_poles : ∀ {S : Surf} {a : S.C → ℂ} (T : Finset S.C) (hc : ∀ P ∉ T, S.SurfaceContDiffAt 1 1 0 a P) (m : S.C → ℂ → ℂ) (hm : ∀ P ∈ T, S.PoleAt 1 a P (m P)),
    S.AreaIntegrable (S.delBar₂ 1 a) ∧ S.int (S.delBar₂ 1 a) = -π * ∑ P ∈ T, planeResidue (m P) (S.pt P)
  Surf_sum_res : ∀ {S : Surf} {a : S.C → ℂ} (ha : S.IsMeromorphicTensor 1 a) (T : Finset S.C) (hT : ∀ P ∉ T, 0 ≤ S.ord 1 a P),
    ∑ P ∈ T, S.res a P = 0
  Surf_IsDiv_degree_zero : ∀ {S : Surf} {a : S.C → ℂ} {D : S.C →₀ ℤ} (ha : S.IsDiv 0 a D),
    D.degree = 0
  Surf_IsDiv_degree_eq : ∀ {S : Surf} {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} {D E : S.C →₀ ℤ} (ha : S.IsDiv p a D) (hb : S.IsDiv p b E),
    D.degree = E.degree

class UptoParts : Prop where
  prev : UptoStokes
  this : IntegrationByPartsLemmas

attribute [instance] UptoParts.prev UptoParts.this

def IntegrationByPartsLemmasOf : Prop := ∀ [UptoStokes], IntegrationByPartsLemmas

class SurfaceFibreLemmas : Prop where
  Surf_fibres : ∀ {S : Surf} {x : S.C → ℂ} (hx : S.Nice 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0),
    ∃ E : Multiset S.C, E ≠ 0 ∧
    (∀ P, P ∉ E ↔ S.HolAt 0 x P) ∧ ∀ t : ℂ, ∃ Z : Multiset S.C, Z.card = E.card ∧
      S.IsDiv 0 (fun P => x P - t) (divisorOfMultiset Z - divisorOfMultiset E) ∧ (∀ P, P ∈ Z ↔ P ∉ E ∧ x P = t) ∧
        (Z.Nodup ↔ ∀ P ∈ Z, S.del 0 x P ≠ 0)
  Surf_const_of_del : ∀ {S : Surf} {x : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : S.del 0 x =ᶠ[cofinite] 0),
    ∃ r, x =ᶠ[cofinite] fun _ => r

class UptoFibres : Prop where
  prev : UptoParts
  this : SurfaceFibreLemmas

attribute [instance] UptoFibres.prev UptoFibres.this

def SurfaceFibreLemmasOf : Prop := ∀ [UptoParts], SurfaceFibreLemmas

class LogSingularFunctionLemmas : Prop where
  Surf_logFn_zero : ∀ {S : Surf} {h : S.C → ℂ},
    S.LogFn h 0 ↔ ∀ P, S.SurfaceContDiffAt 2 0 0 h P
  Surf_LogFn_contDiffAt : ∀ {S : Surf} {P : S.C} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (h0 : m P = 0),
    S.SurfaceContDiffAt 2 0 0 h P
  Surf_LogFn_add : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) (e : ∀ P, m P + n P = 0 → m P = 0),
    S.LogFn (fun P => h P + k P) (m + n)
  Surf_LogFn_add' : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n),
    ∃ u, S.LogFn u (m + n) ∧ ∀ P, m P = 0 → n P = 0 → u P = h P + k P
  Surf_LogFn_const_mul : ∀ {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (r : ℂ),
    S.LogFn (fun P => r * h P) (r • m)
  Surf_LogFn_integrable_mul : ∀ {S : Surf} {b : S.C → ℂ} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (hb : ∀ P, S.SurfaceContDiffAt 0 1 1 b P),
    S.AreaIntegrable fun P => h P * b P
  Surf_LogFn_integrable_laplacian : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n),
    S.AreaIntegrable fun P => h P * S.lap k P

class UptoLogFn : Prop where
  prev : UptoFibres
  this : LogSingularFunctionLemmas

attribute [instance] UptoLogFn.prev UptoLogFn.this

def LogSingularFunctionLemmasOf : Prop := ∀ [UptoFibres], LogSingularFunctionLemmas

class GreenFormulaLemmas : Prop where
  Surf_LogFn_int_lap : ∀ {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m),
    S.int (S.lap h) = -π * m.sum fun _ r => r
  Surf_green : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) (hd : Disjoint m.support n.support),
    S.int (fun P => h P * S.lap k P) + π * n.sum (fun P r => r * h P) =
      S.int (fun P => k P * S.lap h P) + π * m.sum fun P r => r * k P
  Surf_IsDiv_logFn : ∀ {S : Surf} {a : S.C → ℂ} {D : S.C →₀ ℤ} (ha : S.IsDiv 0 a D) (hn : S.Nice 0 a),
    S.LogFn (fun P => (Real.log (‖a P‖ ^ 2) : ℝ)) (D.mapRange (↑) Int.cast_zero) ∧
      ∀ P, D P = 0 → S.lap (fun P => (Real.log (‖a P‖ ^ 2) : ℝ)) P = 0

class UptoGreen : Prop where
  prev : UptoLogFn
  this : GreenFormulaLemmas

attribute [instance] UptoGreen.prev UptoGreen.this

def GreenFormulaLemmasOf : Prop := ∀ [UptoLogFn], GreenFormulaLemmas

class DirichletIntegralLemmas : Prop where
  Surf_normSq_del : ∀ {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 2 0 0 h P),
    (S.nsq (S.del 0 h) : ℂ) = -S.int fun P => S.lap h P * conj (h P)
  Surf_const_of_lap : ∀ {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 2 0 0 h P) (h0 : S.lap h = 0),
    ∃ r, h = fun _ => r
  Surf_energy_lap : ∀ {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SmoothAt 0 0 h P),
    S.energy (S.lap h) = S.nsq (S.del 0 h)

class UptoDirichlet : Prop where
  prev : UptoGreen
  this : DirichletIntegralLemmas

attribute [instance] UptoDirichlet.prev UptoDirichlet.this

def DirichletIntegralLemmasOf : Prop := ∀ [UptoGreen], DirichletIntegralLemmas

class FunctionFieldExistenceLemmas : Prop where
  Surf_exists_functionField : ∀ (S : Surf),
    Nonempty S.MeromorphicFunctionField₃

class UptoField : Prop where
  prev : UptoDirichlet
  this : FunctionFieldExistenceLemmas

attribute [instance] UptoField.prev UptoField.this

def FunctionFieldExistenceLemmasOf : Prop := ∀ [UptoDirichlet], FunctionFieldExistenceLemmas

class ThetaLevelLemmas : Prop where
  Principal_span : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} (h : Principal Λ),
    Submodule.span ℝ (Λ : Set W) = ⊤
  Theta_level : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {s : W → ℂ} (h : Theta Λ s),
    Level Λ 1 s
  Level_analytic : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (z : W),
    AnalyticAt ℂ (hol n s) z
  Level_continuous : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s),
    Continuous s
  Level_norm_add : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W} (hl : l ∈ Λ) (z : W),
    ‖s (z + l)‖ = ‖s z‖
  Level_hol_add : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W} (hl : l ∈ Λ),
    ∃ r : ℂ, r ≠ 0 ∧ ∀ z, hol n s (z + l) = r * exp (π * n * ⟪l, z⟫_ℂ) * hol n s z
  Level_logDerivFunction_add : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W} (hl : l ∈ Λ) (v : W) {z : W} (hz : s z ≠ 0),
    logNormSqDeriv n s v (z + l) = logNormSqDeriv n s v z
  Level_dense : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s),
    Dense {z | s z ≠ 0}
  Level_neg : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s),
    Level Λ n fun z => s (-z)
  Level_shift : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (e : W),
    Level Λ n fun z => exp (π * I * n * sy e z) * s (z - e)
  Level_restrict : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (K : Submodule ℂ W) {w : W} (hw : w ∈ Kᗮ) (h0 : ∃ y ∈ K, s (y + w) ≠ 0),
    Level (Λ.comap K.subtype.toAddMonoidHom) n fun y : K => s (y + w)

class UptoLevel : Prop where
  prev : UptoField
  this : ThetaLevelLemmas

attribute [instance] UptoLevel.prev UptoLevel.this

def ThetaLevelLemmasOf : Prop := ∀ [UptoField], ThetaLevelLemmas

class CurveLocalLiftLemmas : Prop where
  Curve_localLift_near₂ : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (P : c.C),
    ∀ᶠ z in 𝓝 (c.pt P), c.lf P z - c.x (c.loc P z) ∈ Λ ∧
    deriv (c.lf P) z = c.jac (c.loc P) z • c.vel (c.loc P z)
  Curve_inChart_form : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (w : W) (P : c.C),
    c.rd 1 0 (c.form w) P =ᶠ[𝓝 (c.pt P)] fun z => ⟪w, deriv (c.lf P) z⟫_ℂ
  Curve_form_hol : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (w : W) (P : c.C),
    c.HolAt 1 (c.form w) P
  Curve_mu_smooth : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (P : c.C),
    c.SmoothAt 1 1 c.mu P
  Curve_continuous_mk : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    Continuous fun P => (c.x P : W ⧸ Λ)
  Curve_isClosed_image : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    IsClosed c.image

class UptoNear : Prop where
  prev : UptoLevel
  this : CurveLocalLiftLemmas

attribute [instance] UptoNear.prev UptoNear.this

def CurveLocalLiftLemmasOf : Prop := ∀ [UptoLevel], CurveLocalLiftLemmas

class CurveLiftLemmas : Prop where
  Curve_lift_analytic : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {ψ : ℂ → c.C} {U : Set ℂ} {z : ℂ} (h : c.Param ψ U) (hz : z ∈ U) {y : ℂ → W} (hy : ∀ᶠ u in 𝓝 z, ContinuousAt y u ∧ y u - c.x (ψ u) ∈ Λ),
    AnalyticAt ℂ y z ∧ deriv y z = c.jac ψ z • c.vel (ψ z)
  Curve_exists_lift : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {ψ : ℂ → c.C} {z : ℂ} {r : ℝ} (h : c.Param ψ (ball z r)),
    ∃ y : ℂ → W, y z = c.x (ψ z) ∧ ∀ u ∈ ball z r,
    AnalyticAt ℂ y u ∧ y u - c.x (ψ u) ∈ Λ ∧ deriv y u = c.jac ψ u • c.vel (ψ u)
  Curve_inChart_periodic : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {f : W → ℂ} (hf : ∀ l ∈ Λ, ∀ y, f (y + l) = f y) (P : c.C),
    c.rd 0 0 (fun Q => f (c.x Q)) P =ᶠ[𝓝 (c.pt P)] fun z => f (c.lf P z)
  Curve_tangent_pushforward : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] (Λ' : AddSubgroup W') (T : W →L[ℂ] W') (h : ∀ l ∈ Λ, T l ∈ Λ') (e : W') (P : c.C),
    (c.push Λ' T h e).vel P = T (c.vel P)
  Curve_const_of_tangent_eq_zero : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (h : ∀ P, c.vel P = 0) (P Q : c.C),
    c.x P - c.x Q ∈ Λ
  Curve_abelJacobi_multisetDivisor : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (T : Multiset c.C),
    c.aj (divisorOfMultiset T) = c.sum T
  Curve_abelJacobi_add₂ : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (D E : c.C →₀ ℤ),
    c.aj (D + E) = c.aj D + c.aj E

class UptoLift : Prop where
  prev : UptoNear
  this : CurveLiftLemmas

attribute [instance] UptoLift.prev UptoLift.this

def CurveLiftLemmasOf : Prop := ∀ [UptoNear], CurveLiftLemmas

class CurveEmbeddingLemmas : Prop where
  Curve_Emb_param : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {U : Set ℂ} {c : Curve Λ} (h : c.Emb) {y : ℂ → W} (hU : IsOpen U) (ha : AnalyticOnNhd ℂ y U) (hm : MapsTo y U c.image) (hi : ∀ u ∈ U, ∀ v ∈ U, y u - y v ∈ Λ → u = v),
    ∃ ψ, c.Param ψ U ∧ ∀ u ∈ U, y u - c.x (ψ u) ∈ Λ
  Curve_Emb_finite_or_subset : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {c' : Curve Λ} (h : c'.Emb),
    {P | c.x P ∈ c'.image}.Finite ∨ c.image ⊆ c'.image
  Curve_Emb_iso : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c c' : Curve Λ} (h : c.Emb) (h' : c'.Emb) (e : c.image = c'.image),
    ∃ σ : c.C ≃ₜ c'.C,
    c.IsIso c'.toSurf σ ∧ (∀ P, c'.x (σ P) - c.x P ∈ Λ) ∧ (∀ w, c.back c'.toSurf σ 1 0 (c'.form w) = c.form w) ∧
      c.back c'.toSurf σ 1 1 c'.mu = c.mu

class UptoEmb : Prop where
  prev : UptoLift
  this : CurveEmbeddingLemmas

attribute [instance] UptoEmb.prev UptoEmb.this

def CurveEmbeddingLemmasOf : Prop := ∀ [UptoLift], CurveEmbeddingLemmas

class CurveClassLemmas : Prop where
  Curve_exists_class : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    ∃ α : W →L[ℂ] W, α.IsPositive ∧ (∀ v w, c.gram v w = ⟪v, α w⟫_ℂ) ∧
    c.deg = LinearMap.trace ℂ W α.toLinearMap ∧ ∀ w, α w = 0 ↔ c.form w = 0

class UptoClass : Prop where
  prev : UptoEmb
  this : CurveClassLemmas

attribute [instance] UptoClass.prev UptoClass.this

def CurveClassLemmasOf : Prop := ∀ [UptoEmb], CurveClassLemmas

class MinimalCurveRestrictionLemmas : Prop where
  Curve_minimal_iff : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    c.Minimal ↔ c.MinimalIn ⊤
  Curve_Minimal_shift : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} (h : c.Minimal) (e : W),
    (c.shift e).Minimal
  Curve_Minimal_neg : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} (h : c.Minimal),
    c.neg.Minimal
  Curve_MinimalIn_deg : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K),
    c.deg = Module.finrank ℂ K
  Curve_MinimalIn_tangent_mem : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K) (P : c.C),
    c.vel P ∈ K
  Curve_form_restrict : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {K : Submodule ℂ W} (hK : Splits Λ K) (w : K),
    (c.restrict K hK).form w = c.form w
  Curve_minimal_restrict : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {K : Submodule ℂ W} (hK : Splits Λ K) (h : ∀ v ∈ K, ∀ w ∈ K, c.gram v w = ⟪v, w⟫_ℂ),
    (c.restrict K hK).Minimal
  Curve_MinimalIn_x_restrict : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K) (hK : Splits Λ K),
    ∃ w ∈ Kᗮ, ∀ P, c.x P - (c.restrict K hK).x P - w ∈ Λ

class UptoRestrict : Prop where
  prev : UptoClass
  this : MinimalCurveRestrictionLemmas

attribute [instance] UptoRestrict.prev UptoRestrict.this

def MinimalCurveRestrictionLemmasOf : Prop := ∀ [UptoClass], MinimalCurveRestrictionLemmas

class SectionZerosLemmas : Prop where
  Curve_exists_zeros : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (e : W),
    (∃ Z, c.Zeros n s e Z) ↔ ∃ P, s (c.x P - e) ≠ 0
  Curve_Zeros_unique : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {Z' : Multiset c.C} (hZ : c.Zeros n s e Z) (hZ' : c.Zeros n s e Z'),
    Z = Z'
  Curve_Zeros_mem_iff : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (P : c.C),
    P ∈ Z ↔ s (c.x P - e) = 0
  Curve_Zeros_add : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) {l : W} (hl : l ∈ Λ),
    c.Zeros n s (e + l) Z
  Curve_Zeros_order : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {ψ : ℂ → c.C} {U : Set ℂ} {z : ℂ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (hψ : c.Param ψ U) (hz : z ∈ U) {y : ℂ → W} (hy : ∀ᶠ u in 𝓝 z, ContinuousAt y u ∧ y u - c.x (ψ u) ∈ Λ),
    analyticOrderAt (fun u => hol n s (y u - e)) z = (open Classical in Z.count (ψ z) : ℕ)

class UptoZeros : Prop where
  prev : UptoRestrict
  this : SectionZerosLemmas

attribute [instance] UptoZeros.prev UptoZeros.this

def SectionZerosLemmasOf : Prop := ∀ [UptoRestrict], SectionZerosLemmas

class LogNormSectionLemmas : Prop where
  Curve_Zeros_logFn : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z),
    c.LogFn (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) ((divisorOfMultiset Z).mapRange (↑) Int.cast_zero) ∧ ∀ P ∉ Z,
      c.del 0 (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) P = logNormSqDeriv n s (c.vel P) (c.x P - e) ∧
      c.lap (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) P = -π * n * c.mu P
  Curve_Zeros_card : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z),
    (Z.card : ℂ) = n * c.deg

class UptoLogSec : Prop where
  prev : UptoZeros
  this : LogNormSectionLemmas

attribute [instance] UptoLogSec.prev UptoLogSec.this

def LogNormSectionLemmasOf : Prop := ∀ [UptoZeros], LogNormSectionLemmas

class LogDerivFunctionLemmas : Prop where
  Curve_Zeros_logDerivFunction : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (v : W) (P : c.C),
    (c.rd 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P =ᶠ[𝓝[≠] (c.pt P)] fun z => logNormSqDeriv n s v (c.lf P z - e)) ∧ (P ∉ Z →
      c.SmoothAt 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P ∧
        c.delBar₂ 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P = -π * n * conj (c.form v P))
  Curve_Zeros_div : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {Z' : Multiset c.C} {χ s' : W → ℂ} (h : Sec Λ n χ s) (h' : Sec Λ n χ s') (a : Hol n s) (a' : Hol n s') (hZ : c.Zeros n s e Z) (hZ' : c.Zeros n s' e Z'),
    c.IsDiv 0 (fun P => s (c.x P - e) / s' (c.x P - e)) (divisorOfMultiset Z - divisorOfMultiset Z')

class UptoLogDerivFunction : Prop where
  prev : UptoLogSec
  this : LogDerivFunctionLemmas

attribute [instance] UptoLogDerivFunction.prev UptoLogDerivFunction.this

def LogDerivFunctionLemmasOfLogNorm : Prop := ∀ [UptoLogSec], LogDerivFunctionLemmas

class FunctionFieldValueLemmas : Prop where
  Surf_Fns_eq_of_r : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} {g : Φ.F} (h : Φ.r f =ᶠ[cofinite] Φ.r g),
    f = g
  Surf_Fns_r_zero : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃),
    Φ.r 0 = fun _ => 0
  Surf_Fns_r_one : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃),
    Φ.r 1 = fun _ => 1
  Surf_Fns_r_smul : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (t : ℂ) (f : Φ.F),
    Φ.r (t • f) =ᶠ[cofinite] fun P => t * Φ.r f P
  Surf_Fns_r_sub : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f g : Φ.F),
    Φ.r (f - g) =ᶠ[cofinite] fun P => Φ.r f P - Φ.r g P
  Surf_Fns_r_inv : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f : Φ.F),
    Φ.r f⁻¹ =ᶠ[cofinite] fun P => (Φ.r f P)⁻¹
  Surf_Fns_r_sum : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {ι : Type} (s : Finset ι) (F : ι → Φ.F),
    Φ.r (∑ i ∈ s, F i) =ᶠ[cofinite] fun P => ∑ i ∈ s, Φ.r (F i) P
  Surf_Fns_r_aeval : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (q : Polynomial ℂ) (f : Φ.F),
    Φ.r (Polynomial.aeval f q) =ᶠ[cofinite] fun P => q.eval (Φ.r f P)
  Surf_Fns_holAt_iff : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f : Φ.F) (P : S.C),
    S.HolAt 0 (Φ.r f) P ↔ 0 ≤ Φ.V.dv f P
  Surface_functions_divisor_pos_iff : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} (hf : f ≠ 0) {P : S.C} (h : 0 ≤ Φ.V.dv f P),
    0 < Φ.V.dv f P ↔ Φ.r f P = 0
  Surf_Fns_isDiv_iff : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {D : S.C →₀ ℤ},
    (∃ a, S.IsDiv 0 a D) ↔ ∃ f ≠ 0, Φ.V.dv f = D
  Surf_Fns_exists_ratio : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hb : S.IsMeromorphicTensor p b),
    ∃ f, b =ᶠ[cofinite] fun P => Φ.r f P * a P
  Surf_Fns_mem_L_iff : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} {D : S.C →₀ ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hb : b =ᶠ[cofinite] fun P => Φ.r f P * a P),
    f ∈ Φ.V.L (K + D) ↔ ∀ P, ((-D P : ℤ) : WithTop ℤ) ≤ S.ord p b P
  Surf_Fns_exists_tensor : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} {a : S.C → ℂ} {p : ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hf : f ≠ 0),
    ∃ b, S.Nice p b ∧ S.IsDiv p b (Φ.V.dv f + K) ∧
    b =ᶠ[cofinite] fun P => Φ.r f P * a P
  Surf_Fns_no_simple_pole : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K) (P : S.C),
    Φ.V.L (K + Finsupp.single P 1) ≤ Φ.V.L K
  Surf_Fns_exists_aut : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ),
    ∃ τ : Φ.F ≃ₐ[ℂ] Φ.F, ∀ f,
    (Φ.r (τ f) =ᶠ[cofinite] fun P => Φ.r f (σ P)) ∧ ∀ P, Φ.V.dv (τ f) P = Φ.V.dv f (σ P)

class UptoFunctionFieldValue : Prop where
  prev : UptoLogDerivFunction
  this : FunctionFieldValueLemmas

attribute [instance] UptoFunctionFieldValue.prev UptoFunctionFieldValue.this

def FunctionFieldValueLemmasOf₂ : Prop := ∀ [UptoLogDerivFunction], FunctionFieldValueLemmas

class EnoughFunctionsLemmas : Prop where
  Surf_rich_of_riemannRoch : ∀ {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K),
    S.HasEnoughFunctions

class UptoEnoughFunctions : Prop where
  prev : UptoFunctionFieldValue
  this : EnoughFunctionsLemmas

attribute [instance] UptoEnoughFunctions.prev UptoEnoughFunctions.this

def EnoughFunctionsLemmasOf₂ : Prop := ∀ [UptoFunctionFieldValue], EnoughFunctionsLemmas

class MittagLefflerFormLemmas : Prop where
  Surf_mittagLefflerForm_of_riemannRoch : ∀ {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K),
    S.MLForm

class UptoMLForm : Prop where
  prev : UptoEnoughFunctions
  this : MittagLefflerFormLemmas

attribute [instance] UptoMLForm.prev UptoMLForm.this

def MittagLefflerFormLemmasOf : Prop := ∀ [UptoEnoughFunctions], MittagLefflerFormLemmas

class MittagLefflerFunctionLemmas : Prop where
  Surf_mittagLefflerFun_of_riemannRoch : ∀ {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K),
    S.MittagLefflerFunctionStatement

class UptoMLFun : Prop where
  prev : UptoMLForm
  this : MittagLefflerFunctionLemmas

attribute [instance] UptoMLFun.prev UptoMLFun.this

def MittagLefflerFunctionLemmasOf : Prop := ∀ [UptoMLForm], MittagLefflerFunctionLemmas

class SheetSeparationLemmas : Prop where
  Exists_sheet_indicator_polynomial : ∀ {S : Surf} (h : S.HasEnoughFunctions) (Q : S.C),
    ∃ (x y : S.C → ℂ) (ψ : ℂ → S.C) (r : ℝ) (n : ℕ) (k : ℕ → ℂ → ℂ),
    0 < r ∧ S.Nice 0 x ∧ S.Nice 0 y ∧ S.Param ψ (ball 0 r) ∧ ψ 0 = Q ∧ (∀ z ∈ ball (0 : ℂ) r, x (ψ z) = z) ∧
    (∀ j, AnalyticOnNhd ℂ (k j) (ball 0 r)) ∧ ∀ P, S.HolAt 0 x P → x P ∈ ball (0 : ℂ) r → S.HolAt 0 y P ∧
      S.del 0 x P ≠ 0 ∧ ∑ j ∈ Finset.range n, k j (x P) * y P ^ j = indicator (ψ '' ball 0 r) 1 P

class UptoSheetSeparation : Prop where
  prev : UptoMLFun
  this : SheetSeparationLemmas

attribute [instance] UptoSheetSeparation.prev UptoSheetSeparation.this

def SheetSeparationLemmasOf₂ : Prop := ∀ [UptoMLFun], SheetSeparationLemmas

class PolarPartLemmas : Prop where
  Surf_Polar_sum : ∀ {S : Surf} {p : ℤ} {ι : Type} (s : Finset ι) (A : ι → S.C → ℂ) (h : ∀ i ∈ s, ∃ T m, S.Polar p (A i) T m),
    ∃ T m, S.Polar p (fun P => ∑ i ∈ s, A i P) T m
  Surf_Polar_modify : ∀ {S : Surf} {p : ℤ} {a : S.C → ℂ} {T : Finset S.C} {m : S.C → ℂ → ℂ} (h : S.Polar p a T m) {b β : S.C → ℂ} (hb : S.HasParts p b T m) (hβ : ∀ P, S.SurfaceContDiffAt 0 p 1 β P) (e : S.delBar₂ p a =ᶠ[cofinite] β),
    ∃ u, (∀ P, S.SmoothAt p 0 u P) ∧ S.delBar₂ p u = β
  Surf_Polar_pair : ∀ {S : Surf} {p : ℤ} {a : S.C → ℂ} {T : Finset S.C} {m : S.C → ℂ → ℂ} (h : S.Polar p a T m) {b : S.C → ℂ} (hb : ∀ P, S.HolAt (1 - p) b P),
    S.int (fun P => b P * S.delBar₂ p a P) = -π * ∑ P ∈ T, planeResidue (m P * S.rd (1 - p) 0 b P) (S.pt P)
  Surf_exists_polar : ∀ {S : Surf} {p : ℤ} {T : Finset S.C} {m : S.C → ℂ → ℂ} (hm : ∀ P ∈ T, MeromorphicAt (m P) (S.pt P)),
    ∃ a β, (∀ P ∉ T, S.SmoothAt p 0 a P) ∧
    (∀ P ∈ T, S.rd p 0 a P =ᶠ[𝓝[≠] S.pt P] m P) ∧ (∀ P, S.SmoothAt p 1 β P) ∧ ∀ P ∉ T, S.delBar₂ p a P = β P

class UptoPolar : Prop where
  prev : UptoSheetSeparation
  this : PolarPartLemmas

attribute [instance] UptoPolar.prev UptoPolar.this

def PolarPartLemmasOf : Prop := ∀ [UptoSheetSeparation], PolarPartLemmas

class LocalDelBarSolutionLemmas : Prop where
  Surf_Rich_solve_delBar_local : ∀ {S : Surf} (h : S.HasEnoughFunctions) (p : ℤ) (Q : S.C),
    ∃ O ∈ 𝓝 Q, ∀ β, (∀ P, S.SmoothAt p 1 β P) → tsupport β ⊆ O →
    ∃ a T m, S.Polar p a T m ∧ S.delBar₂ p a =ᶠ[cofinite] β

class UptoSolve : Prop where
  prev : UptoPolar
  this : LocalDelBarSolutionLemmas

attribute [instance] UptoSolve.prev UptoSolve.this

def LocalDelBarSolutionLemmasOf : Prop := ∀ [UptoPolar], LocalDelBarSolutionLemmas

class SurfacePoissonLemmas : Prop where
  Surf_Rich_solve_delBar : ∀ {S : Surf} {p : ℤ} (h : S.HasEnoughFunctions) {β : S.C → ℂ} (hβ : ∀ P, S.SmoothAt p 1 β P),
    ∃ a T m, S.Polar p a T m ∧ S.delBar₂ p a =ᶠ[cofinite] β
  Dbar_solvable_of_mittagLeffler : ∀ {S : Surf} (h : S.HasEnoughFunctions) (hm : S.MittagLefflerFunctionStatement),
    S.Dbar
  Surf_Rich_delBar_onto_integral_zero : ∀ {S : Surf} (h : S.HasEnoughFunctions) (hm : S.MLForm) {ν : S.C → ℂ} (hν : ∀ P, S.SmoothAt 1 1 ν P) (h0 : S.int ν = 0),
    ∃ a, (∀ P, S.SmoothAt 1 0 a P) ∧ S.delBar₂ 1 a = ν

class UptoPoisson : Prop where
  prev : UptoSolve
  this : SurfacePoissonLemmas

attribute [instance] UptoPoisson.prev UptoPoisson.this

def SurfacePoissonLemmasOf : Prop := ∀ [UptoSolve], SurfacePoissonLemmas

class ResidueSumLemmas : Prop where
  Curve_Zeros_res_sum : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) {T : Finset c.C} (hT : ∀ P ∈ Z, P ∈ T) {a : c.C → ℂ} (ha : ∀ P, c.HolAt 1 a P) (v : W),
    ∑ P ∈ T, planeResidue (c.dlog n s e v P * c.rd 1 0 a P) (c.pt P) =
      n * c.int fun P => a P * conj (c.form v P)
  Curve_Zeros_dual : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} (h : Level Λ n s) {T : Finset c.C} (hZ : c.Zeros n s e T.val),
    ∃ ρ : c.C → W →L[ℂ] ℂ,
    (∀ P ∈ T, ρ P (c.vel P) = 1) ∧ ∀ a, (∀ P, c.HolAt 1 a P) → ∀ v,
      ∑ P ∈ T, ρ P v * a P = n * c.int fun P => a P * conj (c.form v P)
  Curve_finite_or_all : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (a : W),
    ({P | s (a + c.x P) = 0}.Finite ∨ ∀ P, s (a + c.x P) = 0) ∧
    ({P | s (a - c.x P) = 0}.Finite ∨ ∀ P, s (a - c.x P) = 0)
  Curve_Zeros_eq_of_subset : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {K : Submodule ℂ W} (h : Level Λ 1 s) (hm : c.MinimalIn K) (hZ : c.Zeros 1 s e Z) {T : Multiset c.C} (hT : T.Nodup) (h0 : ∀ P ∈ T, s (c.x P - e) = 0),
    Z.card = finrank ℂ K ∧ T ≤ Z ∧ (T.card = finrank ℂ K → Z = T)

class UptoResSum : Prop where
  prev : UptoPoisson
  this : ResidueSumLemmas

attribute [instance] UptoResSum.prev UptoResSum.this

def ResidueSumLemmasOf : Prop := ∀ [UptoPoisson], ResidueSumLemmas

class ZeroContinuationLemmas : Prop where
  Curve_Zeros_track : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) {T : Finset c.C} (hT : ∀ P, P ∈ T ↔ P ∈ Z) (O : c.C → Set ℂ) (hO : ∀ P, O P ∈ 𝓝 (c.pt P)),
    ∃ A : c.C → W → Multiset ℂ,
      (∀ P ∈ T, A P e = Multiset.replicate (A P e).card (c.pt P) ∧ A P e ≠ 0) ∧
      (∀ᶠ y in 𝓝 e, c.Zeros n s y (∑ P ∈ T, (A P y).map (c.loc P)) ∧
        ∀ P ∈ T, (A P y).card = (A P e).card ∧ ∀ z ∈ A P y, z ∈ O P) ∧
      ∀ P ∈ T, ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (O P) → AnalyticAt ℂ (fun y => ((A P y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A P y).map g).sum) e v = planeResidue (c.dlog n s e v P * deriv g) (c.pt P)

class UptoTrack : Prop where
  prev : UptoResSum
  this : ZeroContinuationLemmas

attribute [instance] UptoTrack.prev UptoTrack.this

def ZeroContinuationLemmasOf : Prop := ∀ [UptoResSum], ZeroContinuationLemmas

class LocalZeroSumLemmas : Prop where
  Curve_Zeros_local_sum : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] {Λ' : AddSubgroup W'} [DiscreteTopology Λ'] (h : Level Λ n s) (hZ : c.Zeros n s e Z) (m : c.toSurf.Map Λ') {β : W →L[ℂ] W'} (hβ : ∀ v w, ⟪w, β v⟫_ℂ = c.int fun P => m.curve.form w P * conj (c.form v P)),
    ∃ G : W → W', AnalyticAt ℂ G e ∧ fderiv ℂ G e = (n : ℂ) • β ∧
      ∀ᶠ y in 𝓝 e, ∃ Y, c.Zeros n s y Y ∧ m.curve.sum Y - G y ∈ Λ'

class UptoLocalSum : Prop where
  prev : UptoTrack
  this : LocalZeroSumLemmas

attribute [instance] UptoLocalSum.prev UptoLocalSum.this

def LocalZeroSumLemmasOf : Prop := ∀ [UptoTrack], LocalZeroSumLemmas

class CurveZeroSumLemmas : Prop where
  Curve_zeroSum : ZeroSum
  Curve_integral : ∀ (h : HasTheta),
    Integral

class UptoZeroSum : Prop where
  prev : UptoLocalSum
  this : CurveZeroSumLemmas

attribute [instance] UptoZeroSum.prev UptoZeroSum.this

def CurveZeroSumLemmasOf : Prop := ∀ [UptoLocalSum], CurveZeroSumLemmas

class CurveSplittingLemmas : Prop where
  Curve_sumOne : ∀ (h : HasTheta),
    SumOne
  Curve_split : ∀ (h : HasTheta),
    Split
  Curve_cycleOrth : CycleOrth

class UptoSplit : Prop where
  prev : UptoZeroSum
  this : CurveSplittingLemmas

attribute [instance] UptoSplit.prev UptoSplit.this

def CurveSplittingLemmasOf : Prop := ∀ [UptoZeroSum], CurveSplittingLemmas

class CurveSimpleLemmas : Prop where
  Curve_simple : Simple

class UptoSimple : Prop where
  prev : UptoSplit
  this : CurveSimpleLemmas

attribute [instance] UptoSimple.prev UptoSimple.this

def CurveSimpleLemmasOf : Prop := ∀ [UptoSplit], CurveSimpleLemmas

class RiemannVanishingLemmas : Prop where
  Curve_vanish : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (h : Level Λ 1 s) (hm : c.Minimal) (hκ : ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ) {T : Multiset c.C} (hT : T.card + 1 = finrank ℂ W),
    s (-(c.sum T + κ)) = 0

class UptoVanish : Prop where
  prev : UptoSimple
  this : RiemannVanishingLemmas

attribute [instance] UptoVanish.prev UptoVanish.this

def RiemannVanishingLemmasOf : Prop := ∀ [UptoSimple], RiemannVanishingLemmas

class RiemannConstantLemmas : Prop where
  Curve_onto : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} (h : Level Λ 1 s) (hm : c.Minimal),
    sums c.cl (finrank ℂ W) = univ ∧ c.Jacobi ⊤
  Curve_exists_riemannConstant : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} (h : Level Λ 1 s) (hm : c.Minimal),
    ∃ κ, c.RConst s κ

class UptoConverse : Prop where
  prev : UptoVanish
  this : RiemannConstantLemmas

attribute [instance] UptoConverse.prev UptoConverse.this

def RiemannConstantLemmasOf : Prop := ∀ [UptoVanish], RiemannConstantLemmas

class AllHolomorphicFormsLemmas : Prop where
  Curve_RConst_good : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} [Nontrivial W] (hκ : c.RConst s κ) (h : Level Λ 1 s) (hm : c.Minimal),
    c.Good s κ
  Curve_Good_emb : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s),
    c.Emb
  Curve_Good_forms : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s) (hm : c.Minimal),
    c.AllForms ⊤

class UptoGood : Prop where
  prev : UptoConverse
  this : AllHolomorphicFormsLemmas

attribute [instance] UptoGood.prev UptoGood.this

def AllHolomorphicFormsLemmasOf : Prop := ∀ [UptoConverse], AllHolomorphicFormsLemmas

class AbelSufficiencyLemmas : Prop where
  Curve_Zeros_mul : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {n' : ℕ} {χ χ' s' : W → ℂ} {Z' : Multiset c.C} (h : Sec Λ n χ s) (h' : Sec Λ n' χ' s') (a : Hol n s) (a' : Hol n' s'),
    Sec Λ (n + n') (χ * χ') (s * s') ∧ Hol (n + n') (s * s') ∧
      (c.Zeros n s e Z → c.Zeros n' s' e Z' → c.Zeros (n + n') (s * s') e (Z + Z'))
  Curve_Zeros_shift : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {χ : W → ℂ} (h : Sec Λ n χ s) (a : Hol n s) (d : W),
    Sec Λ n (fun l => χ l * exp (2 * π * I * n * sy d l)) (fun z => exp (π * I * n * sy d z) * s (z - d)) ∧
      (c.Zeros n s (e + d) Z → c.Zeros n (fun z => exp (π * I * n * sy d z) * s (z - d)) e Z)
  Curve_Good_abelIf : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s),
    c.AbelIf

class UptoAbelIf : Prop where
  prev : UptoGood
  this : AbelSufficiencyLemmas

attribute [instance] UptoAbelIf.prev UptoAbelIf.this

def AbelSufficiencyLemmasOf : Prop := ∀ [UptoGood], AbelSufficiencyLemmas

class CanonicalDivisorLemmas : Prop where
  Curve_MinimalIn_exists_div : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hm : c.MinimalIn K) {w : W} (hw : w ∈ K) (h0 : w ≠ 0),
    ∃ D, c.IsDiv 1 (c.form w) D ∧ 0 ≤ D
  Curve_MinimalIn_general : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hm : c.MinimalIn K),
    c.General (finrank ℂ K)
  Curve_AllForms_l_sub : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) (Φ : c.MeromorphicFunctionField₃) {a : c.C → ℂ} {D : c.C →₀ ℤ} (ha : c.IsDiv 1 a D) {T : Finset c.C} (hT : LinearIndepOn ℂ c.vel T),
    Φ.V.l (D - divisorOfMultiset T.val) + T.card = finrank ℂ K

class UptoCanon : Prop where
  prev : UptoAbelIf
  this : CanonicalDivisorLemmas

attribute [instance] UptoCanon.prev UptoCanon.this

def CanonicalDivisorLemmasOf : Prop := ∀ [UptoAbelIf], CanonicalDivisorLemmas

class AbelTheoremLemmas : Prop where
  Curve_abelIf_riemannRoch : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} [Nontrivial W] (ha : c.AbelIf) (hm : c.Minimal) (hf : c.AllForms ⊤) (hj : c.Jacobi ⊤),
    c.SurfaceRiemannRoch (finrank ℂ W) ∧ c.Rigid ∧ c.Abel

class UptoAbel : Prop where
  prev : UptoCanon
  this : AbelTheoremLemmas

attribute [instance] UptoAbel.prev UptoAbel.this

def AbelTheoremLemmasOf : Prop := ∀ [UptoCanon], AbelTheoremLemmas

class CurveHodgeLemmas : Prop where
  Curve_AllForms_project : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) {β : c.C → ℂ} (hβ : ∀ P, c.SurfaceContDiffAt 0 0 1 β P),
    ∃ w ∈ K, ∀ b, (∀ P, c.HolAt 1 b P) → c.int (fun P => b P * (β P - conj (c.form w P))) = 0
  Curve_AllForms_poisson : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) (hr : c.HasEnoughFunctions) (h1 : c.MLForm) (h2 : c.Dbar),
    c.Poisson
  Curve_AllForms_mittag : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) (h2 : c.Dbar),
    c.Mittag K

class UptoHodge : Prop where
  prev : UptoAbel
  this : CurveHodgeLemmas

attribute [instance] UptoHodge.prev UptoHodge.this

def CurveHodgeLemmasOf : Prop := ∀ [UptoAbel], CurveHodgeLemmas

class OneCurveLemmas : Prop where
  Curve_Minimal_theory : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} [Nontrivial W] (hm : c.Minimal) (h : Level Λ 1 s),
    c.Theory ⊤
  Curve_theory_of_restrict : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hm : c.MinimalIn K) (hK : Splits Λ K) (h : (c.restrict K hK).Theory ⊤),
    c.Theory K
  Curve_oneCurve : ∀ (h : HasTheta),
    OneCurve
  Curve_notProduct : ∀ (h : HasTheta),
    NotProduct

class UptoOne : Prop where
  prev : UptoHodge
  this : OneCurveLemmas

attribute [instance] UptoOne.prev UptoOne.this

def OneCurveLemmasOf : Prop := ∀ [UptoHodge], OneCurveLemmas

class AlbaneseLemmas : Prop where
  Curve_albanese : ∀ (h : HasTheta),
    Albanese

class UptoAlbanese : Prop where
  prev : UptoOne
  this : AlbaneseLemmas

attribute [instance] UptoAlbanese.prev UptoAlbanese.this

def AlbaneseLemmasOf : Prop := ∀ [UptoOne], AlbaneseLemmas

class RiemannTorelliLemmas : Prop where
  Curve_Theory_sys : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} (h : c.Theory ⊤) (hm : c.Minimal) {g : ℕ} (hg : finrank ℂ W = g + 1),
    ∃ M : Sys c.C (W ⧸ Λ) (g + 1), M.φ = c.cl ∧ ∀ a D, c.IsDiv 1 a D → M.k = c.aj D
  Curve_riemann : Riemann
  Curve_torelliLaw : ∀ (h : HasTheta),
    TorelliLaw

class UptoRiemann : Prop where
  prev : UptoAlbanese
  this : RiemannTorelliLemmas

attribute [instance] UptoRiemann.prev UptoRiemann.this

def RiemannTorelliLemmasOf : Prop := ∀ [UptoAlbanese], RiemannTorelliLemmas

class CurveSymmetryLemmas : Prop where
  Curve_symLaws : ∀ (h : HasTheta),
    SymLaws

class UptoSym : Prop where
  prev : UptoRiemann
  this : CurveSymmetryLemmas

attribute [instance] UptoSym.prev UptoSym.this

def CurveSymmetryLemmasOf : Prop := ∀ [UptoRiemann], CurveSymmetryLemmas

class CurveInvolutionLemmas : Prop where
  Curve_Emb_invol : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} (h : c.Emb) (he : (e - ·) '' c.image ⊆ c.image),
    ∃ σ, c.Invol e σ
  Curve_Invol_pencil : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} {K : Submodule ℂ W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) (hc : c.Theory K) {R : c.C} (hR : σ R ≠ R),
    ∃ X, c.Nice 0 X ∧ (∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})) ∧
      ∀ t, ∃ P, P ≠ R ∧ P ≠ σ R ∧ X P = t

class UptoInvol : Prop where
  prev : UptoSym
  this : CurveInvolutionLemmas

attribute [instance] UptoInvol.prev UptoInvol.this

def CurveInvolutionLemmasOf : Prop := ∀ [UptoSym], CurveInvolutionLemmas

class InvolutionOddLemmas : Prop where
  Curve_Invol_canonical : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} {σ : c.C ≃ₜ c.C} (hm : c.MinimalIn K) (hc : c.Theory K) {g : ℕ} (hg : finrank ℂ K = g + 1) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.IsMeromorphicTensor 0 X) (h1 : c.ord 0 X R = (-1 : ℤ)) (h2 : c.ord 0 X (σ R) = (-1 : ℤ)) (h3 : ∀ P, P ≠ R → P ≠ σ R → 0 ≤ c.ord 0 X P),
    ∃ w ∈ K, c.IsDiv 1 (c.form w) (g • divisorOfMultiset {R, σ R})
  Curve_Invol_facts : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.Nice 0 X) (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})),
    (∀ P, P = R ∨ P = σ R → c.ord 0 X P = (-1 : ℤ) ∧ c.ord 1 (c.del 0 X) P = (-2 : ℤ)) ∧
    (c.back c.toSurf σ 1 0 (c.del 0 X) =ᶠ[cofinite] c.del 0 X) ∧ ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 X P ∧
      X (σ P) = X P ∧ (σ P ≠ P → c.ord 1 (c.del 0 X) P = 0) ∧ (σ P = P → c.ord 1 (c.del 0 X) P = 1) ∧
      ∀ Q, Q ≠ R → Q ≠ σ R → X P = X Q → Q = P ∨ Q = σ P

class UptoOdd : Prop where
  prev : UptoInvol
  this : InvolutionOddLemmas

attribute [instance] UptoOdd.prev UptoOdd.this

def InvolutionOddLemmasOf : Prop := ∀ [UptoInvol], InvolutionOddLemmas

class InvolutionEvenLemmas : Prop where
  Curve_Invol_even : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.Nice 0 X) (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})) {a : c.C → ℂ} (ha : c.IsMeromorphicTensor 0 a) (hσ : (fun P => a (σ P)) =ᶠ[cofinite] a),
    (∃ p d : Polynomial ℂ, d ≠ 0 ∧ a =ᶠ[cofinite] fun P => p.eval (X P) / d.eval (X P)) ∧
      ((∀ P, P ≠ R → P ≠ σ R → 0 ≤ c.ord 0 a P) → ∃ p : Polynomial ℂ, (a =ᶠ[cofinite] fun P => p.eval (X P)) ∧
        (p ≠ 0 → c.ord 0 a R = (-p.natDegree : ℤ)))

class UptoEven : Prop where
  prev : UptoOdd
  this : InvolutionEvenLemmas

attribute [instance] UptoEven.prev UptoEven.this

def InvolutionEvenLemmasOf : Prop := ∀ [UptoOdd], InvolutionEvenLemmas

class HyperellipticLemmas : Prop where
  Curve_hyper : Hyper

class UptoHyper : Prop where
  prev : UptoEven
  this : HyperellipticLemmas

attribute [instance] UptoHyper.prev UptoHyper.this

def HyperellipticLemmasOf : Prop := ∀ [UptoEven], HyperellipticLemmas

class EnergyBoundLemmas : Prop where
  Curve_energyBound : EnergyBound
  Curve_seesForm : SeesForm

class UptoEnergy : Prop where
  prev : UptoHyper
  this : EnergyBoundLemmas

attribute [instance] UptoEnergy.prev UptoEnergy.this

def EnergyBoundLemmasOf : Prop := ∀ [UptoHyper], EnergyBoundLemmas

end AbcNumberFields.Torelli
