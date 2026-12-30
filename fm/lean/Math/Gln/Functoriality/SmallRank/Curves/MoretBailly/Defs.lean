import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.AdelicIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceEvaluation
import Gln.Functoriality.SmallRank.Statements.MoretBailly.TotallySplit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveOfPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.StichtenothGenusExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.RiemannGenusStable
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.DimensionAddPrincipal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.DimensionDifferenceBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.FiniteDimensional
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Places.DegreePositive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceExtensions.ComapValuationSubring
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.MemIffNonnegative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.ConstantsOfRationalPlace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.PoleOfTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.FinitelyGeneratedOfTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.Multiplicative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.Constants
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.ZeroIffOrderPositive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.NonzeroOfOrderZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Places.RationalIffDegreeOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.MemOfNonnegative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.NonnegativeOfMem
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.StrictUltrametricEquality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.Constants
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Divisors.DegreeSum
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Divisors.DegreeSumSupport
section
open Polynomial Filter Topology AlgebraicCurve Module
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
section lin
variable (k : Type) [NontriviallyNormedField k] {L I : Type} [AddCommGroup L] [Module k L]
def Cv (𝓕 : Filter I) (u : I → L) (x : L) : Prop := (∃ V : Submodule k L, FiniteDimensional k V ∧ ∀ i, u i ∈ V) ∧
  ∀ φ : L →ₗ[k] k, Tendsto (fun i => φ (u i)) 𝓕 (𝓝 (φ x))
def IsApproximatedBySubspaces (𝓕 : Filter I) (W : I → Submodule k L) (W₀ : Submodule k L) : Prop :=
  ∀ w ∈ W₀, ∃ u : I → L, (∀ i, u i ∈ W i) ∧ Cv k 𝓕 u w
end lin
section ff
variable {k L : Type} [Field k] [Field L] [Algebra k L]
structure IsFunctionFieldOver (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (t : L) : Prop where
  tr : Transcendental k t
  fd : FiniteDimensional (IntermediateField.adjoin k ({t} : Set L)) L
def IsDiv (f : L) (D : Divisor k L) : Prop := f ≠ 0 ∧ ∀ P, D P = P.ord f
def IsPol (t : L) (D₀ : Divisor k L) : Prop := ∀ P, D₀ P = max 0 (-P.ord t)
structure RR (k L : Type) [Field k] [Field L] [Algebra k L] (g : ℤ) (c : ℕ) : Prop where
  cur : IsCurveOver k L
  fin : ∀ D : Divisor k L, FiniteDimensional k (LSpace D)
  eq : ∀ D : Divisor k L, (c : ℤ) ≤ D.degree → (ell D : ℤ) = D.degree + 1 - g
  lt : ∀ D D' : Divisor k L, (c : ℤ) ≤ D.degree → D'.degree < D.degree → ell D' < ell D
def HasPoleOrderLe (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (t : L) (m : ℕ) (f : L) : Prop :=
  IsIntegral (Algebra.adjoin k ({t} : Set L)) f ∧ IsIntegral (Algebra.adjoin k ({t⁻¹} : Set L)) (f / t ^ m)
structure Mod (Φ : k[X][Y]) (t y : L) : Prop where
  monic : Φ.Monic
  irr : Irreducible Φ
  tr : Transcendental k t
  root : (Φ.map (mapRingHom (algebraMap k L))).evalEval t y = 0
  gen : IntermediateField.adjoin k ({t, y} : Set L) = ⊤
end ff
structure Arc (k : Type) {L : Type} [NontriviallyNormedField k] [Field L] [Algebra k L] (t : L) where
  B : Set k
  op : IsOpen B
  ne : B.Nonempty
  P : k → Place k L
  deg : ∀ τ ∈ B, (P τ).deg = 1
  ord : ∀ τ ∈ B, t - algebraMap k L τ ≠ 0 ∧ (P τ).ord (t - algebraMap k L τ) = 1
  dif : ∀ τ ∈ B, ∀ f ∈ (P τ).toValuationSubring, (∀ᶠ s in 𝓝 τ, f ∈ (P s).toValuationSubring) ∧
    ∃ f', HasStrictDerivAt (fun s => (P s).evalAt f) f' τ
def Arc.dv {k L : Type} [NontriviallyNormedField k] [Field L] [Algebra k L] {t : L} (A : Arc k t) (G : k →₀ ℕ) :
    Divisor k L := G.sum fun τ n => Finsupp.single (A.P τ) (n : ℤ)
def Arc.sm {k L : Type} [NontriviallyNormedField k] [Field L] [Algebra k L] {t : L} (A : Arc k t) (T : Finset k) :
    Divisor k L := ∑ τ ∈ T, Finsupp.single (A.P τ) (1 : ℤ)

namespace T
def LimitCalculus : Prop := ∀ (k : Type) [NontriviallyNormedField k] [ProperSpace k] (L I : Type) [Field L] [Algebra k L]
  (𝓕 : Filter I), (∀ x : L, Cv k 𝓕 (fun _ => x) x) ∧
  (∀ (u u' : I → L) x x', Cv k 𝓕 u x → Cv k 𝓕 u' x' → Cv k 𝓕 (fun i => u i + u' i) (x + x') ∧
    Cv k 𝓕 (fun i => u i * u' i) (x * x') ∧ Cv k 𝓕 (fun i => u i - u' i) (x - x')) ∧
  (∀ (c : I → k) c₀ (u : I → L) x, Tendsto c 𝓕 (𝓝 c₀) → Cv k 𝓕 u x → Cv k 𝓕 (fun i => c i • u i) (c₀ • x)) ∧
  (∀ (u : I → L) x x', 𝓕.NeBot → Cv k 𝓕 u x → Cv k 𝓕 u x' → x = x') ∧
  (∀ (u : I → L) x (V : Submodule k L), 𝓕.NeBot → Cv k 𝓕 u x → (∀ᶠ i in 𝓕, u i ∈ V) → x ∈ V) ∧
  (∀ (u : I → L) x, Cv k 𝓕 u x → x ≠ 0 → ∀ᶠ i in 𝓕, u i ≠ 0) ∧
  (∀ (J : Type) (𝓖 : Filter J) (p : J → I) (u : I → L) x, Tendsto p 𝓖 𝓕 → Cv k 𝓕 u x → Cv k 𝓖 (u ∘ p) x) ∧
  ∀ (𝒰 : Ultrafilter I) (s z : I → L) s₀ p₀ (V : Submodule k L), FiniteDimensional k V → (∀ i, z i ∈ V) → s₀ ≠ 0 →
    Cv k (𝒰 : Filter I) s s₀ → Cv k (𝒰 : Filter I) (fun i => s i * z i) p₀ →
    ∃ z₀, Cv k (𝒰 : Filter I) z z₀ ∧ s₀ * z₀ = p₀
def GrassmannianCompactness : Prop := ∀ (k : Type) [NontriviallyNormedField k] [ProperSpace k] (L I : Type) [AddCommGroup L] [Module k L]
  (V : Submodule k L) (W : I → Submodule k L), FiniteDimensional k V → (∀ i, W i ≤ V) →
  (∀ (𝒰 : Ultrafilter I) (r : ℕ), (∀ i, finrank k (W i) = r) →
    ∃ W₀ ≤ V, finrank k W₀ = r ∧ IsApproximatedBySubspaces k (𝒰 : Filter I) W W₀) ∧
  ∀ (𝓕 : Filter I) (W₀ : Submodule k L), FiniteDimensional k W₀ → IsApproximatedBySubspaces k 𝓕 W W₀ →
    (∀ᶠ i in 𝓕, finrank k W₀ ≤ finrank k (W i)) ∧
    (𝓕.NeBot → (∀ i, finrank k (W i) ≤ finrank k W₀) → ∀ (u : I → L) x, (∀ i, u i ∈ W i) → Cv k 𝓕 u x → x ∈ W₀)
def RiemannTheoremSections : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), IsFunctionFieldOver k t →
  (∃ D₀ : Divisor k L, IsPol t D₀ ∧ 0 < D₀.degree ∧ ∀ (m : ℕ) (f : L), f ∈ LSpace ((m : ℤ) • D₀) ↔ HasPoleOrderLe k t m f) ∧
  ((∃ P : Place k L, P.deg = 1) → ∃ g c, RR k L g c) ∧
  ∀ g c, RR k L g c → ∀ (D : Divisor k L) (T : Finset (Place k L)), (c : ℤ) ≤ D.degree →
    ∃ f ∈ LSpace D, f ≠ 0 ∧ ∀ P ∈ T, P.ord f = -D P
def SmoothPointArc : Prop := ∀ (k L : Type) [NontriviallyNormedField k] [ProperSpace k] [CharZero k] [Field L] [Algebra k L]
  (Φ : k[X][Y]) (t y : L), Mod Φ t y → ∀ U : Set (k × k), IsOpen U →
  (∃ p ∈ U, Φ.evalEval p.1 p.2 = 0 ∧ (derivative Φ).evalEval p.1 p.2 ≠ 0) →
  ∃ A : Arc k t, ∀ τ ∈ A.B, y ∈ (A.P τ).toValuationSubring ∧ (τ, (A.P τ).evalAt y) ∈ U
def ArcZerosUnderPerturbation : Prop := ∀ (k L I : Type) [NontriviallyNormedField k] [ProperSpace k] [Field L] [Algebra k L] (t : L)
  (A : Arc k t), (Set.InjOn A.P A.B ∧ A.B.Infinite ∧ (∀ τ ∈ A.B, t ∈ (A.P τ).toValuationSubring) ∧
    (∀ T : Finset k, ↑T ⊆ A.B → (A.sm T).degree = T.card) ∧
    ∀ G : k →₀ ℕ, ↑G.support ⊆ A.B → ∀ τ ∈ A.B, A.dv G (A.P τ) = G τ) ∧
  ∀ (𝓕 : Filter I) (u : I → L) (s : L) (τ₀ : k) (μ : ℤ), τ₀ ∈ A.B → Cv k 𝓕 u s → s ≠ 0 →
    (∀ i, u i = 0 ∨ μ ≤ (A.P τ₀).ord (u i)) →
    ((A.P τ₀).ord s = μ → ∃ U ∈ 𝓝 τ₀, ∀ᶠ i in 𝓕, u i ≠ 0 ∧ (A.P τ₀).ord (u i) = μ ∧
      ∀ τ ∈ U, τ ≠ τ₀ → (A.P τ).ord (u i) = 0) ∧
    ((A.P τ₀).ord s = μ + 1 → ∀ U ∈ 𝓝 τ₀, ∀ᶠ i in 𝓕, u i ≠ 0 ∧ ∃ τ ∈ U, τ ∈ A.B ∧
      (if τ = τ₀ then μ + 1 else 1) ≤ (A.P τ).ord (u i))
def RiemannRochSpaceLimits : Prop := ∀ (k L I : Type) [NontriviallyNormedField k] [ProperSpace k] [CharZero k] [Field L] [Algebra k L]
  (g : ℤ) (c : ℕ), RR k L g c → ∀ (𝒰 : Ultrafilter I) (D : I → Divisor k L) (E : Divisor k L) (N : ℤ), (c : ℤ) ≤ N →
  (∀ i, D i ≤ E) → (∀ i, (D i).degree = N) →
  ∃ D' ≤ E, D'.degree = N ∧ IsApproximatedBySubspaces k (𝒰 : Filter I) (fun i => LSpace (D i)) (LSpace D')
def ArcAuxiliaryStatement : Prop := ∀ (k L : Type) [NontriviallyNormedField k] [ProperSpace k] [CharZero k] [Field L] [Algebra k L]
  (t : L) (A : Arc k t) (g : ℤ) (c : ℕ), IsFunctionFieldOver k t → RR k L g c → ∀ D₀ : Divisor k L, 0 ≤ D₀ → 0 < D₀.degree →
  (∀ τ ∈ A.B, D₀ (A.P τ) = 0) → ∀ n : ℕ, ∃ (m : ℕ) (f : L) (G : k →₀ ℕ), 0 < m ∧ ↑G.support ⊆ A.B ∧
    n ≤ G.support.card ∧ IsDiv f (A.dv G - (m : ℤ) • D₀)
def MultiplePointsSeparate : Prop := ∀ (k L : Type) [NontriviallyNormedField k] [ProperSpace k] [CharZero k] [Field L] [Algebra k L]
  (t : L) (A : Arc k t) (g : ℤ) (c : ℕ), RR k L g c → ∀ D₁ : Divisor k L, (∀ τ ∈ A.B, D₁ (A.P τ) = 0) →
  ∀ (f : L) (G : k →₀ ℕ), ↑G.support ⊆ A.B → c + 1 ≤ G.support.card → IsDiv f (A.dv G - D₁) →
  ∃ (f' : L) (T : Finset k), ↑T ⊆ A.B ∧ T.Nonempty ∧ IsDiv f' (A.sm T - D₁)
def LocalMoretBaillyStable : Prop := ∀ (k L : Type) [NontriviallyNormedField k] [ProperSpace k] [CharZero k] [Field L] [Algebra k L]
  (t : L) (A : Arc k t), IsFunctionFieldOver k t → ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m, 0 < m → m₀ ∣ m → ∃ f : L, HasPoleOrderLe k t m f ∧
    ∀ (I : Type) (𝓕 : Filter I) (u : I → L), (∀ i, HasPoleOrderLe k t m (u i)) → Cv k 𝓕 u f → ∀ᶠ i in 𝓕, u i ≠ 0 ∧
      (∃ τ ∈ A.B, 0 < (A.P τ).ord (u i)) ∧ ∀ Q : Place k L, 0 < Q.ord (u i) → t ∈ Q.toValuationSubring →
        ∃ τ ∈ A.B, Q = A.P τ
def MOD : Prop := ∀ (K : Type) [Field K] (Φ : K[X][Y]), (Φ.Monic → Irreducible Φ →
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (t y : L), Mod Φ t y) ∧
  (∀ (L : Type) [Field L] [Algebra K L] (t y : L), Mod Φ t y → IsFunctionFieldOver K t ∧ IsIntegral (Algebra.adjoin K ({t} : Set L)) y) ∧
  ∀ (k : Type) [Field k] [Algebra K k], (Φ.Monic → Irreducible (Φ.map (mapRingHom (algebraMap K k))) → Irreducible Φ) ∧
    ∀ (L L' : Type) [Field L] [Algebra K L] [Field L'] [Algebra k L'] (t y : L) (t' y' : L'), Mod Φ t y →
    Mod (Φ.map (mapRingHom (algebraMap K k))) t' y' → ∃ ι : L →+* L', ι t = t' ∧ ι y = y' ∧
      (∀ x, ι (algebraMap K L x) = algebraMap k L' (algebraMap K k x)) ∧
      (∀ (J : Type) [Fintype J] (e : J → k) (f : J → L), LinearIndependent K e →
        ∑ j, algebraMap k L' (e j) * ι (f j) = 0 → ∀ j, f j = 0) ∧
      (CharZero K → ∀ z : L', IsIntegral (Algebra.adjoin k ({t'} : Set L')) z →
        ∃ (n : ℕ) (e : Fin n → k) (f : Fin n → L), LinearIndependent K e ∧ z = ∑ j, algebraMap k L' (e j) * ι (f j))
structure LinearlyDisjointExtension (K k : Type) {L L' : Type} [Field K] [Field k] [Algebra K k] [Field L] [Algebra K L] [Field L']
    [Algebra k L'] (ι : L →+* L') : Prop where
  comm : ∀ x, ι (algebraMap K L x) = algebraMap k L' (algebraMap K k x)
  ind : ∀ (J : Type) [Fintype J] (e : J → k) (f : J → L), LinearIndependent K e →
    ∑ j, algebraMap k L' (e j) * ι (f j) = 0 → ∀ j, f j = 0
def IntegralityDescendsConstantExtension : Prop := ∀ (K k L L' : Type) [Field K] [CharZero K] [Field k] [Algebra K k] [Field L] [Algebra K L] [Field L']
  [Algebra k L'] (ι : L →+* L'), LinearlyDisjointExtension K k ι → ∀ x : L, IsFunctionFieldOver K x → (∀ f : L,
    IsIntegral (Algebra.adjoin K ({x} : Set L)) f → IsIntegral (Algebra.adjoin k ({ι x} : Set L')) (ι f)) ∧
  ∀ (n : ℕ) (e : Fin n → k) (f : Fin n → L), LinearIndependent K e →
    IsIntegral (Algebra.adjoin k ({ι x} : Set L')) (∑ j, algebraMap k L' (e j) * ι (f j)) →
    ∀ j, IsIntegral (Algebra.adjoin K ({x} : Set L)) (f j)
def GlobalFunctionZeros : Prop := ∀ (K Kb L : Type) [Field K] [CharZero K] [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [Field L]
  [Algebra K L] (t f : L), IsFunctionFieldOver K t → f ≠ 0 → IsIntegral (Algebra.adjoin K ({t} : Set L)) f →
  ¬ IsIntegral (Algebra.adjoin K ({t} : Set L)) f⁻¹ →
  ∃ ψ : integralClosure (Algebra.adjoin K ({t} : Set L)) L →+* Kb, (∀ x : K, ∀ h, ψ ⟨algebraMap K L x, h⟩ = algebraMap K Kb x) ∧
    (∀ h, ψ ⟨f, h⟩ = 0) ∧
    ∀ (k L' M : Type) [Field k] [Algebra K k] [Field L'] [Algebra k L'] [Field M] [Algebra k M] (ι : L →+* L')
      (σ : Kb →+* M), LinearlyDisjointExtension K k ι → IsFunctionFieldOver k (ι t) → (∀ x : K, σ (algebraMap K Kb x) = algebraMap k M (algebraMap K k x)) →
      ∃ Q : Place k L', 0 < Q.ord (ι f) ∧ ∀ z, ι z.1 ∈ Q.toValuationSubring ∧
        (Q.deg = 1 → σ (ψ z) = algebraMap k M (Q.evalAt (ι z.1)))
end T
end MoretBaillyTheory
end
end
section
open Filter Topology Module
noncomputable section
namespace MoretBaillyTheory.SubspaceConvergence
section mod
variable {k : Type} [NontriviallyNormedField k] {L I : Type} [AddCommGroup L] [Module k L]

theorem exists_coords (V : Submodule k L) [FiniteDimensional k V] :
    ∃ (n : ℕ) (p : L →ₗ[k] (Fin n → k)) (q : (Fin n → k) →ₗ[k] L),
      (∀ v ∈ V, q (p v) = v) ∧ (∀ a, p (q a) = a) ∧ (∀ a, q a ∈ V) ∧ n = finrank k V := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective V.subtype (Submodule.ker_subtype V)
  let e := (finBasis k V).equivFun
  have hπ' : ∀ v : V, π (v : L) = v := fun v => LinearMap.congr_fun hπ v
  refine ⟨finrank k V, e.toLinearMap ∘ₗ π, V.subtype ∘ₗ e.symm.toLinearMap, ?_, ?_, ?_, rfl⟩
  · intro v hv
    have h := hπ' ⟨v, hv⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
    rw [h]; simp
  · intro a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
    rw [hπ']; simp
  · intro a; simp

theorem tendsto_map {𝓕 : Filter I} {u : I → L} {x : L} (h : Cv k 𝓕 u x) {n : ℕ}
    (p : L →ₗ[k] (Fin n → k)) : Tendsto (fun i => p (u i)) 𝓕 (𝓝 (p x)) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  exact h.2 ((LinearMap.proj j) ∘ₗ p)

theorem converges_of_tendsto_coord {V : Submodule k L} [FiniteDimensional k V] {n : ℕ} {p : L →ₗ[k] (Fin n → k)}
    {q : (Fin n → k) →ₗ[k] L} (hq : ∀ v ∈ V, q (p v) = v) {𝓕 : Filter I} {u : I → L}
    {a : Fin n → k} (hu : ∀ i, u i ∈ V) (h : Tendsto (fun i => p (u i)) 𝓕 (𝓝 a)) :
    Cv k 𝓕 u (q a) := by
  refine ⟨⟨V, inferInstance, hu⟩, fun φ => ?_⟩
  have hc : Continuous (φ ∘ₗ q) := LinearMap.continuous_on_pi _
  have h2 := (hc.tendsto a).comp h
  refine h2.congr fun i => ?_
  simp [hq _ (hu i)]

theorem converges_const (𝓕 : Filter I) (x : L) : Cv k 𝓕 (fun _ => x) x :=
  ⟨⟨k ∙ x, inferInstance, fun _ => Submodule.mem_span_singleton_self x⟩, fun _ => tendsto_const_nhds⟩

theorem converges_add₂ {𝓕 : Filter I} {u u' : I → L} {x x' : L} (h : Cv k 𝓕 u x) (h' : Cv k 𝓕 u' x') :
    Cv k 𝓕 (fun i => u i + u' i) (x + x') := by
  obtain ⟨⟨V, hV, hu⟩, h1⟩ := h
  obtain ⟨⟨V', hV', hu'⟩, h2⟩ := h'
  refine ⟨⟨V ⊔ V', inferInstance, fun i =>
    Submodule.add_mem _ (Submodule.mem_sup_left (hu i)) (Submodule.mem_sup_right (hu' i))⟩, fun φ => ?_⟩
  simpa only [map_add] using (h1 φ).add (h2 φ)

theorem converges_sub {𝓕 : Filter I} {u u' : I → L} {x x' : L} (h : Cv k 𝓕 u x) (h' : Cv k 𝓕 u' x') :
    Cv k 𝓕 (fun i => u i - u' i) (x - x') := by
  obtain ⟨⟨V, hV, hu⟩, h1⟩ := h
  obtain ⟨⟨V', hV', hu'⟩, h2⟩ := h'
  refine ⟨⟨V ⊔ V', inferInstance, fun i =>
    Submodule.sub_mem _ (Submodule.mem_sup_left (hu i)) (Submodule.mem_sup_right (hu' i))⟩, fun φ => ?_⟩
  simpa only [map_sub] using (h1 φ).sub (h2 φ)

theorem converges_smul₂ {𝓕 : Filter I} {c : I → k} {c₀ : k} {u : I → L} {x : L} (hc : Tendsto c 𝓕 (𝓝 c₀))
    (h : Cv k 𝓕 u x) : Cv k 𝓕 (fun i => c i • u i) (c₀ • x) := by
  obtain ⟨⟨V, hV, hu⟩, h1⟩ := h
  refine ⟨⟨V, hV, fun i => V.smul_mem _ (hu i)⟩, fun φ => ?_⟩
  simpa only [map_smul, smul_eq_mul] using hc.mul (h1 φ)

theorem converges_unique {𝓕 : Filter I} [𝓕.NeBot] {u : I → L} {x x' : L} (h : Cv k 𝓕 u x)
    (h' : Cv k 𝓕 u x') : x = x' := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique (h.2 φ) (h'.2 φ)

theorem mem_of_converges₂ {𝓕 : Filter I} [𝓕.NeBot] {u : I → L} {x : L} {V : Submodule k L} (h : Cv k 𝓕 u x)
    (hV : ∀ᶠ i in 𝓕, u i ∈ V) : x ∈ V := by
  by_contra hx
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hx
  have h0 : Tendsto (fun i => f (u i)) 𝓕 (𝓝 0) :=
    tendsto_const_nhds.congr' (hV.mono fun i hi => (LinearMap.mem_ker.1 (hle hi)).symm)
  exact hf (tendsto_nhds_unique (h.2 f) h0)

theorem eventually_ne_zero_of_converges {𝓕 : Filter I} {u : I → L} {x : L} (h : Cv k 𝓕 u x) (hx : x ≠ 0) :
    ∀ᶠ i in 𝓕, u i ≠ 0 := by
  have : ¬ ∀ φ : Dual k L, φ x = 0 := fun h0 => hx ((Module.forall_dual_apply_eq_zero_iff k x).1 h0)
  obtain ⟨φ, hφ⟩ := not_forall.1 this
  filter_upwards [(h.2 φ).eventually_ne hφ] with i hi h0
  exact hi (by simp [h0])

theorem converges_comp_tendsto {J : Type} {𝓖 : Filter J} {𝓕 : Filter I} {p : J → I} {u : I → L} {x : L}
    (hp : Tendsto p 𝓖 𝓕) (h : Cv k 𝓕 u x) : Cv k 𝓖 (u ∘ p) x := by
  obtain ⟨⟨V, hV, hu⟩, h1⟩ := h
  exact ⟨⟨V, hV, fun j => hu _⟩, fun φ => (h1 φ).comp hp⟩

theorem exists_lim_of_bdd [ProperSpace k] {n : ℕ} (𝒰 : Ultrafilter I) (a : I → Fin n → k) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), ‖a i‖ ≤ C) : ∃ a₀, Tendsto a (𝒰 : Filter I) (𝓝 a₀) := by
  have hc := isCompact_closedBall (0 : Fin n → k) C
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds (𝒰.map a) (by
    simp only [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [h] with i hi
    simpa using hi)
  exact ⟨x, hx⟩

theorem shell [ProperSpace k] {n : ℕ} (𝒰 : Ultrafilter I) (a : I → Fin n → k)
    (h : ∀ᶠ i in (𝒰 : Filter I), a i ≠ 0) :
    ∃ d : I → k, (∀ i, d i ≠ 0) ∧ (∀ᶠ i in (𝒰 : Filter I), ‖d i‖ * ‖a i‖ ≤ 1) ∧
      ∃ a₀, a₀ ≠ 0 ∧ Tendsto (fun i => d i • a i) (𝒰 : Filter I) (𝓝 a₀) := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm k
  have hex : ∀ i, ∃ d : k, d ≠ 0 ∧ (a i ≠ 0 → ‖d • a i‖ < 1 ∧ 1 / ‖c‖ ≤ ‖d • a i‖) := by
    intro i
    by_cases hi : a i = 0
    · exact ⟨1, one_ne_zero, fun h => (h hi).elim⟩
    · obtain ⟨d, hd, h1, h2, -⟩ := rescale_to_shell hc one_pos hi
      exact ⟨d, hd, fun _ => ⟨h1, h2⟩⟩
  choose d hd hs using hex
  have hb : ∀ᶠ i in (𝒰 : Filter I), ‖d i • a i‖ ≤ 1 := h.mono fun i hi => (hs i hi).1.le
  obtain ⟨a₀, ha⟩ := exists_lim_of_bdd 𝒰 _ 1 hb
  refine ⟨d, hd, hb.mono fun i hi => by simpa [norm_smul] using hi, a₀, ?_, ha⟩
  have hge : 1 / ‖c‖ ≤ ‖a₀‖ := ge_of_tendsto ha.norm (h.mono fun i hi => (hs i hi).2)
  intro h0
  rw [h0, norm_zero] at hge
  have : 0 < 1 / ‖c‖ := by have := one_pos.trans hc; positivity
  linarith
end mod
section fld
variable {k : Type} [NontriviallyNormedField k] {L I : Type} [Field L] [Algebra k L]

theorem cont_bil {n m : ℕ} (q : (Fin n → k) →ₗ[k] L) (q' : (Fin m → k) →ₗ[k] L) (φ : L →ₗ[k] k) :
    Continuous fun ab : (Fin n → k) × (Fin m → k) => φ (q ab.1 * q' ab.2) := by
  have : (fun ab : (Fin n → k) × (Fin m → k) => φ (q ab.1 * q' ab.2)) = fun ab =>
      ∑ j, ∑ l, (ab.1 j * ab.2 l) * φ (q (fun t => if j = t then 1 else 0) * q' (fun t => if l = t then 1 else 0)) := by
    funext ab
    rw [LinearMap.pi_apply_eq_sum_univ q ab.1, LinearMap.pi_apply_eq_sum_univ q' ab.2,
      Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  rw [this]
  refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun l _ => ?_
  exact (((continuous_apply j).comp continuous_fst).mul
    ((continuous_apply l).comp continuous_snd)).mul continuous_const

theorem converges_mul {𝓕 : Filter I} {u u' : I → L} {x x' : L} (h : Cv k 𝓕 u x) (h' : Cv k 𝓕 u' x') :
    Cv k 𝓕 (fun i => u i * u' i) (x * x') := by
  obtain ⟨V, hV, hu⟩ := h.1
  obtain ⟨V', hV', hu'⟩ := h'.1
  refine ⟨⟨V * V', Module.Finite.iff_fg.2 (Submodule.FG.mul (Module.Finite.iff_fg.1 hV)
    (Module.Finite.iff_fg.1 hV')), fun i => Submodule.mul_mem_mul (hu i) (hu' i)⟩, fun φ => ?_⟩
  rcases 𝓕.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  have hx : x ∈ V := mem_of_converges₂ h (Eventually.of_forall hu)
  have hx' : x' ∈ V' := mem_of_converges₂ h' (Eventually.of_forall hu')
  obtain ⟨n, p, q, hq, -, -⟩ := exists_coords V
  obtain ⟨m, p', q', hq', -, -⟩ := exists_coords V'
  have t := ((cont_bil q q' φ).tendsto (p x, p' x')).comp
    ((tendsto_map h p).prodMk_nhds (tendsto_map h' p'))
  simp only [hq x hx, hq' x' hx'] at t
  refine t.congr fun i => ?_
  simp [hq _ (hu i), hq' _ (hu' i)]

theorem exists_converges_quotient [ProperSpace k] (𝒰 : Ultrafilter I) {s z : I → L} {s₀ p₀ : L} {V : Submodule k L}
    [FiniteDimensional k V] (hz : ∀ i, z i ∈ V) (hs : s₀ ≠ 0) (h1 : Cv k (𝒰 : Filter I) s s₀)
    (h2 : Cv k (𝒰 : Filter I) (fun i => s i * z i) p₀) :
    ∃ z₀, Cv k (𝒰 : Filter I) z z₀ ∧ s₀ * z₀ = p₀ := by
  obtain ⟨n, p, q, hq, hpq, -⟩ := exists_coords V
  by_cases hb : ∃ C, ∀ᶠ i in (𝒰 : Filter I), ‖p (z i)‖ ≤ C
  · obtain ⟨C, hC⟩ := hb
    obtain ⟨a, ha⟩ := exists_lim_of_bdd 𝒰 _ C hC
    have hz₀ := converges_of_tendsto_coord hq hz ha
    exact ⟨q a, hz₀, converges_unique (converges_mul h1 hz₀) h2⟩
  · have hb' : ∀ C : ℝ, ∀ᶠ i in (𝒰 : Filter I), C < ‖p (z i)‖ := fun C => by
      have := Ultrafilter.eventually_not.2 (not_exists.1 hb C)
      simpa using this
    have hne : ∀ᶠ i in (𝒰 : Filter I), p (z i) ≠ 0 :=
      (hb' 0).mono fun i hi h => by simp [h] at hi
    obtain ⟨d, hd0, hdb, a, ha0, ha⟩ := shell 𝒰 _ hne
    have hdt : Tendsto d (𝒰 : Filter I) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hb' (1 / ε), hdb] with i h3 h4
      rw [dist_zero_right]
      have h5 : 1 < ε * ‖p (z i)‖ := by
        rw [div_lt_iff₀' hε] at h3; exact h3
      by_contra hcon
      have h6 : ε ≤ ‖d i‖ := not_lt.1 hcon
      have h7 : 0 ≤ ‖p (z i)‖ := norm_nonneg _
      nlinarith
    have hw : ∀ i, d i • z i ∈ V := fun i => V.smul_mem _ (hz i)
    have hcv : Cv k (𝒰 : Filter I) (fun i => d i • z i) (q a) :=
      converges_of_tendsto_coord hq hw (by simpa only [map_smul] using ha)
    have h3 := converges_smul₂ hdt h2
    have h4 := converges_mul h1 hcv
    have h5 : (fun i => d i • (s i * z i)) = fun i => s i * (d i • z i) := by
      funext i; rw [mul_smul_comm]
    rw [h5] at h3
    have h6 : s₀ * q a = 0 := by
      rw [converges_unique h4 h3, zero_smul]
    have h7 : q a = 0 := (mul_eq_zero.1 h6).resolve_left hs
    exact (ha0 (by rw [← hpq a, h7, map_zero])).elim
end fld
end MoretBaillyTheory.SubspaceConvergence
end
end
section
open Filter Topology Module
noncomputable section
namespace MoretBaillyTheory.SubspaceConvergence
variable {k : Type} [NontriviallyNormedField k] {L I : Type} [AddCommGroup L] [Module k L]

theorem fr_le {𝓕 : Filter I} {W : I → Submodule k L} {W₀ : Submodule k L} [FiniteDimensional k W₀]
    (hfd : ∀ i, FiniteDimensional k (W i)) (hAp : IsApproximatedBySubspaces k 𝓕 W W₀) :
    ∀ᶠ i in 𝓕, finrank k W₀ ≤ finrank k (W i) := by
  obtain ⟨n, p, q, -, hpq, hqV, hn⟩ := exists_coords W₀
  have hex : ∀ j : Fin n, ∃ u : I → L, (∀ i, u i ∈ W i) ∧ Cv k 𝓕 u (q (Pi.single j 1)) :=
    fun j => hAp _ (hqV _)
  choose u hu hc using hex
  let M : I → Matrix (Fin n) (Fin n) k := fun i j l => p (u j i) l
  have hM : Tendsto M 𝓕 (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    have h1 := tendsto_map (hc j) p
    rw [hpq] at h1
    have h2 : (Pi.single j 1 : Fin n → k) = (1 : Matrix (Fin n) (Fin n) k) j := by
      funext l
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h2] at h1
    exact h1
  have hdet : Tendsto (fun i => (M i).det) 𝓕 (𝓝 1) := by
    have h1 := ((Continuous.matrix_det continuous_id (A := fun X : Matrix (Fin n) (Fin n) k => X)).tendsto 1).comp hM
    rw [Function.comp_def] at h1
    simpa using h1
  filter_upwards [hdet.eventually_ne one_ne_zero] with i hi
  have hli : LinearIndependent k (M i).row := Matrix.linearIndependent_rows_of_det_ne_zero hi
  have hli2 : LinearIndependent k (fun j => u j i) := LinearIndependent.of_comp p hli
  have hli3 : LinearIndependent k (fun j => (⟨u j i, hu j i⟩ : W i)) :=
    LinearIndependent.of_comp (W i).subtype hli2
  have := hfd i
  have h4 := hli3.fintype_card_le_finrank
  rw [Fintype.card_fin] at h4
  omega

theorem fr_mem {𝓕 : Filter I} [𝓕.NeBot] {W : I → Submodule k L} {W₀ : Submodule k L}
    [FiniteDimensional k W₀] (hfd : ∀ i, FiniteDimensional k (W i)) (hAp : IsApproximatedBySubspaces k 𝓕 W W₀)
    (hle : ∀ i, finrank k (W i) ≤ finrank k W₀) {u : I → L} {x : L} (hu : ∀ i, u i ∈ W i)
    (hc : Cv k 𝓕 u x) : x ∈ W₀ := by
  by_contra hx
  have hlt : W₀ < W₀ ⊔ (k ∙ x) := by
    refine lt_of_le_of_ne le_sup_left fun h => hx ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  have hAp1 : IsApproximatedBySubspaces k 𝓕 W (W₀ ⊔ (k ∙ x)) := by
    intro w hw
    obtain ⟨w₀, h0, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨u₀, hu₀, hc₀⟩ := hAp w₀ h0
    exact ⟨fun i => u₀ i + c • u i, fun i => add_mem (hu₀ i) ((W i).smul_mem c (hu i)),
      converges_add₂ hc₀ (converges_smul₂ tendsto_const_nhds hc)⟩
  obtain ⟨i, hi⟩ := (fr_le hfd hAp1).exists
  have := hle i
  omega

theorem gr1 [ProperSpace k] {V : Submodule k L} [FiniteDimensional k V] {W : I → Submodule k L}
    (hW : ∀ i, W i ≤ V) (𝒰 : Ultrafilter I) {r : ℕ} (hr : ∀ i, finrank k (W i) = r) :
    ∃ W₀ ≤ V, finrank k W₀ = r ∧ IsApproximatedBySubspaces k (𝒰 : Filter I) W W₀ := by
  have hfd : ∀ i, FiniteDimensional k (W i) := fun i => Submodule.finiteDimensional_of_le (hW i)
  let W₀ : Submodule k L :=
    { carrier := {x | ∃ u : I → L, (∀ i, u i ∈ W i) ∧ Cv k (𝒰 : Filter I) u x}
      add_mem' := by
        rintro a b ⟨u, hu, hc⟩ ⟨u', hu', hc'⟩
        exact ⟨_, fun i => add_mem (hu i) (hu' i), converges_add₂ hc hc'⟩
      zero_mem' := ⟨fun _ => 0, fun i => zero_mem _, converges_const _ _⟩
      smul_mem' := by
        rintro c a ⟨u, hu, hc⟩
        exact ⟨_, fun i => (W i).smul_mem c (hu i), converges_smul₂ tendsto_const_nhds hc⟩ }
  have hle : W₀ ≤ V := by
    rintro x ⟨u, hu, hc⟩
    exact mem_of_converges₂ hc (Eventually.of_forall fun i => hW i (hu i))
  have : FiniteDimensional k W₀ := Submodule.finiteDimensional_of_le hle
  have hAp : IsApproximatedBySubspaces k (𝒰 : Filter I) W W₀ := fun w hw => hw
  refine ⟨W₀, hle, le_antisymm ?_ ?_, hAp⟩
  · obtain ⟨i, hi⟩ := (fr_le hfd hAp).exists
    rwa [hr i] at hi
  · by_contra hlt
    have hlt' : finrank k W₀ < r := not_le.1 hlt
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W₀.subtype (Submodule.ker_subtype W₀)
    have hπ' : ∀ v : W₀, π (v : L) = v := fun v => LinearMap.congr_fun hπ v
    have hex : ∀ i, ∃ w : L, w ∈ W i ∧ w ≠ 0 ∧ π w = 0 := by
      intro i
      have := hfd i
      have hne := LinearMap.ker_ne_bot_of_finrank_lt (f := π ∘ₗ (W i).subtype) (by rw [hr i]; exact hlt')
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨y, y.2, by simpa using hy0, by simpa using hy⟩
    choose w hwW hw0 hwπ using hex
    obtain ⟨n, p, q, hq, hpq, hqV, -⟩ := exists_coords V
    have hp0 : ∀ i, p (w i) ≠ 0 := fun i h => hw0 i (by rw [← hq _ (hW i (hwW i)), h, map_zero])
    obtain ⟨d, -, -, a, ha0, ha⟩ := shell 𝒰 (fun i => p (w i)) (Eventually.of_forall hp0)
    have hmemV : ∀ i, d i • w i ∈ V := fun i => V.smul_mem _ (hW i (hwW i))
    have hcv : Cv k (𝒰 : Filter I) (fun i => d i • w i) (q a) :=
      converges_of_tendsto_coord hq hmemV (by simpa only [map_smul] using ha)
    have hx : q a ∈ W₀ := ⟨_, fun i => (W i).smul_mem _ (hwW i), hcv⟩
    have hπ0 : π (q a) = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      have h1 := hcv.2 (φ ∘ₗ π)
      have h2 : Tendsto (fun i => (φ ∘ₗ π) (d i • w i)) (𝒰 : Filter I) (𝓝 0) := by
        simp [hwπ]
      exact tendsto_nhds_unique h1 h2
    have h3 : q a = 0 := by
      have h4 := hπ' ⟨q a, hx⟩
      have h5 : π (q a) = ⟨q a, hx⟩ := h4
      rw [hπ0] at h5
      exact (congrArg Subtype.val h5).symm
    exact ha0 (by rw [← hpq a, h3, map_zero])
end MoretBaillyTheory.SubspaceConvergence
end
end
section
open Filter Topology Module

theorem MoretBaillyTheory.cv : MoretBaillyTheory.T.LimitCalculus := by
  intro k _ _ L I _ _ 𝓕
  refine ⟨fun x => MoretBaillyTheory.SubspaceConvergence.converges_const _ x,
    fun u u' x x' h h' => ⟨MoretBaillyTheory.SubspaceConvergence.converges_add₂ h h', MoretBaillyTheory.SubspaceConvergence.converges_mul h h', MoretBaillyTheory.SubspaceConvergence.converges_sub h h'⟩,
    fun c c₀ u x hc h => MoretBaillyTheory.SubspaceConvergence.converges_smul₂ hc h,
    fun u x x' hne h h' => by have := hne; exact MoretBaillyTheory.SubspaceConvergence.converges_unique h h',
    fun u x V hne h hV => by have := hne; exact MoretBaillyTheory.SubspaceConvergence.mem_of_converges₂ h hV,
    fun u x h hx => MoretBaillyTheory.SubspaceConvergence.eventually_ne_zero_of_converges h hx,
    fun J 𝓖 p u x hp h => MoretBaillyTheory.SubspaceConvergence.converges_comp_tendsto hp h,
    fun 𝒰 s z s₀ p₀ V hV hz hs h1 h2 => by have := hV; exact MoretBaillyTheory.SubspaceConvergence.exists_converges_quotient 𝒰 hz hs h1 h2⟩

theorem MoretBaillyTheory.gr : MoretBaillyTheory.T.GrassmannianCompactness := by
  intro k _ _ L I _ _ V W hV hW
  have := hV
  have hfd : ∀ i, FiniteDimensional k (W i) := fun i => Submodule.finiteDimensional_of_le (hW i)
  refine ⟨fun 𝒰 r hr => MoretBaillyTheory.SubspaceConvergence.gr1 hW 𝒰 hr, fun 𝓕 W₀ h0 hAp => ?_⟩
  have := h0
  exact ⟨MoretBaillyTheory.SubspaceConvergence.fr_le hfd hAp, fun hne hle u x hu hc => by
    have := hne; exact MoretBaillyTheory.SubspaceConvergence.fr_mem hfd hAp hle hu hc⟩

end
section
open AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.RiemannTheoremPlaces
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem isInt_iff (s y : L) : IsIntegral (Algebra.adjoin k ({s} : Set L)) y ↔
    ∀ V : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ V) → s ∈ V → y ∈ V := by
  have h := iInf_valuationSubring_superset (K := L) (s := Set.range (algebraMap k L) ∪ {s})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have h2 : y ∈ (⨅ V : {V : ValuationSubring L // (Set.range (algebraMap k L) ∪ {s}) ⊆ V.toSubring},
      V.1.toSubring) ↔ IsIntegral (Algebra.adjoin k ({s} : Set L)) y := by
    rw [h]; exact Iff.rfl
  rw [← h2, Subring.mem_iInf]
  constructor
  · intro H V h1 h2
    refine H ⟨V, ?_⟩
    rintro x (⟨a, rfl⟩ | rfl)
    · exact h1 a
    · exact h2
  · rintro H ⟨V, hV⟩
    exact H V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))

theorem isInt_iff_place [CharZero k] {t : L} (ft : IsFunctionFieldOver k t) (s y : L) :
    IsIntegral (Algebra.adjoin k ({s} : Set L)) y ↔
      ∀ P : Place k L, s ∈ P.toValuationSubring → y ∈ P.toValuationSubring := by
  rw [isInt_iff]
  constructor
  · intro H P hs
    exact H P.toValuationSubring P.algebraMap_mem' hs
  · intro H V hk hs
    by_cases hV : ∀ z : L, z ∈ V
    · exact hV y
    · push Not at hV
      have := ft.fd
      have : CharZero (IntermediateField.adjoin k ({t} : Set L)) :=
        charZero_of_injective_algebraMap (algebraMap k _).injective
      obtain ⟨P, hP⟩ := Place.exists_toValuationSubring_eq_comap_ringHom_of_isSeparable (K := k) t
        (RingHom.id L) V (by simpa using hk) (by simpa using hV)
      have hP' : P.toValuationSubring = V := by
        rw [hP]; ext z; simp [ValuationSubring.mem_comap]
      rw [← hP'] at hs ⊢
      exact H P hs

def pol (D : Divisor k L) : Divisor k L := D.mapRange (fun n => max 0 (-n)) (by simp)

theorem pol_apply (D : Divisor k L) (P : Place k L) : pol D P = max 0 (-D P) := by
  simp [pol, Finsupp.mapRange_apply]

theorem degree_nonneg {E : Divisor k L} (h : 0 ≤ E) : 0 ≤ Divisor.degree E := by
  simp only [Divisor.degree, Finsupp.liftAddHom_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have := Finsupp.le_def.1 h v
  simp only [AddMonoidHom.coe_mulRight]
  exact mul_nonneg (by simpa using this) (by positivity)

theorem degree_pos {E : Divisor k L} (h : 0 ≤ E) (v : Place k L) (hv : 0 < E v) (hd : 1 ≤ v.deg) :
    0 < Divisor.degree E := by
  have h1 : 0 ≤ E - Finsupp.single v 1 := by
    refine Finsupp.le_def.2 fun w => ?_
    have := Finsupp.le_def.1 h w
    by_cases hw : w = v
    · subst hw; simp; omega
    · simpa [Finsupp.single_apply, Ne.symm hw] using this
  have h2 := degree_nonneg h1
  rw [map_sub, Divisor.degree_single] at h2
  have : (1 : ℤ) ≤ v.deg := by exact_mod_cast hd
  omega

theorem exists_poleDivisor_mem_lSpace_iff [CharZero k] {t : L} (ft : IsFunctionFieldOver k t) : ∃ D₀ : Divisor k L, IsPol t D₀ ∧ 0 < D₀.degree ∧
    ∀ (m : ℕ) (f : L), f ∈ LSpace ((m : ℤ) • D₀) ↔ HasPoleOrderLe k t m f := by
  have := ft.fd
  have cur : IsCurveOver k L := isCurveOver_of_transcendental_of_perfectField ft.tr ft.fd
  have t0 : t ≠ 0 := fun h => ft.tr (h ▸ isAlgebraic_zero)
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := k) t t0
  have polarization_condition : ∀ P, pol D P = max 0 (-P.ord t) := fun P => by rw [pol_apply, hD]
  have hmem : ∀ (P : Place k L) {x : L}, x ≠ 0 → (x ∈ P.toValuationSubring ↔ 0 ≤ P.ord x) :=
    fun P x hx => FermatLemmas.Dup.AlgebraicCurve.Place.mem_iff_ord_nonneg P hx
  refine ⟨pol D, polarization_condition, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Place.exists_ord_neg_of_transcendental (K := k) t ft.tr
    refine degree_pos (Finsupp.le_def.2 fun P => ?_) v ?_ (one_le_deg v)
    · simp [polarization_condition]
    · rw [polarization_condition]; omega
  intro m f
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [HasPoleOrderLe, zero_div]
    exact ⟨fun _ => ⟨isIntegral_zero, isIntegral_zero⟩, fun _ => Submodule.zero_mem _⟩
  have hq : f / t ^ m ≠ 0 := div_ne_zero hf (pow_ne_zero _ t0)
  have key : ∀ P : Place k L, P.ord (f / t ^ m) = P.ord f - m * P.ord t := fun P => by
    rw [div_eq_mul_inv, P.ord_mul hf (inv_ne_zero (pow_ne_zero _ t0)), P.ord_inv, ← zpow_natCast,
      P.ord_zpow]
    ring
  rw [mem_lSpace_iff_ord, or_iff_right hf]
  unfold HasPoleOrderLe
  rw [isInt_iff_place ft, isInt_iff_place ft]
  constructor
  · intro H
    refine ⟨fun P hP => ?_, fun P hP => ?_⟩
    · have h1 := H P
      rw [Finsupp.smul_apply, smul_eq_mul, polarization_condition] at h1
      have h2 := (hmem P t0).1 hP
      rw [max_eq_left (by omega)] at h1
      exact (hmem P hf).2 (by simpa using h1)
    · have h1 := H P
      rw [Finsupp.smul_apply, smul_eq_mul, polarization_condition] at h1
      have h2 := (hmem P (inv_ne_zero t0)).1 hP
      rw [P.ord_inv] at h2
      rw [max_eq_right h2] at h1
      refine (hmem P hq).2 ?_
      rw [key]
      linarith
  · rintro ⟨H1, H2⟩ P
    rw [Finsupp.smul_apply, smul_eq_mul, polarization_condition]
    by_cases h0 : 0 ≤ P.ord t
    · rw [max_eq_left (by omega)]
      have := (hmem P hf).1 (H1 P ((hmem P t0).2 h0))
      simpa using this
    · have h3 : 0 ≤ -P.ord t := by omega
      rw [max_eq_right h3]
      have := (hmem P hq).1 (H2 P ((hmem P (inv_ne_zero t0)).2 (by rw [P.ord_inv]; exact h3)))
      rw [key] at this
      linarith

theorem exists_ne {D : Divisor k L} (h : ell D ≠ 0) : ∃ f ∈ LSpace D, f ≠ 0 := by
  by_contra hh
  push Not at hh
  apply h
  have : LSpace D = ⊥ := (Submodule.eq_bot_iff _).2 hh
  rw [ell, this, finrank_bot]

theorem ell_le [IsCurveOver k L] (hC : ConstantsAreBase k L)
    (hfin : ∀ D : Divisor k L, FiniteDimensional k (LSpace D)) (D : Divisor k L) :
    (ell D : ℤ) ≤ max 0 (Divisor.degree D + 1) := by
  by_cases h : ell D = 0
  · simp [h]
  obtain ⟨f, hfD, hf⟩ := exists_ne h
  obtain ⟨E, hE, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf
  have h0 : (0 : Divisor k L) ≤ D + E := by
    refine Finsupp.le_def.2 fun v => ?_
    have h1 := (mem_lSpace_iff_ord.1 hfD).resolve_left hf v
    rw [Finsupp.add_apply, hE]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have := hfin (D + E)
  have h2 := ell_sub_ell_le_degree_sub_degree h0
  rw [ell_add_of_forall_eq_ord D hf hE, ell_zero_eq_one_of_constantsAreBase hC, map_add, hdeg,
    map_zero] at h2
  refine le_max_of_le_right ?_
  push_cast at h2
  omega

theorem riemann_ell_eq_degree_add_one_sub_genus [IsCurveOver k L] [Nonempty (Place k L)] [FiniteDimensional k (LSpace (0 : Divisor k L))]
    {γ : ℤ} {D₁ : Divisor k L} (h : RiemannGenusReachedAt γ D₁) (D : Divisor k L)
    (hD : Divisor.degree D₁ + γ ≤ Divisor.degree D) : (ell D : ℤ) = Divisor.degree D + 1 - γ := by
  have h1 := h.isMax (D - D₁)
  rw [map_sub] at h1
  have h2 : ell (D - D₁) ≠ 0 := by
    intro h3
    rw [h3] at h1
    push_cast at h1
    omega
  obtain ⟨f, hfD, hf⟩ := exists_ne h2
  obtain ⟨E, hE, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf
  have h0 : D₁ ≤ D + E := by
    refine Finsupp.le_def.2 fun v => ?_
    have h3 := (mem_lSpace_iff_ord.1 hfD).resolve_left hf v
    rw [Finsupp.sub_apply] at h3
    rw [Finsupp.add_apply, hE]
    omega
  have h4 := h.eq_of_ge h0
  rw [ell_add_of_forall_eq_ord D hf hE, map_add, hdeg] at h4
  omega

theorem exists_riemannRoch_of_degree_one_place [CharZero k] {t : L} (ft : IsFunctionFieldOver k t) (P : Place k L) (hP : P.deg = 1) :
    ∃ g c, RR k L g c := by
  have cur : IsCurveOver k L := isCurveOver_of_transcendental_of_perfectField ft.tr ft.fd
  have hC : ConstantsAreBase k L := constantsAreBase_of_deg_eq_one P hP
  have := essFiniteType_of_transcendental_of_finiteDimensional ft.tr ft.fd
  obtain ⟨hn, h0, γ, D₁, h⟩ := stichtenothGenusExists_of_isCurveOver (K := k) (F := L) hC
  have hfin : ∀ D : Divisor k L, FiniteDimensional k (LSpace D) := finiteDimensional_lSpace
  obtain ⟨c', hc'⟩ : ∃ c', c' = Divisor.degree D₁ + γ := ⟨_, rfl⟩
  have hc : (((|c'| + |γ| + 1).toNat : ℕ) : ℤ) = |c'| + |γ| + 1 :=
    Int.toNat_of_nonneg (by positivity)
  have a1 := le_abs_self γ
  have a2 := le_abs_self c'
  have a3 := abs_nonneg c'
  have a4 := abs_nonneg γ
  refine ⟨γ, (|c'| + |γ| + 1).toNat, cur, hfin, fun D hD => ?_, fun D D' hD hlt => ?_⟩
  · exact riemann_ell_eq_degree_add_one_sub_genus h D (by omega)
  · have e := riemann_ell_eq_degree_add_one_sub_genus h D (by omega)
    by_cases hd : c' ≤ Divisor.degree D'
    · have e' := riemann_ell_eq_degree_add_one_sub_genus h D' (by omega)
      omega
    · have e' := ell_le hC hfin D'
      rcases le_total 0 (Divisor.degree D' + 1) with h5 | h5
      · rw [max_eq_right h5] at e'
        omega
      · rw [max_eq_left h5] at e'
        omega

theorem exists_mem_lSpace_ord_eq_neg [CharZero k] {g : ℤ} {c : ℕ} (h : RR k L g c) (P₀ : Place k L) (D : Divisor k L)
    (T : Finset (Place k L)) (hc : (c : ℤ) ≤ D.degree) :
    ∃ f ∈ LSpace D, f ≠ 0 ∧ ∀ P ∈ T, P.ord f = -D P := by
  have cur := h.cur
  let W : Place k L → Submodule k (LSpace D) := fun P =>
    (LSpace (D - Finsupp.single P 1)).comap (LSpace D).subtype
  have hW : ∀ P, W P ≠ ⊤ := by
    intro P hP
    have h1 : LSpace D ≤ LSpace (D - Finsupp.single P 1) := by
      intro x hx
      have : (⟨x, hx⟩ : LSpace D) ∈ W P := hP ▸ Submodule.mem_top
      exact this
    have := h.fin (D - Finsupp.single P 1)
    have h2 := Submodule.finrank_mono h1
    have h3 := h.lt D (D - Finsupp.single P 1) hc (by
      rw [map_sub, Divisor.degree_single]
      have : (1 : ℤ) ≤ P.deg := by exact_mod_cast one_le_deg P
      omega)
    exact absurd h3 (not_lt.2 h2)
  have hs : (⊤ : Submodule k (LSpace D)) ∉ (insert P₀ T).image W := by
    intro hm
    obtain ⟨P, -, hP⟩ := Finset.mem_image.1 hm
    exact hW P hP
  obtain ⟨x, hx⟩ := Set.ne_univ_iff_exists_notMem _ |>.1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  have hx' : ∀ P ∈ insert P₀ T, x.1 ∉ LSpace (D - Finsupp.single P 1) := by
    intro P hP hm
    apply hx
    simp only [Set.mem_iUnion]
    exact ⟨W P, Finset.mem_image_of_mem W hP, hm⟩
  have hf : x.1 ≠ 0 := fun h0 => hx' P₀ (Finset.mem_insert_self _ _) (h0 ▸ Submodule.zero_mem _)
  have hxD := (mem_lSpace_iff_ord.1 x.2).resolve_left hf
  refine ⟨x.1, x.2, hf, fun P hP => ?_⟩
  have h1 := hx' P (Finset.mem_insert_of_mem hP)
  rw [mem_lSpace_iff_ord] at h1
  push Not at h1
  obtain ⟨Q, hQ⟩ := h1.2
  rw [Finsupp.sub_apply] at hQ
  by_cases hPQ : Q = P
  · subst hPQ
    have := hxD Q
    simp only [Finsupp.single_eq_same] at hQ
    omega
  · have := hxD Q
    rw [Finsupp.single_eq_of_ne hPQ] at hQ
    omega

end MoretBaillyTheory.RiemannTheoremPlaces
end
end
section
open AlgebraicCurve
namespace MoretBaillyTheory

theorem riemannTheta₂ : MoretBaillyTheory.T.RiemannTheoremSections := by
  intro k L _ _ _ _ t ft
  refine ⟨RiemannTheoremPlaces.exists_poleDivisor_mem_lSpace_iff ft, fun ⟨P, hP⟩ => RiemannTheoremPlaces.exists_riemannRoch_of_degree_one_place ft P hP, ?_⟩
  intro g c h D T hc
  have := ft.fd
  obtain ⟨P₀, -⟩ := Place.exists_ord_neg_of_transcendental (K := k) t ft.tr
  exact RiemannTheoremPlaces.exists_mem_lSpace_ord_eq_neg h P₀ D T hc

end MoretBaillyTheory
end
section
open Polynomial Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.ZerosOfLinearCombinations

section place
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem evalAt_add (P : Place k L) (hP : P.IsRational) {f g : L}
    (hf : f ∈ P.toValuationSubring) (hg : g ∈ P.toValuationSubring) :
    P.evalAt (f + g) = P.evalAt f + P.evalAt g := by
  have hfg : f + g ∈ P.toValuationSubring := add_mem hf hg
  apply P.algebraMap_residueField_injective
  rw [map_add, P.algebraMap_evalAt hP hf, P.algebraMap_evalAt hP hg, P.algebraMap_evalAt hP hfg,
    ← map_add]
  rfl

theorem evalAt_zero (P : Place k L) : P.evalAt (0 : L) = 0 := by
  have := P.evalAt_algebraMap (0 : k)
  rwa [map_zero] at this

theorem smul_mem (P : Place k L) (c : k) {f : L} (hf : f ∈ P.toValuationSubring) :
    c • f ∈ P.toValuationSubring := by
  rw [Algebra.smul_def]
  exact mul_mem (P.algebraMap_mem' c) hf

theorem evalAt_smul (P : Place k L) (hP : P.IsRational) (c : k) {f : L}
    (hf : f ∈ P.toValuationSubring) : P.evalAt (c • f) = c * P.evalAt f := by
  rw [Algebra.smul_def, P.evalAt_mul hP (P.algebraMap_mem' c) hf, P.evalAt_algebraMap]

theorem sum_mem_eval {ι : Type} (S : Finset ι) (P : Place k L) (hP : P.IsRational) (c : ι → k) (e : ι → L)
    (he : ∀ a, e a ∈ P.toValuationSubring) :
    (∑ a ∈ S, c a • e a) ∈ P.toValuationSubring ∧
      P.evalAt (∑ a ∈ S, c a • e a) = ∑ a ∈ S, c a * P.evalAt (e a) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [evalAt_zero P]⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := smul_mem P (c a) (he a)
    exact ⟨add_mem h1 ih.1, by rw [evalAt_add P hP h1 ih.1, evalAt_smul P hP _ (he a), ih.2]⟩

theorem ord_eq_zero_of_eval_ne (P : Place k L) (hP : P.IsRational) {f : L} (hf0 : f ≠ 0)
    (hf : f ∈ P.toValuationSubring) (h : P.evalAt f ≠ 0) : P.ord f = 0 := by
  have h0 := FermatLemmas.Dup.AlgebraicCurve.Place.ord_nonneg_of_mem P hf
  have h1 := (P.evalAt_eq_zero_iff_one_le_ord hP hf0 hf).not.mp h
  omega

end place

section arc
variable {k L : Type} [NontriviallyNormedField k] [Field L] [Algebra k L] {t : L} (A : Arc k t)

theorem rat {τ : k} (h : τ ∈ A.B) : (A.P τ).IsRational :=
  (A.P τ).isRational_iff_deg_eq_one.mpr (A.deg τ h)

theorem sub_mem {τ : k} (h : τ ∈ A.B) : t - algebraMap k L τ ∈ (A.P τ).toValuationSubring :=
  FermatLemmas.Dup.AlgebraicCurve.Place.mem_of_ord_nonneg _ (A.ord τ h).1 (by rw [(A.ord τ h).2]; omega)

theorem t_mem {τ : k} (h : τ ∈ A.B) : t ∈ (A.P τ).toValuationSubring := by
  have := add_mem (sub_mem A h) ((A.P τ).algebraMap_mem' τ)
  simpa using this

theorem sub_ne {τ τ' : k} (h : τ ∈ A.B) (hne : τ' ≠ τ) :
    t - algebraMap k L τ' ≠ 0 ∧ (A.P τ).ord (t - algebraMap k L τ') = 0 := by
  have hc : algebraMap k L (τ - τ') ≠ 0 := by
    simpa [sub_eq_zero] using hne.symm
  have e : t - algebraMap k L τ' = algebraMap k L (τ - τ') + (t - algebraMap k L τ) := by
    rw [map_sub]; ring
  have ho : (A.P τ).ord (algebraMap k L (τ - τ')) = 0 := (A.P τ).ord_algebraMap _
  have hlt : (A.P τ).ord (algebraMap k L (τ - τ')) < (A.P τ).ord (t - algebraMap k L τ) := by
    rw [ho, (A.ord τ h).2]; omega
  have key := (A.P τ).ord_add_eq_of_lt hc (A.ord τ h).1 hlt
  rw [← e, ho] at key
  refine ⟨?_, key⟩
  intro h0
  have hz : algebraMap k L (τ - τ') = -(t - algebraMap k L τ) := by
    rw [e] at h0; exact eq_neg_of_add_eq_zero_left h0
  have h1 := FermatLemmas.Dup.AlgebraicCurve.Place.mem_of_ord_nonneg (A.P τ) hc (by omega)
  have h2 : (A.P τ).evalAt (t - algebraMap k L τ) = 0 :=
    ((A.P τ).evalAt_eq_zero_iff_one_le_ord (rat A h) (A.ord τ h).1 (sub_mem A h)).mpr
      (by rw [(A.ord τ h).2])
  have h3 := (A.P τ).evalAt_algebraMap (τ - τ')
  have h4 := evalAt_smul (A.P τ) (rat A h) (-1) (sub_mem A h)
  rw [h2, mul_zero, neg_smul, one_smul, ← hz, h3] at h4
  exact hne (sub_eq_zero.mp h4).symm

theorem eval_sub {τ τ₀ : k} (h : τ ∈ A.B) :
    t - algebraMap k L τ₀ ∈ (A.P τ).toValuationSubring ∧
      (A.P τ).evalAt (t - algebraMap k L τ₀) = τ - τ₀ := by
  have e : t - algebraMap k L τ₀ = (t - algebraMap k L τ) + algebraMap k L (τ - τ₀) := by
    rw [map_sub]; ring
  have hm := (A.P τ).algebraMap_mem' (τ - τ₀)
  have h2 : (A.P τ).evalAt (t - algebraMap k L τ) = 0 :=
    ((A.P τ).evalAt_eq_zero_iff_one_le_ord (rat A h) (A.ord τ h).1 (sub_mem A h)).mpr
      (by rw [(A.ord τ h).2])
  rw [e]
  refine ⟨add_mem (sub_mem A h) hm, ?_⟩
  rw [evalAt_add _ (rat A h) (sub_mem A h) hm, h2, (A.P τ).evalAt_algebraMap, zero_add]

theorem injOn : Set.InjOn A.P A.B := by
  intro τ h τ' h' e
  by_contra hne
  have := (sub_ne A h (τ' := τ') (fun x => hne x.symm)).2
  rw [e, (A.ord τ' h').2] at this
  omega

theorem infinite : A.B.Infinite := by
  obtain ⟨x, hx⟩ := A.ne
  exact infinite_of_mem_nhds x (A.op.mem_nhds hx)

theorem arc_sm_degree_eq_card (T : Finset k) (hT : (↑T : Set k) ⊆ A.B) : (A.sm T).degree = T.card := by
  unfold Arc.sm
  rw [map_sum]
  have : ∀ τ ∈ T, Divisor.degree (Finsupp.single (A.P τ) (1 : ℤ)) = 1 := by
    intro τ h
    rw [Divisor.degree_single, A.deg τ (hT h)]; simp
  rw [Finset.sum_congr rfl this]
  simp

theorem arcDivisor_apply_place (G : k →₀ ℕ) (hG : (↑G.support : Set k) ⊆ A.B) {τ : k} (h : τ ∈ A.B) :
    A.dv G (A.P τ) = G τ := by
  unfold Arc.dv
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hs : τ ∈ G.support
  · rw [Finset.sum_eq_single τ]
    · simp
    · intro b hb hne
      rw [Finsupp.single_apply, if_neg]
      intro e
      exact hne (injOn A (hG hb) h e)
    · intro hh; exact absurd hs hh
  · have h0 : G τ = 0 := by simpa using hs
    rw [h0, Finset.sum_eq_zero]
    · simp
    · intro b hb
      rw [Finsupp.single_apply, if_neg]
      intro e
      exact hs (injOn A (hG hb) h e ▸ hb)

end arc
end MoretBaillyTheory.ZerosOfLinearCombinations
end
end
section
open AlgebraicCurve Module
noncomputable section
namespace MoretBaillyTheory.DivisorSections
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem ord_ge {D : Divisor k L} {f : L} (hf : f ≠ 0) (hm : f ∈ LSpace D) (P : Place k L) :
    -D P ≤ P.ord f := (mem_lSpace_iff_ord.1 hm).resolve_left hf P

theorem mul_mem_l {A B : Divisor k L} {a b : L} (ha : a ∈ LSpace A) (hb : b ∈ LSpace B) :
    a * b ∈ LSpace (A + B) := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [zero_mul]; exact Submodule.zero_mem _
  rcases eq_or_ne b 0 with rfl | h1
  · rw [mul_zero]; exact Submodule.zero_mem _
  refine mem_lSpace_iff_ord.2 (Or.inr fun v => ?_)
  rw [v.ord_mul h0 h1, Finsupp.add_apply]
  linarith [ord_ge h0 ha v, ord_ge h1 hb v]

theorem exists_sup [HasPrincipalDivisors k L] (B : Finset L) (hB : B.Nonempty) (h0 : ∀ b ∈ B, b ≠ 0) :
    ∃ D : Divisor k L, ∀ P : Place k L, (∃ b ∈ B, D P = -P.ord b) ∧ ∀ b ∈ B, -P.ord b ≤ D P := by
  classical
  revert h0
  induction hB using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro h0
    obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := k) (F := L) a (h0 a (by simp))
    refine ⟨-D, fun P => ⟨⟨a, by simp, by simp [hD]⟩, fun b hb => ?_⟩⟩
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [hD]
  | cons a s ha hs ih =>
    intro h0
    obtain ⟨D₁, h₁⟩ := ih (fun b hb => h0 b (by simp [hb]))
    obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := k) (F := L) a (h0 a (by simp))
    refine ⟨D₁ ⊔ -D, fun P => ?_⟩
    have e : (D₁ ⊔ -D) P = max (D₁ P) (-(P.ord a)) := by simp [Finsupp.sup_apply, hD]
    rw [e]
    constructor
    · rcases le_total (D₁ P) (-(P.ord a)) with h | h
      · exact ⟨a, by simp, max_eq_right h⟩
      · obtain ⟨b, hb, eb⟩ := (h₁ P).1
        exact ⟨b, by simp [hb], by rw [max_eq_left h, eb]⟩
    · intro b hb
      rw [Finset.mem_cons] at hb
      rcases hb with rfl | hb
      · exact le_max_right _ _
      · exact le_max_of_le_left ((h₁ P).2 b hb)

theorem avoid {V ι : Type} [Infinite k] [AddCommGroup V] [Module k V] (W : Submodule k V)
    (hW : W ≠ ⊥) (A : Finset ι) (U : ι → Submodule k V) (h : ∀ i ∈ A, ¬ W ≤ U i) :
    ∃ s ∈ W, s ≠ 0 ∧ ∀ i ∈ A, s ∉ U i := by
  classical
  let S : Finset (Subspace k W) := insert ⊥ (A.image fun i => (U i).comap W.subtype)
  have hT : (⊤ : Subspace k W) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun e => hW ?_, fun i hi e => h i hi ?_⟩
    · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have h1 : (⟨x, hx⟩ : W) ∈ (⊥ : Submodule k W) := by rw [← e]; exact Submodule.mem_top
      have h2 : (⟨x, hx⟩ : W) = 0 := (Submodule.mem_bot k).1 h1
      exact congrArg Subtype.val h2
    · intro x hx
      have h1 : (⟨x, hx⟩ : W) ∈ (U i).comap W.subtype := by rw [e]; exact Submodule.mem_top
      exact h1
  have hne := Subspace.biUnion_ne_univ_of_top_notMem hT
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ p ∈ S, (p : Set W) := by
    by_contra hc
    push_neg at hc
    exact hne (Set.eq_univ_of_forall hc)
  simp only [Set.mem_iUnion, not_exists] at hx
  refine ⟨x.1, x.2, fun e => ?_, fun i hi hm => ?_⟩
  · refine hx ⊥ (by simp [S]) ?_
    have : x = 0 := Subtype.ext e
    simp [this]
  · exact hx ((U i).comap W.subtype) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)) hm

def mu (H : Divisor k L) (s₁ s₂ : L) : (LSpace H × LSpace H) →ₗ[k] L :=
  (LinearMap.mulRight k s₁ ∘ₗ (LSpace H).subtype).coprod
    (LinearMap.mulRight k s₂ ∘ₗ (LSpace H).subtype)

theorem mu_apply (H : Divisor k L) (s₁ s₂ : L) (x : LSpace H × LSpace H) :
    mu H s₁ s₂ x = (x.1 : L) * s₁ + (x.2 : L) * s₂ := by
  simp [mu]

theorem rank_mu (hfin : ∀ D : Divisor k L, FiniteDimensional k (LSpace D)) {H D' : Divisor k L}
    {s₁ s₂ : L} (h1 : s₁ ≠ 0) (h2 : s₂ ≠ 0)
    (hmin : ∀ P : Place k L, P.ord s₁ = -D' P ∨ P.ord s₂ = -D' P) :
    2 * ell H ≤ finrank k (LinearMap.range (mu H s₁ s₂)) + ell (H - D') := by
  haveI := hfin H
  haveI := hfin (H - D')
  set μ := mu H s₁ s₂ with hμ
  let f : LinearMap.ker μ →ₗ[k] L := (LinearMap.mulRight k s₂⁻¹) ∘ₗ (LSpace H).subtype ∘ₗ
    LinearMap.fst k _ _ ∘ₗ (LinearMap.ker μ).subtype
  have fa : ∀ x : LinearMap.ker μ, f x = ((x.1.1 : LSpace H) : L) * s₂⁻¹ := fun x => rfl
  have hf : ∀ x, f x ∈ LSpace (H - D') := by
    intro x
    have hx : ((x.1.1 : LSpace H) : L) * s₁ + ((x.1.2 : LSpace H) : L) * s₂ = 0 := by
      rw [← mu_apply]; exact LinearMap.mem_ker.1 x.2
    rw [fa]
    set a : L := ((x.1.1 : LSpace H) : L) with ha
    set b : L := ((x.1.2 : LSpace H) : L) with hb
    have ma : a ∈ LSpace H := x.1.1.2
    have mb : -b ∈ LSpace H := neg_mem x.1.2.2
    set y := a * s₂⁻¹ with hy
    rcases eq_or_ne y 0 with h0 | h0
    · rw [h0]; exact Submodule.zero_mem _
    have e2 : y * s₂ = a := by rw [hy]; field_simp
    have e1 : y * s₁ = -b := by
      rw [hy]; field_simp; linear_combination hx
    refine mem_lSpace_iff_ord.2 (Or.inr fun P => ?_)
    rw [Finsupp.sub_apply]
    rcases hmin P with h | h
    · have g1 := ord_ge (mul_ne_zero h0 h1) (e1 ▸ mb) P
      rw [P.ord_mul h0 h1, h] at g1
      linarith
    · have g1 := ord_ge (mul_ne_zero h0 h2) (e2 ▸ ma) P
      rw [P.ord_mul h0 h2, h] at g1
      linarith
  let φ : LinearMap.ker μ →ₗ[k] LSpace (H - D') := f.codRestrict _ hf
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hx0 : ((x.1.1 : LSpace H) : L) * s₂⁻¹ = ((y.1.1 : LSpace H) : L) * s₂⁻¹ := by
      rw [← fa x, ← fa y]; exact congrArg Subtype.val hxy
    have a0 : ((x.1.1 : LSpace H) : L) = ((y.1.1 : LSpace H) : L) :=
      mul_right_cancel₀ (inv_ne_zero h2) hx0
    have kx : ((x.1.1 : LSpace H) : L) * s₁ + ((x.1.2 : LSpace H) : L) * s₂ = 0 := by
      rw [← mu_apply]; exact LinearMap.mem_ker.1 x.2
    have ky : ((y.1.1 : LSpace H) : L) * s₁ + ((y.1.2 : LSpace H) : L) * s₂ = 0 := by
      rw [← mu_apply]; exact LinearMap.mem_ker.1 y.2
    have b0 : ((x.1.2 : LSpace H) : L) = ((y.1.2 : LSpace H) : L) := by
      refine mul_right_cancel₀ h2 ?_
      rw [a0] at kx
      linear_combination kx - ky
    exact Subtype.ext (Prod.ext (Subtype.ext a0) (Subtype.ext b0))
  have e1 := LinearMap.finrank_le_finrank_of_injective hinj
  have e2 := LinearMap.finrank_range_add_finrank_ker μ
  rw [Module.finrank_prod] at e2
  unfold ell
  omega

end MoretBaillyTheory.DivisorSections
end
end
section
open AlgebraicCurve Module Filter
noncomputable section
namespace MoretBaillyTheory.DivisorSections

theorem exists_sections {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L]
    [HasPrincipalDivisors k L] (W : Submodule k L) [FiniteDimensional k W] (hW : W ≠ ⊥)
    (E : Divisor k L) (hWE : W ≤ LSpace E) :
    ∃ (D' : Divisor k L) (s₁ s₂ : L), D' ≤ E ∧ W ≤ LSpace D' ∧ s₁ ∈ W ∧ s₂ ∈ W ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧
      ∀ P : Place k L, P.ord s₁ = -D' P ∨ P.ord s₂ = -D' P := by
  classical
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional W).2 inferInstance
  have hBne : (S.erase 0).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    refine hW ?_
    rw [← hS]
    refine Submodule.span_eq_bot.2 fun x hx => ?_
    by_contra hx0
    have : x ∈ S.erase 0 := Finset.mem_erase.2 ⟨hx0, hx⟩
    simp [hc] at this
  have hB0 : ∀ b ∈ S.erase 0, b ≠ 0 := fun b hb => (Finset.mem_erase.1 hb).1
  have hBW : ∀ b ∈ S.erase 0, b ∈ W := fun b hb => by
    rw [← hS]; exact Submodule.subset_span (Finset.mem_of_mem_erase hb)
  obtain ⟨D', hD'⟩ := exists_sup (k := k) (S.erase 0) hBne hB0
  have hWD' : W ≤ LSpace D' := by
    rw [← hS]
    refine Submodule.span_le.2 fun x hx => ?_
    by_cases h0 : x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact mem_lSpace_iff_ord.2 (Or.inr fun P => by
        have := (hD' P).2 x (Finset.mem_erase.2 ⟨h0, hx⟩)
        linarith)
  have hD'E : D' ≤ E := by
    intro P
    obtain ⟨b, hb, e⟩ := (hD' P).1
    have := ord_ge (hB0 b hb) (hWE (hBW b hb)) P
    rw [e]; linarith
  obtain ⟨s₁, hs₁⟩ := hBne
  obtain ⟨Z, hZ, -⟩ := HasPrincipalDivisors.exists_divisor (K := k) (F := L) s₁ (hB0 s₁ hs₁)
  obtain ⟨s₂, m₂, h₂, av⟩ := avoid W hW (D' + Z).support
    (fun P => LSpace (D' - Finsupp.single P 1)) (fun P _ hle => by
      obtain ⟨b, hb, e⟩ := (hD' P).1
      have := ord_ge (hB0 b hb) (hle (hBW b hb)) P
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at this
      linarith)
  refine ⟨D', s₁, s₂, hD'E, hWD', hBW s₁ hs₁, m₂, hB0 s₁ hs₁, h₂, fun P => ?_⟩
  by_cases hP : P ∈ (D' + Z).support
  · right
    by_contra hne
    have ge := ord_ge h₂ (hWD' m₂) P
    refine av P hP (mem_lSpace_iff_ord.2 (Or.inr fun Q => ?_))
    have gQ := ord_ge h₂ (hWD' m₂) Q
    by_cases hQ : Q = P
    · subst hQ
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same]
      omega
    · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQ]
      omega
  · left
    rw [Finsupp.notMem_support_iff, Finsupp.add_apply, hZ] at hP
    linarith

theorem aux (cv : T.LimitCalculus) (gr : T.GrassmannianCompactness) {k L I : Type} [NontriviallyNormedField k] [ProperSpace k]
    [CharZero k] [Field L] [Algebra k L] {g : ℤ} {c : ℕ} (R : RR k L g c) (𝒰 : Ultrafilter I)
    (D : I → Divisor k L) (E : Divisor k L) (N : ℤ) (hN : (c : ℤ) ≤ N) (hDE : ∀ i, D i ≤ E)
    (hdeg : ∀ i, (D i).degree = N) (P₀ : Place k L) :
    ∃ D' ≤ E, D'.degree = N ∧ IsApproximatedBySubspaces k (𝒰 : Filter I) (fun i => LSpace (D i)) (LSpace D') := by
  have cur := R.cur
  have hfin := R.fin
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have hne : (𝒰 : Filter I).NeBot := 𝒰.neBot
  obtain ⟨i₀⟩ : Nonempty I := Filter.nonempty_of_neBot (𝒰 : Filter I)
  have hell : ∀ i, (ell (D i) : ℤ) = N + 1 - g := fun i => by
    rw [R.eq (D i) (by rw [hdeg i]; exact hN), hdeg]
  have hP₀ : (1 : ℤ) ≤ P₀.deg := by exact_mod_cast one_le_deg P₀
  have hr : 0 < ell (D i₀) := by
    have := R.lt (D i₀) (D i₀ - Finsupp.single P₀ 1) (by rw [hdeg]; exact hN)
      (by rw [map_sub, Divisor.degree_single]; omega)
    omega
  obtain ⟨W, hWV, hWr, hWap⟩ := (gr k L I (LSpace E) (fun i => LSpace (D i)) (hfin E)
    (fun i => lSpace_mono (hDE i))).1 𝒰 (ell (D i₀)) (fun i => by
      have := hell i; have := hell i₀; show ell (D i) = _; omega)
  have := hfin E
  have hWf : FiniteDimensional k W := Submodule.finiteDimensional_of_le hWV
  have hWbot : W ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hWr; omega
  obtain ⟨D', s₁, s₂, hD'E, hWD', m₁, m₂, h₁, h₂, hmin⟩ := exists_sections W hWbot E hWV
  set d := D'.degree with hd
  obtain ⟨H, hH0, hHd⟩ : ∃ H : Divisor k L, 0 ≤ H ∧ (c : ℤ) + |d| ≤ H.degree := by
    refine ⟨Finsupp.single P₀ ((c : ℤ) + |d|), fun P => ?_, ?_⟩
    · have : 0 ≤ (c : ℤ) + |d| := by positivity
      by_cases h : P₀ = P
      · simpa [h] using this
      · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
    · rw [Divisor.degree_single]
      have : 0 ≤ (c : ℤ) + |d| := by positivity
      nlinarith
  have hdabs := abs_nonneg d
  have hdle := le_abs_self d
  have rk := rank_mu hfin (H := H) (D' := D') h₁ h₂ hmin
  have eH := R.eq H (by omega)
  have eHD := R.eq (H - D') (by rw [map_sub]; omega)
  rw [map_sub] at eHD
  have hap : IsApproximatedBySubspaces k (𝒰 : Filter I) (fun i => LSpace (H + D i)) (LinearMap.range (mu H s₁ s₂)) := by
    rintro w ⟨x, rfl⟩
    obtain ⟨cc, cm, -⟩ := cv k L I (𝒰 : Filter I)
    obtain ⟨u₁, hu₁, c₁⟩ := hWap s₁ m₁
    obtain ⟨u₂, hu₂, c₂⟩ := hWap s₂ m₂
    refine ⟨fun i => (x.1 : L) * u₁ i + (x.2 : L) * u₂ i, fun i =>
      add_mem (mul_mem_l x.1.2 (hu₁ i)) (mul_mem_l x.2.2 (hu₂ i)), ?_⟩
    rw [mu_apply]
    exact (cm _ _ _ _ (cm _ _ _ _ (cc x.1) c₁).2.1 (cm _ _ _ _ (cc x.2) c₂).2.1).1
  have := hfin H
  have hrf : FiniteDimensional k (LinearMap.range (mu H s₁ s₂)) := inferInstance
  obtain ⟨i, hi⟩ := ((gr k L I (LSpace (H + E)) (fun i => LSpace (H + D i)) (hfin _)
    (fun i => lSpace_mono (add_le_add_right (hDE i) H))).2 (𝒰 : Filter I) _ hrf hap).1.exists
  have eHi := R.eq (H + D i) (by rw [map_add, hdeg]; omega)
  rw [map_add, hdeg] at eHi
  have hle : d ≤ N := by
    have h1 : (finrank k (LinearMap.range (mu H s₁ s₂)) : ℤ) ≤ ell (H + D i) := by exact_mod_cast hi
    have h2 : (2 * (ell H : ℤ)) ≤ finrank k (LinearMap.range (mu H s₁ s₂)) + ell (H - D') := by
      exact_mod_cast rk
    omega
  have := hfin D'
  have hWle : finrank k W ≤ ell D' := Submodule.finrank_mono hWD'
  have heq : d = N := by
    by_contra hc
    have := R.lt (D i₀) D' (by rw [hdeg]; exact hN) (by rw [hdeg]; omega)
    omega
  have eD' := R.eq D' (by omega)
  have hWeq : W = LSpace D' := Submodule.eq_of_le_of_finrank_eq hWD' (by
    have := hell i₀
    have : (finrank k W : ℤ) = ell D' := by rw [hWr, this, eD', ← hd, heq]
    exact_mod_cast this)
  exact ⟨D', hD'E, heq, hWeq ▸ hWap⟩

end MoretBaillyTheory.DivisorSections

namespace MoretBaillyTheory

theorem clo (cv : MoretBaillyTheory.T.LimitCalculus) (gr : MoretBaillyTheory.T.GrassmannianCompactness) : MoretBaillyTheory.T.RiemannRochSpaceLimits := by
  intro k L I _ _ _ _ _ g c R 𝒰 D E N hN hDE hdeg
  by_cases hP : Nonempty (Place k L)
  · obtain ⟨P₀⟩ := hP
    exact DivisorSections.aux cv gr R 𝒰 D E N hN hDE hdeg P₀
  · have hE : IsEmpty (Place k L) := not_nonempty_iff.1 hP
    have hne : (𝒰 : Filter I).NeBot := 𝒰.neBot
    obtain ⟨i₀⟩ : Nonempty I := Filter.nonempty_of_neBot (𝒰 : Filter I)
    have hD : ∀ i, D i = D i₀ := fun i => Finsupp.ext fun P => isEmptyElim P
    refine ⟨D i₀, hDE i₀, hdeg i₀, fun w hw => ⟨fun _ => w, fun i => ?_, (cv k L I _).1 w⟩⟩
    show w ∈ LSpace (D i)
    rw [hD i]; exact hw

end MoretBaillyTheory

end
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.DivisorLimits

section div
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem deg_nonneg {Z : Divisor k L} (h : 0 ≤ Z) : 0 ≤ Z.degree := by
  rw [Divisor.degree_eq_sum]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (h v) (Int.natCast_nonneg _)

theorem deg_mono {Y Z : Divisor k L} (h : Y ≤ Z) : Y.degree ≤ Z.degree := by
  have := deg_nonneg (sub_nonneg.2 h)
  rw [map_sub] at this; linarith

theorem eq_of_le_deg [IsCurveOver k L] {Y Z : Divisor k L} (h : Y ≤ Z) (hd : Z.degree = Y.degree) : Z = Y := by
  have h0 : 0 ≤ Z - Y := sub_nonneg.2 h
  have h1 : (Z - Y).degree = 0 := by rw [map_sub, hd, sub_self]
  rw [Divisor.degree_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun v _ => mul_nonneg (h0 v) (Int.natCast_nonneg _))] at h1
  rw [← sub_eq_zero]
  ext v
  by_contra hv
  have h2 := h1 v (Finsupp.mem_support_iff.2 hv)
  have h3 := one_le_deg v
  rcases mul_eq_zero.1 h2 with h4 | h4
  · exact hv h4
  · omega

theorem mul_mem {X Y : Divisor k L} {a b : L} (ha : a ∈ LSpace X) (hb : b ∈ LSpace Y) :
    a * b ∈ LSpace (X + Y) := by
  rw [mem_lSpace_iff] at *
  intro v
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (ha v) (hb v)

theorem ord_ge {X : Divisor k L} {a : L} (ha : a ∈ LSpace X) (h0 : a ≠ 0) (v : Place k L) : -X v ≤ v.ord a :=
  (mem_lSpace_iff_ord.1 ha).resolve_left h0 v

theorem finrank_mul {s : L} (hs : s ≠ 0) (W : Submodule k L) :
    finrank k (W.map (LinearMap.mulLeft k s)) = finrank k W :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) W).finrank_eq.symm

theorem ell_eq {g : ℤ} {c : ℕ} (rr : RR k L g c) {X Y : Divisor k L} (h : X.degree = Y.degree)
    (hc : (c : ℤ) ≤ Y.degree) : finrank k (LSpace X) = finrank k (LSpace Y) := by
  have h1 := rr.eq X (h ▸ hc)
  have h2 := rr.eq Y hc
  rw [h, ← h2] at h1
  exact_mod_cast h1
end div

section arc
variable {k L : Type} [NontriviallyNormedField k] [Field L] [Algebra k L] {t : L} (A : Arc k t)

theorem converges_congr₂ {I : Type} {F : Filter I} {u u' : I → L} {x : L} (h : Cv k F u x) (V : Submodule k L)
    (hV : FiniteDimensional k V) (hu : ∀ i, u' i ∈ V) (he : ∀ᶠ i in F, u i = u' i) : Cv k F u' x :=
  ⟨⟨V, hV, hu⟩, fun φ => (h.2 φ).congr' (he.mono fun i hi => by simp only [hi])⟩

theorem arcReducedDivisor_nonneg (T : Finset k) : 0 ≤ A.sm T := by
  unfold Arc.sm
  exact Finset.sum_nonneg fun τ _ => Finsupp.single_nonneg.2 zero_le_one

theorem arcReducedDivisor_apply_place (hi : Set.InjOn A.P A.B) {T : Finset k} (hT : ↑T ⊆ A.B) {τ : k} (hτ : τ ∈ T) :
    A.sm T (A.P τ) = 1 := by
  unfold Arc.sm
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single τ]
  · simp
  · intro σ hσ hne
    exact Finsupp.single_eq_of_ne fun h => hne (hi (hT hσ) (hT hτ) (by first | exact h | exact h.symm))
  · exact fun h => absurd hτ h

theorem exists_place_of_arcReducedDivisor_ne_zero {T : Finset k} {v : Place k L} (h : A.sm T v ≠ 0) : ∃ τ ∈ T, v = A.P τ := by
  unfold Arc.sm at h
  rw [Finsupp.finset_sum_apply] at h
  obtain ⟨τ, hτ, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨τ, hτ, ?_⟩
  by_contra h2
  exact h1 (Finsupp.single_eq_of_ne (by first | exact h2 | exact Ne.symm h2))

theorem arcReducedDivisor_le (hi : Set.InjOn A.P A.B) {T : Finset k} (hT : ↑T ⊆ A.B) {Z : Divisor k L} (h0 : 0 ≤ Z)
    (h1 : ∀ τ ∈ T, 1 ≤ Z (A.P τ)) : A.sm T ≤ Z := by
  intro v
  by_cases h : A.sm T v = 0
  · rw [h]; exact h0 v
  · obtain ⟨τ, hτ, rfl⟩ := exists_place_of_arcReducedDivisor_ne_zero A h
    rw [arcReducedDivisor_apply_place A hi hT hτ]; exact h1 τ hτ

theorem arcDivisor_add (G G' : k →₀ ℕ) : A.dv (G + G') = A.dv G + A.dv G' := by
  unfold Arc.dv
  apply Finsupp.sum_add_index'
  · simp
  · intro a b c; simp

theorem arcDivisor_zero : A.dv 0 = 0 := by simp [Arc.dv]

def ind (T : Finset k) : k →₀ ℕ := ∑ τ ∈ T, Finsupp.single τ 1

theorem ind_apply (T : Finset k) (τ : k) : ind T τ = if τ ∈ T then 1 else 0 := by
  unfold ind
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply]

theorem arcDivisor_indicator (T : Finset k) : A.dv (ind T) = A.sm T := by
  unfold ind Arc.sm
  induction T using Finset.induction_on with
  | empty => simp [arcDivisor_zero]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, arcDivisor_add, ih]
    simp [Arc.dv]

theorem arcDivisor_nsmul (m : ℕ) (G : k →₀ ℕ) : A.dv (m • G) = (m : ℤ) • A.dv G := by
  induction m with
  | zero => simp [arcDivisor_zero]
  | succ m ih => rw [succ_nsmul, arcDivisor_add, ih, Nat.cast_succ, add_smul, one_smul]

theorem exists_G {T₀ R T : Finset k} (h0 : ↑T₀ ⊆ A.B) (hR : R ⊆ T₀) (hT : ↑T ⊆ A.B) {m : ℕ} (hm : 0 < m) :
    ∃ G : k →₀ ℕ, ↑G.support ⊆ A.B ∧ T₀.card - R.card ≤ G.support.card ∧
      A.dv G = A.sm T - A.sm R + (m : ℤ) • A.sm T₀ := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨m • ind T₀ + ind (T₀ \ R) + ind T, ?_, ?_, ?_⟩
  · intro τ hτ
    by_contra hB
    have a1 : τ ∉ T₀ := fun h => hB (h0 h)
    have a2 : τ ∉ T := fun h => hB (hT h)
    simp [ind_apply, a1, a2] at hτ
  · rw [← Finset.card_sdiff_of_subset hR]
    apply Finset.card_le_card
    intro τ hτ
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply, ind_apply (T₀ \ R), if_pos hτ]
    omega
  · rw [arcDivisor_add, arcDivisor_add, arcDivisor_nsmul, arcDivisor_indicator, arcDivisor_indicator, arcDivisor_indicator]
    have : A.sm (T₀ \ R) = A.sm T₀ - A.sm R := Finset.sum_sdiff_eq_sub hR
    rw [this, Nat.cast_succ, add_smul, one_smul]; abel
end arc

theorem exists_pairs : ∃ V : Ultrafilter (ℕ × ℕ), Tendsto Prod.fst (V : Filter (ℕ × ℕ)) (hyperfilter ℕ) ∧
    Tendsto Prod.snd (V : Filter (ℕ × ℕ)) (hyperfilter ℕ) ∧ ∀ᶠ p in (V : Filter (ℕ × ℕ)), p.1 < p.2 := by
  have hne : (((hyperfilter ℕ : Filter ℕ) ×ˢ (hyperfilter ℕ : Filter ℕ)) ⊓ 𝓟 {p : ℕ × ℕ | p.1 < p.2}).NeBot := by
    rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨t1, h1, t2, h2, h⟩ := mem_prod_iff.1 hU
    obtain ⟨j, hj⟩ := Filter.nonempty_of_mem h1
    obtain ⟨j', hj', hlt⟩ := Filter.nonempty_of_mem
      (inter_mem h2 (Nat.hyperfilter_le_atTop (Ioi_mem_atTop j)))
    exact ⟨(j, j'), h ⟨hj, hj'⟩, hlt⟩
  have hle := Ultrafilter.of_le
    (((hyperfilter ℕ : Filter ℕ) ×ˢ (hyperfilter ℕ : Filter ℕ)) ⊓ 𝓟 {p : ℕ × ℕ | p.1 < p.2})
  exact ⟨_, tendsto_fst.mono_left (hle.trans inf_le_left), tendsto_snd.mono_left (hle.trans inf_le_left),
    le_principal_iff.1 (hle.trans inf_le_right)⟩
end MoretBaillyTheory.DivisorLimits
end
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.DivisorLimits

variable {k L I : Type} [NontriviallyNormedField k] [ProperSpace k] [Field L] [Algebra k L] {g : ℤ} {c : ℕ}

theorem lim_mem (gr : T.GrassmannianCompactness) (rr : RR k L g c) (U : Ultrafilter I) {D : I → Divisor k L} {D' E : Divisor k L}
    (hE : ∀ i, D i ≤ E) (hd : ∀ i, (D i).degree = D'.degree) (hc : (c : ℤ) ≤ D'.degree)
    (ap : IsApproximatedBySubspaces k (U : Filter I) (fun i => LSpace (D i)) (LSpace D')) {u : I → L} {x : L}
    (hu : ∀ i, u i ∈ LSpace (D i)) (hx : Cv k (U : Filter I) u x) : x ∈ LSpace D' :=
  ((gr k L I (LSpace E) (fun i => LSpace (D i)) (rr.fin E) (fun i => lSpace_mono (hE i))).2 U (LSpace D')
    (rr.fin D') ap).2 inferInstance (fun i => (ell_eq rr (hd i) hc).le) u x hu hx

theorem ap_sub (cv : T.LimitCalculus) (gr : T.GrassmannianCompactness) (rr : RR k L g c) (U : Ultrafilter I) {D : I → Divisor k L}
    {D' E R : Divisor k L} (hE : ∀ i, D i ≤ E) (hd : ∀ i, (D i).degree = D'.degree) (hR : 0 ≤ R)
    (hc : (c : ℤ) ≤ (D' - R).degree) (hRE : ∀ v, R v ≠ 0 → D' v = E v)
    (ap : IsApproximatedBySubspaces k (U : Filter I) (fun i => LSpace (D i)) (LSpace D')) :
    IsApproximatedBySubspaces k (U : Filter I) (fun i => LSpace (D i - R)) (LSpace (D' - R)) := by
  have hc' : (c : ℤ) ≤ D'.degree := hc.trans (deg_mono (sub_le_self _ hR))
  obtain ⟨W, -, hW, apW⟩ := (gr k L I (LSpace E) (fun i => LSpace (D i - R)) (rr.fin E)
    (fun i => lSpace_mono ((sub_le_self _ hR).trans (hE i)))).1 U (finrank k (LSpace (D' - R)))
    (fun i => ell_eq rr (by rw [map_sub, map_sub, hd]) hc)
  have := rr.fin (D' - R)
  have hle : W ≤ LSpace (D' - R) := by
    intro w hw
    obtain ⟨u, hu, hc⟩ := apW w hw
    have h1 : w ∈ LSpace D' := lim_mem gr rr U hE hd hc' ap (fun i => lSpace_mono (sub_le_self _ hR) (hu i)) hc
    have h2 : w ∈ LSpace (E - R) := (cv k L I U).2.2.2.2.1 u w _ inferInstance hc
      (Eventually.of_forall fun i => lSpace_mono (sub_le_sub_right (hE i) R) (hu i))
    rw [mem_lSpace_iff] at *
    intro v
    by_cases hv : R v = 0
    · simpa [hv] using h1 v
    · simpa [hRE v hv] using h2 v
  rwa [Submodule.eq_of_le_of_finrank_eq hle hW] at apW

theorem ap_comp (cv : T.LimitCalculus) {J : Type} {F : Filter I} {G : Filter J} {p : J → I} (hp : Tendsto p G F)
    {W : I → Submodule k L} {W₀ : Submodule k L} (ap : IsApproximatedBySubspaces k F W W₀) : IsApproximatedBySubspaces k G (fun j => W (p j)) W₀ := by
  intro w hw
  obtain ⟨u, hu, hc⟩ := ap w hw
  exact ⟨u ∘ p, fun j => hu _, (cv k L I F).2.2.2.2.2.2.1 J G p u w hp hc⟩

variable [CharZero k] {t : L}

theorem ap_ne (cv : T.LimitCalculus) (riemannTheta₂ : T.RiemannTheoremSections) (ff : IsFunctionFieldOver k t) (rr : RR k L g c) (U : Filter I) {F : I → Divisor k L}
    {F' E : Divisor k L} (hE : ∀ i, F i ≤ E) (hc : ∀ i, (c : ℤ) ≤ (F i).degree)
    (ap : IsApproximatedBySubspaces k U (fun i => LSpace (F i)) (LSpace F')) {s : L} (hs : s ∈ LSpace F') (h0 : s ≠ 0) :
    ∃ u : I → L, (∀ i, u i ∈ LSpace (F i) ∧ u i ≠ 0) ∧ Cv k U u s := by
  obtain ⟨u, hu, hcv⟩ := ap s hs
  choose f hf hf0 _ using fun i => (riemannTheta₂ k L t ff).2.2 g c rr (F i) ∅ (hc i)
  have h1 : ∀ i, (if u i = 0 then f i else u i) ∈ LSpace (F i) ∧ (if u i = 0 then f i else u i) ≠ 0 := by
    intro i
    split_ifs with h
    exacts [⟨hf i, hf0 i⟩, ⟨hu i, h⟩]
  refine ⟨_, h1, converges_congr₂ hcv (LSpace E) (rr.fin E) (fun i => lSpace_mono (hE i) (h1 i).1) ?_⟩
  exact ((cv k L I U).2.2.2.2.2.1 u s hcv h0).mono fun i hi => (if_neg hi).symm

theorem pair (cv : T.LimitCalculus) (gr : T.GrassmannianCompactness) (riemannTheta₂ : T.RiemannTheoremSections) (ff : IsFunctionFieldOver k t) (rr : RR k L g c) (U : Ultrafilter I)
    {F G : I → Divisor k L} {F' G' E : Divisor k L} (hE : ∀ i, G i ≤ E)
    (hF : ∀ i, (F i).degree = F'.degree) (hG : ∀ i, (G i).degree = G'.degree)
    (hcF : (c : ℤ) ≤ F'.degree) (hcG : (c : ℤ) ≤ (G' - F').degree) (hFG : F' ≤ G')
    (apF : IsApproximatedBySubspaces k (U : Filter I) (fun i => LSpace (F i)) (LSpace F'))
    (apG : IsApproximatedBySubspaces k (U : Filter I) (fun i => LSpace (G i)) (LSpace G'))
    {s : I → L} {s₀ : L} (hs : ∀ i, s i ∈ LSpace (F i) ∧ s i ≠ 0) (h0 : s₀ ≠ 0)
    (hcv : Cv k (U : Filter I) s s₀) :
    ∃ h : I → L, (∀ i, h i ∈ LSpace (G i - F i)) ∧ Cv k (U : Filter I) (fun i => s i * h i) s₀ := by
  have hcG' : (c : ℤ) ≤ G'.degree := hcF.trans (deg_mono hFG)
  have key : ∀ i, ∀ a ∈ LSpace (F i), ∀ b ∈ LSpace (G i - F i), a * b ∈ LSpace (G i) := by
    intro i a ha b hb
    simpa using mul_mem ha hb
  obtain ⟨X, -, hX, apX⟩ := (gr k L I (LSpace E)
    (fun i => (LSpace (G i - F i)).map (LinearMap.mulLeft k (s i))) (rr.fin E)
    (by rintro i _ ⟨b, hb, rfl⟩; exact lSpace_mono (hE i) (key i _ (hs i).1 b hb))).1 U
    (finrank k (LSpace (G' - F')))
    (fun i => (finrank_mul (hs i).2 _).trans (ell_eq rr (by rw [map_sub, map_sub, hF, hG]) hcG))
  have apX' : ∀ x ∈ X, ∃ h : I → L, (∀ i, h i ∈ LSpace (G i - F i)) ∧
      Cv k (U : Filter I) (fun i => s i * h i) x := by
    intro x hx
    obtain ⟨u, hu, hc⟩ := apX x hx
    choose h hh he using hu
    exact ⟨h, hh, by rwa [show (fun i => s i * h i) = u from funext he]⟩
  have := rr.fin (G' - F')
  have hle : X ≤ (LSpace (G' - F')).map (LinearMap.mulLeft k s₀) := by
    intro x hx
    obtain ⟨h, hh, hc⟩ := apX' x hx
    refine ⟨s₀⁻¹ * x, ?_, by simp [h0]⟩
    rw [SetLike.mem_coe, mem_lSpace_iff_ord]
    by_cases hx0 : x = 0
    · left; simp [hx0]
    right
    intro v
    obtain ⟨w, hw, hw0, hwv⟩ := (riemannTheta₂ k L t ff).2.2 g c rr F' {v} hcF
    obtain ⟨w', hw', hcw⟩ := apF w hw
    have hz : ∀ i, w' i * h i ∈ LSpace (G i) := fun i => key i _ (hw' i) _ (hh i)
    have hp := ((cv k L I U).2.1 _ _ _ _ hc hcw).2.1
    obtain ⟨z, hz1, hz2⟩ := (cv k L I U).2.2.2.2.2.2.2 U s (fun i => w' i * h i) s₀ (x * w) (LSpace E) (rr.fin E)
      (fun i => lSpace_mono (hE i) (hz i)) h0 hcv (by convert hp using 2; ring)
    have hzG := lim_mem gr rr U hE hG hcG' apG hz hz1
    have hz0 : z ≠ 0 := by rintro rfl; simp [hx0, hw0] at hz2
    have a1 := ord_ge hzG hz0 v
    have a2 := congrArg v.ord hz2
    rw [v.ord_mul h0 hz0, v.ord_mul hx0 hw0, hwv v (by simp)] at a2
    rw [v.ord_mul (inv_ne_zero h0) hx0, v.ord_inv, Finsupp.sub_apply]
    linarith
  have heq := Submodule.eq_of_le_of_finrank_eq hle (hX.trans (finrank_mul h0 _).symm)
  apply apX'
  rw [heq]
  exact ⟨1, lSpace_mono (sub_nonneg.2 hFG) one_mem_lSpace_zero, by simp⟩
end MoretBaillyTheory.DivisorLimits
end
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.DivisorLimits

variable {k L I : Type} [NontriviallyNormedField k] [ProperSpace k] [Field L] [Algebra k L] {g : ℤ} {c : ℕ}
  [CharZero k] {t : L}

theorem near_nonneg (riemannTheta₂ : T.RiemannTheoremSections) (zer : T.ArcZerosUnderPerturbation) (ff : IsFunctionFieldOver k t) (rr : RR k L g c) (A : Arc k t) (U : Filter I)
    {D : I → Divisor k L} {D' E : Divisor k L} (hE : ∀ i, D i ≤ E) (hc : (c : ℤ) ≤ D'.degree)
    (ap : IsApproximatedBySubspaces k U (fun i => LSpace (D i)) (LSpace D')) {τ : k} (hτ : τ ∈ A.B) (hEτ : E (A.P τ) = 0)
    (hDτ : D' (A.P τ) = 0) : ∃ W ∈ 𝓝 τ, ∀ᶠ i in U, ∀ σ ∈ W, 0 ≤ D i (A.P σ) := by
  obtain ⟨w, hw, hw0, hwv⟩ := (riemannTheta₂ k L t ff).2.2 g c rr D' {A.P τ} hc
  obtain ⟨u, hu, hcv⟩ := ap w hw
  obtain ⟨W, hW, h⟩ := ((zer k L I t A).2 U u w τ 0 hτ hcv hw0 (fun i =>
    (mem_lSpace_iff_ord.1 (lSpace_mono (hE i) (hu i))).imp id fun h => by simpa [hEτ] using h (A.P τ))).1
    (by rw [hwv _ (by simp), hDτ, neg_zero])
  refine ⟨W, hW, h.mono fun i hi σ hσ => ?_⟩
  have a1 := ord_ge (hu i) hi.1 (A.P σ)
  have a2 : (A.P σ).ord (u i) = 0 := by
    by_cases h : σ = τ
    · rw [h]; exact hi.2.1
    · exact hi.2.2 σ hσ h
  linarith

theorem core (cv : T.LimitCalculus) (gr : T.GrassmannianCompactness) (riemannTheta₂ : T.RiemannTheoremSections) (zer : T.ArcZerosUnderPerturbation) (ff : IsFunctionFieldOver k t) (rr : RR k L g c) (A : Arc k t)
    (U : Ultrafilter I) {J : Type} (V : Ultrafilter J) {p q : J → I} (hp : Tendsto p (V : Filter J) U)
    (hq : Tendsto q (V : Filter J) U) {D : I → Divisor k L} {D' E : Divisor k L} (hE : ∀ i, D i ≤ E)
    (hd : ∀ i, (D i).degree = D'.degree) (hEB : ∀ τ ∈ A.B, E (A.P τ) = 0) {R : Finset k} (hRB : ↑R ⊆ A.B)
    (hR : ∀ τ ∈ R, D' (A.P τ) = 0) (hcR : c ≤ R.card) (hc : (c : ℤ) ≤ (D' - A.sm R).degree)
    (ap : IsApproximatedBySubspaces k (U : Filter I) (fun i => LSpace (D i)) (LSpace D')) :
    ∀ᶠ j in (V : Filter J), ∃ (h : L) (T : Finset k), ↑T ⊆ A.B ∧
      IsDiv h (A.sm T - A.sm R - (D (q j) - D (p j))) := by
  have := rr.cur
  obtain ⟨hi, -, -, hdeg, -⟩ := (zer k L I t A).1
  have hR0 := arcReducedDivisor_nonneg A R
  have hR1 : ∀ τ ∈ R, A.sm R (A.P τ) = 1 := fun τ hτ => arcReducedDivisor_apply_place A hi hRB hτ
  have hc' : (c : ℤ) ≤ D'.degree := hc.trans (deg_mono (sub_le_self _ hR0))
  have apF := ap_sub cv gr rr U hE hd hR0 hc (fun v hv => by
    obtain ⟨τ, hτ, rfl⟩ := exists_place_of_arcReducedDivisor_ne_zero A hv
    rw [hR τ hτ, hEB τ (hRB hτ)]) ap
  have hdF : ∀ i, (D i - A.sm R).degree = (D' - A.sm R).degree := fun i => by rw [map_sub, map_sub, hd]
  obtain ⟨s₀, hs₀, h0, hsv⟩ := (riemannTheta₂ k L t ff).2.2 g c rr (D' - A.sm R) (R.image A.P) hc
  have hs1 : ∀ τ ∈ R, (A.P τ).ord s₀ = 1 := fun τ hτ => by
    rw [hsv _ (Finset.mem_image_of_mem _ hτ), Finsupp.sub_apply, hR τ hτ, hR1 τ hτ]; simp
  obtain ⟨s, hs, hcv⟩ := ap_ne cv riemannTheta₂ ff rr (U : Filter I) (E := E)
    (fun i => (sub_le_self _ hR0).trans (hE i)) (fun i => hdF i ▸ hc) apF hs₀ h0
  obtain ⟨h, hh, hch⟩ := pair cv gr riemannTheta₂ ff rr V (F := fun j => D (p j) - A.sm R) (G := fun j => D (q j))
    (F' := D' - A.sm R) (G' := D') (E := E) (fun j => hE _) (fun j => hdF _) (fun j => hd _) hc
    (by rw [sub_sub_cancel, hdeg R hRB]; exact_mod_cast hcR) (sub_le_self _ hR0)
    (ap_comp cv hp apF) (ap_comp cv hq ap) (s := s ∘ p) (fun j => hs _) h0
    ((cv k L I U).2.2.2.2.2.2.1 J V p s s₀ hp hcv)
  obtain ⟨N, hN, hdis⟩ := R.finite_toSet.t2_separation
  have hmem : ∀ j, s (p j) * h j ∈ LSpace E := fun j =>
    lSpace_mono (hE (q j)) (by simpa using mul_mem (hs (p j)).1 (hh j))
  have ev : ∀ τ ∈ R, ∀ᶠ j in (V : Filter J), ∃ σ ∈ N τ, σ ∈ A.B ∧ h j ≠ 0 ∧
      1 ≤ (A.P σ).ord (h j) + (D (q j) - (D (p j) - A.sm R)) (A.P σ) := by
    intro τ hτ
    have hB := hRB hτ
    obtain ⟨W1, hW1, e1⟩ := near_nonneg riemannTheta₂ zer ff rr A (U : Filter I) hE hc' ap hB (hEB τ hB) (hR τ hτ)
    obtain ⟨W2, hW2, e2⟩ := ((zer k L I t A).2 U s s₀ τ 1 hB hcv h0 (fun i => Or.inr (by
      have a1 := ord_ge (hs i).1 (hs i).2 (A.P τ)
      have a2 : D i (A.P τ) ≤ E (A.P τ) := hE i _
      rw [Finsupp.sub_apply, hR1 τ hτ] at a1
      rw [hEB τ hB] at a2
      linarith))).1 (hs1 τ hτ)
    have e3 := ((zer k L J t A).2 V _ s₀ τ 0 hB hch h0 (fun j =>
      (mem_lSpace_iff_ord.1 (hmem j)).imp id fun h => by simpa [hEB τ hB] using h (A.P τ))).2
      (by rw [hs1 τ hτ]; simp) (W1 ∩ W2 ∩ N τ)
      (inter_mem (inter_mem hW1 hW2) ((hN τ).2.mem_nhds (hN τ).1))
    filter_upwards [hq.eventually e1, hp.eventually e2, e3] with j f1 f2 f3
    obtain ⟨g0, σ, ⟨⟨m1, m2⟩, m3⟩, hσ, g1⟩ := f3
    have hh0 : h j ≠ 0 := right_ne_zero_of_mul g0
    refine ⟨σ, m3, hσ, hh0, ?_⟩
    rw [zero_add, ite_self, (A.P σ).ord_mul (left_ne_zero_of_mul g0) hh0, Function.comp_apply] at g1
    have a1 := f1 σ m1
    have a2 : D (p j) (A.P σ) ≤ E (A.P σ) := hE _ _
    rw [hEB σ hσ] at a2
    have a3 : (A.P σ).ord (s (p j)) ≤ A.sm R (A.P σ) := by
      by_cases e : σ = τ
      · rw [e, f2.2.1, hR1 τ hτ]
      · rw [f2.2.2 σ m2 e]; exact hR0 _
    simp only [Finsupp.sub_apply]
    linarith
  filter_upwards [(eventually_all_finset R).2 ev, (cv k L J V).2.2.2.2.2.1 _ s₀ hch h0] with j hj g0
  have hh0 : h j ≠ 0 := right_ne_zero_of_mul g0
  choose! Q hQ1 hQ2 _ hQ3 using hj
  obtain ⟨Y, hY, hY0⟩ := HasPrincipalDivisors.exists_divisor (K := k) (h j) hh0
  have hinj : Set.InjOn Q R := by
    intro a ha b hb hab
    by_contra hne
    exact Set.disjoint_left.1 (hdis ha hb hne) (hQ1 a ha) (hab ▸ hQ1 b hb)
  have hT : ↑(R.image Q) ⊆ A.B := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
    exact hQ2 τ hτ
  have hZ : Y + (D (q j) - (D (p j) - A.sm R)) = A.sm (R.image Q) := by
    apply eq_of_le_deg
    · apply arcReducedDivisor_le A hi hT
      · intro v
        have := ord_ge (hh j) hh0 v
        rw [Finsupp.add_apply, hY v, Finsupp.coe_zero, Pi.zero_apply]
        linarith
      · intro σ hσ
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
        rw [Finsupp.add_apply, hY]
        exact hQ3 τ hτ
    · rw [map_add, map_sub, map_sub, hY0, hd, hd, hdeg _ hT, hdeg _ hRB, Finset.card_image_of_injOn hinj]
      ring
  refine ⟨h j, R.image Q, hT, hh0, fun v => ?_⟩
  rw [← hY, ← hZ]
  simp only [Finsupp.sub_apply, Finsupp.add_apply]
  ring
end MoretBaillyTheory.DivisorLimits
end
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
namespace MoretBaillyTheory
open DivisorLimits
theorem auxiliary_statement_holds₄ (cv : T.LimitCalculus) (gr : T.GrassmannianCompactness) (riemannTheta₂ : T.RiemannTheoremSections) (zer : T.ArcZerosUnderPerturbation) (clo : T.RiemannRochSpaceLimits) : T.ArcAuxiliaryStatement := by
  intro k L _ _ _ _ _ t A g c ff rr D₀ h0 hpos hB n
  have := rr.cur
  obtain ⟨hi, hinf, -, hdeg, -⟩ := (zer k L ℕ t A).1
  obtain ⟨n₀, hn₀⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hn1 : 1 ≤ n₀ := by omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = c * n₀ + c + n + 1 := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀, hcard⟩ := hinf.exists_subset_card_eq (a * n₀)
  have hcard' : a ≤ T₀.card := hcard ▸ Nat.le_mul_of_pos_right a hn1
  have hcn : (c : ℤ) ≤ c * n₀ := by exact_mod_cast Nat.le_mul_of_pos_right c hn1
  obtain ⟨x, hx⟩ : ∃ x : Divisor k L, x = (a : ℤ) • D₀ - A.sm T₀ := ⟨_, rfl⟩
  have hx0 : x.degree = 0 := by
    rw [hx, map_sub, map_zsmul, hn₀, hdeg T₀ hT₀, hcard]; simp
  choose f hf hf0 _ using fun j : ℕ => (riemannTheta₂ k L t ff).2.2 g c rr ((c : ℤ) • D₀ - (j : ℤ) • x) ∅
    (by rw [map_sub, map_zsmul, map_zsmul, hx0, hn₀]; simpa using hcn)
  choose Y hY hY0 using fun j => HasPrincipalDivisors.exists_divisor (K := k) (f j) (hf0 j)
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Divisor k L, ∀ j, D j = (2 * c : ℤ) • D₀ + (j : ℤ) • x - Y j := ⟨_, fun _ => rfl⟩
  have hE : ∀ j, D j ≤ (3 * c : ℤ) • D₀ := by
    intro j v
    have := ord_ge (hf j) (hf0 j) v
    rw [← hY j v] at this
    rw [hD]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have hdD : ∀ j, (D j).degree = 2 * c * n₀ := fun j => by
    rw [hD, map_sub, map_add, map_zsmul, map_zsmul, hx0, hn₀, hY0]; simp
  obtain ⟨D', hD'E, hD'd, ap⟩ := clo k L ℕ g c rr (hyperfilter ℕ) D _ (2 * c * n₀) (by nlinarith) hE hdD
  have hEB : ∀ τ ∈ A.B, ((3 * c : ℤ) • D₀) (A.P τ) = 0 := fun τ hτ => by simp [hB τ hτ]
  have hbad : ((T₀.filter fun τ => ¬ D' (A.P τ) = 0).card : ℤ) ≤ c * n₀ := by
    have hsub : ↑(T₀.filter fun τ => ¬ D' (A.P τ) = 0) ⊆ A.B :=
      (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans hT₀
    have := deg_mono (arcReducedDivisor_le A hi hsub (sub_nonneg.2 hD'E) fun τ hτ => by
      have a1 : D' (A.P τ) ≤ ((3 * c : ℤ) • D₀) (A.P τ) := hD'E _
      have a2 := (Finset.mem_filter.1 hτ).2
      rw [Finsupp.sub_apply]
      rw [hEB τ (hsub hτ)] at a1 ⊢
      omega)
    rw [hdeg _ hsub, map_sub, map_zsmul, hn₀, hD'd, smul_eq_mul] at this
    linarith
  have hgood : c ≤ (T₀.filter fun τ => D' (A.P τ) = 0).card := by
    have := Finset.card_filter_add_card_filter_not (s := T₀) (fun τ => D' (A.P τ) = 0)
    have h2 : (T₀.filter fun τ => ¬ D' (A.P τ) = 0).card ≤ c * n₀ := by exact_mod_cast hbad
    omega
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq hgood
  have hRT : R ⊆ T₀ := hR.trans (Finset.filter_subset _ _)
  have hRB : ↑R ⊆ A.B := (Finset.coe_subset.2 hRT).trans hT₀
  obtain ⟨V, hp, hq, hlt⟩ := exists_pairs
  obtain ⟨⟨j, j'⟩, ⟨h, T, hT, hh0, hh⟩, hjj⟩ := ((core cv gr riemannTheta₂ zer ff rr A (hyperfilter ℕ) V hp hq hE
    (fun j => (hdD j).trans hD'd.symm) hEB hRB (fun τ hτ => (Finset.mem_filter.1 (hR hτ)).2) hRc.ge
    (by rw [map_sub, hD'd, hdeg R hRB, hRc]; linarith) ap).and hlt).exists
  obtain ⟨m, rfl⟩ : ∃ m, j' = j + m := ⟨j' - j, by simp only at hjj; omega⟩
  have hm : 0 < m := by simp only at hjj; omega
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_G A hT₀ hRT hT hm
  refine ⟨m * a, h * f j * (f (j + m))⁻¹, G, Nat.mul_pos hm (by omega), hG1, by omega,
    mul_ne_zero (mul_ne_zero hh0 (hf0 _)) (inv_ne_zero (hf0 _)), fun v => ?_⟩
  rw [v.ord_mul (mul_ne_zero hh0 (hf0 _)) (inv_ne_zero (hf0 _)), v.ord_mul hh0 (hf0 _), v.ord_inv,
    ← hh, ← hY, ← hY, hG3, hD, hD, hx]
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring
end MoretBaillyTheory
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.MovingMultiplePoints
variable {k L : Type} [NontriviallyNormedField k] [Field L] [Algebra k L] {t : L}

def ind (S : Finset k) : k →₀ ℕ := ∑ ρ ∈ S, Finsupp.single ρ 1

theorem ind_apply (S : Finset k) (τ : k) : ind S τ = if τ ∈ S then 1 else 0 := by
  simp [ind, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem arcDivisor_add_eq (A : Arc k t) (G H : k →₀ ℕ) : A.dv (G + H) = A.dv G + A.dv H := by
  unfold Arc.dv
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [Finsupp.single_add])

theorem arcDivisor_single (A : Arc k t) (τ : k) (n : ℕ) :
    A.dv (Finsupp.single τ n) = Finsupp.single (A.P τ) (n : ℤ) := by
  unfold Arc.dv
  exact Finsupp.sum_single_index (by simp)

theorem arcDivisor_indicator_eq (A : Arc k t) (S : Finset k) : A.dv (ind S) = A.sm S := by
  induction S using Finset.induction_on with
  | empty => simp [ind, Arc.dv, Arc.sm]
  | insert a s ha ih =>
    have h1 : ind (insert a s) = Finsupp.single a 1 + ind s := by
      simp [ind, Finset.sum_insert ha]
    have h2 : A.sm (insert a s) = Finsupp.single (A.P a) (1 : ℤ) + A.sm s := by
      simp [Arc.sm, Finset.sum_insert ha]
    rw [h1, h2, arcDivisor_add_eq, arcDivisor_single, ih]
    simp

theorem arc_sm_apply_of_ne (A : Arc k t) (S : Finset k) (Q : Place k L) (h : ∀ τ ∈ S, A.P τ ≠ Q) :
    A.sm S Q = 0 := by
  unfold Arc.sm
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun τ hτ => Finsupp.single_eq_of_ne' (h τ hτ) 

theorem degree_arcDivisor (A : Arc k t) (G : k →₀ ℕ) (hB : ↑G.support ⊆ A.B) :
    Divisor.degree (A.dv G) = G.sum fun _ n => (n : ℤ) := by
  unfold Arc.dv
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [Divisor.degree_single, A.deg τ (hB hτ)]
  simp

theorem card_le_sum (G : k →₀ ℕ) : (G.support.card : ℤ) ≤ G.sum fun _ n => (n : ℤ) := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun τ hτ => ?_
  have := Finsupp.mem_support_iff.1 hτ
  simp only [Nat.cast_one]
  omega

theorem isDiv_of_le [IsCurveOver k L] (M : Divisor k L) (hM : Divisor.degree M = 0) (w : L)
    (hw : w ≠ 0) (h : ∀ Q : Place k L, M Q ≤ Q.ord w) : IsDiv w M := by
  obtain ⟨Dw, hDw, h0⟩ := HasPrincipalDivisors.exists_divisor (K := k) w hw
  have hF0 : Divisor.degree (Dw - M) = 0 := by rw [map_sub, h0, hM]; simp
  have hnn : ∀ Q : Place k L, 0 ≤ (Dw - M) Q := fun Q => by
    have := h Q
    have h2 := hDw Q
    simp only [Finsupp.sub_apply]
    omega
  rw [Divisor.degree_eq_sum_support] at hF0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun Q _ =>
    mul_nonneg (hnn Q) (Int.natCast_nonneg _))).1 hF0
  have hemp : (Dw - M).support = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun Q hQ => ?_
    have h1 := hz Q hQ
    have h2 : (1 : ℤ) ≤ Q.deg := by exact_mod_cast one_le_deg Q
    have h3 := Finsupp.mem_support_iff.1 hQ
    rcases mul_eq_zero.1 h1 with h4 | h4
    · exact h3 h4
    · omega
  have hF : Dw - M = 0 := Finsupp.support_eq_empty.1 hemp
  refine ⟨hw, fun Q => ?_⟩
  have h1 : (Dw - M) Q = 0 := by rw [hF]; rfl
  simp only [Finsupp.sub_apply] at h1
  have := hDw Q
  omega

theorem deg_of_isDiv [IsCurveOver k L] (M : Divisor k L) (f : L) (h : IsDiv f M) :
    Divisor.degree M = 0 := by
  obtain ⟨D, hD, h0⟩ := HasPrincipalDivisors.exists_divisor (K := k) f h.1
  have : M = D := Finsupp.ext fun Q => by rw [h.2 Q, hD Q]
  rw [this, h0]

theorem arcReducedDivisor_apply_nonneg (A : Arc k t) (S : Finset k) (Q : Place k L) : 0 ≤ A.sm S Q := by
  unfold Arc.sm
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun τ _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

theorem ind_le (G : k →₀ ℕ) (R : Finset k) (hR : R ⊆ G.support) : ind R ≤ G := fun τ => by
  rw [ind_apply]
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (hR h))
  · exact Nat.zero_le _

theorem core (A : Arc k t) [IsCurveOver k L] (D₁ : Divisor k L)
    (hsm : ∀ T : Finset k, ↑T ⊆ A.B → Divisor.degree (A.sm T) = T.card)
    (hval : ∀ G : k →₀ ℕ, ↑G.support ⊆ A.B → ∀ τ ∈ A.B, A.dv G (A.P τ) = G τ)
    (hD : ∀ τ ∈ A.B, D₁ (A.P τ) = 0) (G : k →₀ ℕ) (hGB : ↑G.support ⊆ A.B)
    (hdeg : Divisor.degree (A.dv G) = Divisor.degree D₁)
    (R : Finset k) (hR : R ⊆ G.support) (φ : k → k) (hinj : Set.InjOn φ R)
    (hφB : ∀ ρ ∈ R, φ ρ ∈ A.B) (hφ : ∀ ρ ∈ R, φ ρ = ρ ∨ φ ρ ∉ G.support) (w : L) (hw : w ≠ 0)
    (hL : w ∈ LSpace (D₁ - A.dv (G - ind R)))
    (hord : ∀ ρ ∈ R, (((G - ind R) (φ ρ) + 1 : ℕ) : ℤ) ≤ (A.P (φ ρ)).ord w)
    (τ₀ : k) (h₀ : τ₀ ∈ R) (h₂ : 2 ≤ G τ₀) (h₃ : φ τ₀ ≠ τ₀) :
    ∃ G' : k →₀ ℕ, ↑G'.support ⊆ A.B ∧ G.support.card < G'.support.card ∧
      IsDiv w (A.dv G' - D₁) := by
  have hle : ind R ≤ G := fun τ => by
    rw [ind_apply]
    split_ifs with h
    · exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (hR h))
    · exact Nat.zero_le _
  set G₂ := G - ind R with hG₂
  have hsplit : G = G₂ + ind R := (tsub_add_cancel_of_le hle).symm
  have hG₂a : ∀ τ, G₂ τ = G τ - (if τ ∈ R then 1 else 0) := fun τ => by
    rw [hG₂, Finsupp.tsub_apply, ind_apply]
  have hG₂B : ↑G₂.support ⊆ A.B := fun τ hτ => by
    refine hGB (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 fun h => ?_))
    have := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hτ)
    rw [hG₂a, h] at this
    simp at this
  have hRB : (↑R : Set k) ⊆ A.B := fun τ hτ => hGB (Finset.mem_coe.2 (hR hτ))
  set S := R.image φ with hS
  have hSB : (↑S : Set k) ⊆ A.B := fun τ hτ => by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hτ)
    exact hφB ρ hρ
  have hcard : S.card = R.card := Finset.card_image_of_injOn hinj
  set G' := G₂ + ind S with hG'
  have hG'a : ∀ τ, G' τ = G₂ τ + (if τ ∈ S then 1 else 0) := fun τ => by
    rw [hG', Finsupp.add_apply, ind_apply]
  have hG'B : ↑G'.support ⊆ A.B := fun τ hτ => by
    have h1 := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hτ)
    rw [hG'a] at h1
    by_cases h2 : τ ∈ S
    · exact hSB h2
    · refine hG₂B (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 fun h => ?_))
      simp [h, h2] at h1
  have hdvG : A.dv G = A.dv G₂ + A.sm R := by
    conv_lhs => rw [hsplit]
    rw [arcDivisor_add_eq, arcDivisor_indicator_eq]
  have hdvG' : A.dv G' = A.dv G₂ + A.sm S := by rw [hG', arcDivisor_add_eq, arcDivisor_indicator_eq]
  have hM : Divisor.degree (A.dv G' - D₁) = 0 := by
    rw [map_sub, ← hdeg, hdvG, hdvG', map_add, map_add, hsm S hSB, hsm R hRB, hcard]
    simp
  refine ⟨G', hG'B, ?_, isDiv_of_le _ hM w hw fun Q => ?_⟩
  · set ψ : k → k := fun τ => if τ ∈ R then φ τ else τ with hψ
    have hψinj : Set.InjOn ψ G.support := by
      intro a ha b hb hab
      simp only [hψ] at hab
      by_cases h1 : a ∈ R <;> by_cases h2 : b ∈ R
      · simp only [h1, h2, if_true] at hab
        exact hinj h1 h2 hab
      · simp only [h1, h2, if_true, if_false] at hab
        rcases hφ a h1 with h | h
        · rw [← hab, h]
        · exact absurd (hab ▸ hb) h
      · simp only [h1, h2, if_true, if_false] at hab
        rcases hφ b h2 with h | h
        · rw [hab, h]
        · exact absurd (hab ▸ ha) h
      · simpa [h1, h2] using hab
    have hsub : insert τ₀ (G.support.image ψ) ⊆ G'.support := by
      intro τ hτ
      refine Finsupp.mem_support_iff.2 ?_
      rw [hG'a, hG₂a]
      rcases Finset.mem_insert.1 hτ with rfl | hτ
      · have : τ ∈ R := h₀
        simp only [this, if_true]
        omega
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hτ
        have ha' := Finsupp.mem_support_iff.1 ha
        by_cases h1 : a ∈ R
        · have h2 : ψ a ∈ S := by
            simp only [hψ, h1, if_true]
            exact Finset.mem_image_of_mem _ h1
          simp [h2]
        · have h2 : ψ a = a := by simp [hψ, h1]
          rw [h2]
          simp only [h1, if_false]
          omega
    have hnot : τ₀ ∉ G.support.image ψ := by
      intro h
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 h
      by_cases h1 : a ∈ R
      · simp only [hψ, h1, if_true] at hab
        rcases hφ a h1 with h | h
        · have : a = τ₀ := by rw [← h, hab]
          exact h₃ (this ▸ h)
        · exact h (hab ▸ hR h₀)
      · simp only [hψ, h1, if_false] at hab
        exact h1 (hab ▸ h₀)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hψinj] at this
    omega
  · have hLQ := (mem_riemannRochSpace_iff.1 hL Q).resolve_left hw
    simp only [Finsupp.sub_apply] at hLQ ⊢
    by_cases hQ : ∃ ρ ∈ R, A.P (φ ρ) = Q
    · obtain ⟨ρ, hρ, rfl⟩ := hQ
      have hB := hφB ρ hρ
      rw [hval G' hG'B _ hB, hD _ hB, hG'a]
      have h1 := hord ρ hρ
      have h2 : φ ρ ∈ S := Finset.mem_image_of_mem _ hρ
      simp only [h2, if_true]
      omega
    · have h0 : A.sm S Q = 0 := arc_sm_apply_of_ne A S Q fun τ hτ h => by
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hτ
        exact hQ ⟨ρ, hρ, h⟩
      rw [hdvG', Finsupp.add_apply, h0]
      omega
end MoretBaillyTheory.MovingMultiplePoints
end
end
