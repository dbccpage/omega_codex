import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.CyclotomicCharacter

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
section
variable {G E : Type} [Group G] [Ring E] [MulSemiringAction G E]
def T1 (H N : Subgroup G) (x : E) : Prop := (∀ s ∈ H ⊓ N, s • x = x) ∧ ∑ᶠ q : H ⧸ N.subgroupOf H, (q.out : G) • x = 1
def FixedElements₂ (H : Subgroup G) (X : Set E) : Set E := {x ∈ X | ∀ s ∈ H, s • x = x}
def KernelImageSplittingBound (B : E → ℝ → Prop) (s : G) (X : Set E) (c : ℝ) : Prop :=
  (∀ f ∈ X, ∀ M, B f M → ∃ a ∈ X, ∃ y ∈ X, s • a = a ∧ f = a + (s • y - y) ∧ B a (c * M) ∧ B y (c * M)) ∧ ∀ y ∈ X, s • (s • y - y) = s • y - y → s • y = y
end
section
variable (p : ℕ) [Fact p.Prime] {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E]
def nb (x : E) (M : ℝ) : Prop := ‖x‖ ≤ M
def Ba (𝒩 : Set (Subgroup G)) : Prop := 𝒩.Nonempty ∧ (∀ N ∈ 𝒩, N.Normal ∧ N.FiniteIndex) ∧ ∀ N ∈ 𝒩, ∀ N' ∈ 𝒩, ∃ M ∈ 𝒩, M ≤ N ⊓ N'
def IsContinuousAtOne (𝒩 : Set (Subgroup G)) (f : G → E) : Prop := ∀ ε > 0, ∃ N ∈ 𝒩, ∀ s ∈ N, ‖f s - f 1‖ ≤ ε
structure TateSenConditions (X : Subring E) (κ : G → ℤ_[p]) (χ : G →* ℤ_[p]ˣ) (k : ℕ) (e : ℤ_[p]) (H : Subgroup G) (𝒩 : Set (Subgroup G)) : Prop where
  one : ‖(1 : E)‖ ≤ 1
  iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖
  stb : ∀ s : G, ∀ x ∈ X, s • x ∈ X
  big : e = 0 ∨ 6 ≤ k ∧ e = p ^ k
  cocycleCondition₅ : ∀ s t, κ (s * t) = κ s + χ s * κ t
  rng : ∀ a b : ℤ_[p], (∃ s, κ s = a ∧ χ s = b) ↔ (p : ℤ_[p]) ^ k ∣ a ∧ e ∣ b - 1
  ker : ∀ s, s ∈ H ↔ κ s = 0 ∧ χ s = 1
  bas : Ba 𝒩
  con : ∀ x : E, IsContinuousAtOne 𝒩 fun s => s • x
  opn : ∀ N ∈ 𝒩, ∃ ε > 0, ∀ s, ‖κ s‖ ≤ ε → ‖(χ s : ℤ_[p]) - 1‖ ≤ ε → s ∈ N ⊔ H
  tr : ∀ N ∈ 𝒩, ∃ x ∈ X, T1 H N x ∧ ‖x‖ ≤ p ^ 2
  s1 : ∀ t, κ t = p ^ k → χ t = 1 → KernelImageSplittingBound nb t (FixedElements₂ H (X : Set E)) (p ^ 2)
  s2 : ∀ g, κ g = 0 → (χ g : ℤ_[p]) = 1 + e → KernelImageSplittingBound nb g (FixedElements₂ χ.ker (X : Set E)) (p ^ 2)
end
def IsDecompletedCocycle (p : ℕ) [Fact p.Prime] {G E : Type} [Group G] [Ring E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E] (a : G → E → E) (κ : G → ℤ_[p]) (χ : G →* ℤ_[p]ˣ) (e : ℤ_[p])
    (u : G → E) (d : Eˣ) (θ Θ : E) : Prop := (∀ s, a s θ = θ ∧ a s Θ = Θ) ∧ (e ≠ 0 → Θ * θ = θ * Θ + θ) ∧
  (∀ b, (∀ s, u s * a s (d.1 * b * d⁻¹.1) = d.1 * b * d⁻¹.1 * u s) → (∀ s, a s b = b) ∧ Commute b θ ∧ Commute b Θ) ∧
  ∀ s (l : ℤ_[p]), ‖l‖ < 1 → exp (l : ℚ_[p]) = (χ s : ℤ_[p]) → u s * a s d = d * exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ)
def ForAllCompleteActionRings (T : ∀ (G E : Type) [Group G] [NormedRing E] [MulSemiringAction G E], Prop) : Prop :=
  ∀ (G E : Type) [Group G] [NormedRing E] [MulSemiringAction G E] [IsUltrametricDist E] [CompleteSpace E], ‖(1 : E)‖ ≤ 1 → (∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) → T G E
def PadicExponential : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E], p ≠ 2 → ‖(1 : E)‖ ≤ 1 →
  (∀ x y : E, ‖x‖ ≤ (p : ℝ)⁻¹ → ‖y‖ ≤ (p : ℝ)⁻¹ → HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • x ^ n) (exp x) ∧ ‖exp x - exp y‖ = ‖x - y‖ ∧ (Commute x y → exp (x + y) = exp x * exp y)) ∧
  ∀ u : E, ‖u - 1‖ ≤ (p : ℝ)⁻¹ → ∃ x, ‖x‖ ≤ (p : ℝ)⁻¹ ∧ exp x = u
def CocycleDescent₂ : Prop := ForAllCompleteActionRings fun G E _ _ _ => ∀ (H : Subgroup G) 𝒩 (c δ : ℝ) (u : G → E), Ba 𝒩 → (∀ x : E, IsContinuousAtOne 𝒩 fun s => s • x) → (∀ N ∈ 𝒩, ∃ x : E, T1 H N x ∧ ‖x‖ ≤ c) → 1 ≤ c → c * δ < 1 →
  (∀ s t, u (s * t) = u s * s • u t) → IsContinuousAtOne 𝒩 u → (∀ s, ‖u s - 1‖ ≤ δ) → ∃ d : E, ‖d - 1‖ ≤ c * δ ∧ ∀ s ∈ H, u s * s • d = d
def Decompletion₂ : Prop := ForAllCompleteActionRings fun G E _ _ _ => ∀ (X : Subring E) (s : G) (c δ : ℝ), IsClosed (X : Set E) → (∀ x ∈ X, s • x ∈ X) → KernelImageSplittingBound nb s (X : Set E) c → 1 ≤ c → c ^ 2 * δ < 1 →
  (∀ u ∈ X, ‖u - 1‖ ≤ δ → ∃ d ∈ X, ∃ v ∈ X, ‖d - 1‖ ≤ c * δ ∧ s • v = v ∧ u * s • d = d * v) ∧
  ∀ u ∈ X, ∀ v ∈ X, ∀ b ∈ X, ‖u - 1‖ ≤ δ → ‖v - 1‖ ≤ δ → s • u = u → s • v = v → u * s • b = b * v → s • b = b
def TateSenCompletion : Prop := ∀ (p : ℕ) [Fact p.Prime], ForAllCompleteActionRings fun G E _ _ _ => ∀ (X : Subring E) (κ : G → ℤ_[p]) χ k e H 𝒩, TateSenConditions p X κ χ k e H 𝒩 → Dense (X : Set E) → (∀ x ∈ X, ∃ N ∈ 𝒩, ∀ s ∈ N, s • x = x) →
  TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩 ∧ ∀ J, J = H ∨ J = χ.ker ∨ J = ⊤ → FixedElements₂ J (Set.univ : Set E) ⊆ closure (FixedElements₂ J (X : Set E))
def TM : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ForAllCompleteActionRings fun G E _ _ _ => ∀ [NormedAlgebra ℚ_[p] E] κ χ k e H 𝒩 (δ : ℝ) (u : G → E), TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩 → δ * p ^ 12 ≤ 1 →
  (∀ s t, u (s * t) = u s * s • u t) → IsContinuousAtOne 𝒩 u → (∀ s, ‖u s - 1‖ ≤ δ) → ∃ d θ Θ, IsDecompletedCocycle p (fun s x => s • x) κ χ e u d θ Θ ∧
    ‖d.1 - 1‖ ≤ p ^ 6 * δ ∧ ‖θ‖ ≤ p ^ (k + 6) * δ ∧ ‖Θ‖ ≤ p ^ (k + 6) * δ
def TateSenMatrices : Prop := ∀ (p : ℕ) [Fact p.Prime] (G A : Type) [Group G] [NormedCommRing A] [MulSemiringAction G A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra ℚ_[p] A]
  κ χ k e H 𝒩 (δ : ℝ) (n : ℕ) (u : G → Matrix (Fin n) (Fin n) A), p ≠ 2 → TateSenConditions p (⊤ : Subring A) κ χ k e H 𝒩 → 0 ≤ δ → δ * p ^ 12 ≤ 1 →
  (∀ s t, u (s * t) = u s * (u t).map (s • ·)) → (∀ i j, IsContinuousAtOne 𝒩 fun s => u s i j) → (∀ s i j, ‖(u s - 1) i j‖ ≤ δ) → ∃ d θ Θ, IsDecompletedCocycle p (fun s x => x.map (s • ·)) κ χ e u d θ Θ ∧
    ∀ i j, ‖(d.1 - 1) i j‖ ≤ p ^ 6 * δ ∧ ‖θ i j‖ ≤ p ^ (k + 6) * δ ∧ ‖Θ i j‖ ≤ p ^ (k + 6) * δ
def LA : Prop := ∀ (C : Type) [Field C] [CharZero C] (n : ℕ), (∀ (Θ θ : Matrix (Fin n) (Fin n) C) (β : C), Θ * θ = θ * Θ + θ → θ ^ n = 0 ∧ (Θ + β • θ).charpoly = Θ.charpoly) ∧
  ∀ w : Fin n → ℤ, ∃ f : ℚ[X], ∀ Θ : Matrix (Fin n) (Fin n) C, Θ.charpoly = ∏ i, (X - (w i : C[X])) →
    (aeval Θ f = 0 ↔ ∃ P : GL (Fin n) C, Θ * P = P * Matrix.diagonal fun i => (w i : C)) ∧ ∀ θ (β : C), Θ * θ = θ * Θ + θ → aeval (Θ + β • θ) f = aeval Θ f
def IsShiftInvariant {p : ℕ} [Fact p.Prime] {n : ℕ} (𝒞 : Set (Matrix (Fin n) (Fin n) ℚ_[p])) (q : ℂ_[p][X]) (Φ : MvPolynomial (Fin n × Fin n) ℂ_[p]) : Prop := ∀ T θ : Matrix (Fin n) (Fin n) ℂ_[p],
  (∀ C ∈ 𝒞, Commute (C.map (algebraMap _ _)) T ∧ Commute (C.map (algebraMap _ _)) θ) → T.charpoly = q → T * θ = θ * T + θ → Φ.eval (fun i => (T + θ) i.1 i.2) = Φ.eval fun i => T i.1 i.2
def IntegralClosureProjective : Prop := ∀ (R F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Field F] [Algebra R F] [IsFractionRing R F] [Field L] [Algebra F L] [Algebra R L]
  [IsScalarTower R F L] [FiniteDimensional F L] [Algebra.IsSeparable F L], (∀ m : Ideal R, m.IsMaximal → ∃ w ∈ m, Prime w ∧ IsPrincipalIdealRing (R ⧸ Ideal.span {w})) →
  ∃ (n : ℕ) (b a : Fin n → L) (x : L), (∀ i, IsIntegral R (b i)) ∧ (∀ y, IsIntegral R y → ∀ z, (z = x ∨ ∃ i, z = a i) → Algebra.trace F L (y * z) ∈ (algebraMap R F).range) ∧
    Algebra.trace F L x = 1 ∧ ∀ y, y = ∑ i, Algebra.trace F L (y * a i) • b i
def TraceDualSize : Prop := ∀ (F L Γ : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (I : Subgroup (L ≃ₐ[F] L))
  (M : IntermediateField F L) (y : M), (∀ s, s ∈ I ↔ ∀ x, v x ≤ 1 → v (s x - x) < 1) → (∀ b : M, (∀ s : L ≃ₐ[F] L, v (s b) ≤ 1) → v (algebraMap F L (Algebra.trace F M (b * y))) ≤ 1) →
  (I ≤ M.fixingSubgroup → v y ≤ 1) ∧ ∀ (x : L) (ϖ : F), T1 I M.fixingSubgroup x → v (algebraMap F L ϖ) < 1 → v y * v (algebraMap F L ϖ) < v x
def InertiaLifting : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [IsGalois F L] (V : ValuationSubring L) (M : IntermediateField F L) [Normal F M] (s : L ≃ₐ[F] L),
  (∀ x ∈ M, x ∈ V → V.valuation (s x - x) < 1) → ∃ t : L ≃ₐ[F] L, (∀ x ∈ V, V.valuation (t x - x) < 1) ∧ ∀ x ∈ M, t x = s x
section
variable (p : ℕ) [Fact p.Prime]
abbrev Qb : Type := PadicAlgCl p
def IsAffinoidOrLineDomain (Y : Set (Qb p)) : Prop := ∃ S T : Finset (Qb p × Qb p), (∀ q, q ∈ S ∨ q ∈ T → q.2 ≠ 0) ∧ Y = {z | (∀ q ∈ S, ‖q.2‖ ≤ ‖z - q.1‖) ∧ ∀ q ∈ T, ‖z - q.1‖ ≤ ‖q.2‖}
def IsSmallOffFiniteSet (Y : Set (Qb p)) (r : RatFunc (Qb p)) (δ : ℝ) : Prop := ∀ᶠ z in cofinite, z ∈ Y → ‖r.eval (RingHom.id _) z‖ ≤ δ
end
def M1 : Prop := ∀ (p : ℕ) [Fact p.Prime] Y Z, IsAffinoidOrLineDomain p Y → IsAffinoidOrLineDomain p Z → (Y ∩ Z).Nonempty → IsAffinoidOrLineDomain p (Y ∪ Z) ∧ ∀ r δ, IsSmallOffFiniteSet p (Y ∩ Z) r δ → ∃ u, IsSmallOffFiniteSet p Y u δ ∧ IsSmallOffFiniteSet p Z (r - u) δ
def RationalFunctionGluing : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Y : Fin n → _) (r : Fin n → _) (δ : ℝ), 0 ≤ δ → (∀ i, IsAffinoidOrLineDomain p (Y i)) → (∀ᶠ z in cofinite, ∃ i, z ∈ Y i) →
  (∀ i j, IsSmallOffFiniteSet p (Y i ∩ Y j) (r i - r j) δ) → ∃ u, ∀ i, IsSmallOffFiniteSet p (Y i) (u - r i) δ
structure ClosedCurveField (p : ℕ) [Fact p.Prime] where
  Ω : Type
  [f : Field Ω]
  [a0 : Algebra ℚ_[p] Ω]
  [a1 : Algebra (Qb p) Ω]
  [tw : IsScalarTower ℚ_[p] (Qb p) Ω]
  [cl : IsAlgClosed Ω]
  dim : Algebra.trdeg (Qb p) Ω = 1
  ζ : ℕ → Qb p
  ep : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
attribute [instance] ClosedCurveField.f ClosedCurveField.a0 ClosedCurveField.a1 ClosedCurveField.tw ClosedCurveField.cl
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p)
abbrev ClosedCurveField.Au : Type := X.Ω ≃ₐ[ℚ_[p]] X.Ω
abbrev ClosedCurveField.ValuationRings : Type := ValuationSubring X.Ω
def ClosedCurveField.c : Qb p →+* X.Ω := algebraMap _ _
def ClosedCurveField.ConstantField₃ : Set X.Ω := Set.range X.c
def ClosedCurveField.PointwiseFixingSubgroup (S : Set X.Ω) : Subgroup X.Au := fixingSubgroup _ S
def ClosedCurveField.res : X.Au →* padicAbsGaloisGroup p := AlgEquiv.restrictNormalHom (Qb p)
def ClosedCurveField.χ : X.Au →* ℤ_[p]ˣ := padicCyclotomicChar.comp X.res
def ClosedCurveField.ev (V : X.ValuationRings) (f : X.Ω) : Qb p := Classical.epsilon fun a => V.valuation (f - X.c a) < 1
def ClosedCurveField.PP (t : X.Ω) (Z : Set (Qb p)) : Set X.ValuationRings := {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ t ∈ V ∧ X.ev V t ∈ Z}
def ClosedCurveField.Km (τ : ℕ → X.Ω) (s : X.Au) (a : ℤ_[p]) : Prop := ∀ m, s (τ m) = X.c (X.ζ m) ^ (PadicInt.toZModPow m a).val * τ m
def ClosedCurveField.IsFixingGroupRep {d : ℕ} (S : Set X.Ω) (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) : Prop := S.Finite ∧ ρ 1 = 1 ∧ (∀ s ∈ X.PointwiseFixingSubgroup S, ∀ t ∈ X.PointwiseFixingSubgroup S, ρ (s * t) = ρ s * ρ t) ∧
  ∀ ε > 0, ∃ T : Set X.Ω, T.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup T, ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε
def ClosedCurveField.IsUnramifiedAtPlaces {d : ℕ} (S : Set X.Ω) (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) (t : X.Ω) (Y : Set X.ValuationRings) : Prop := ∀ V ∈ Y, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup S ∧ ρ s = 1
def ClosedCurveField.HasLocalBasisRelation {d : ℕ} (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) (V : X.ValuationRings) (T : ℂ_[p] → Matrix (Fin d) (Fin d) ℂ_[p] → Matrix (Fin d) (Fin d) ℂ_[p] → Prop) : Prop :=
  ∃ (P : GL (Fin d) ℂ_[p]) (S : Set X.Ω), S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup S, s • V = V → T (zC p (X.χ s)) P ((ρ s).map (zC p) * P.1.map (X.res s • ·))
def ClosedCurveField.IsSenOperatorAt {d : ℕ} (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) (V : X.ValuationRings) (Θ : Matrix (Fin d) (Fin d) ℂ_[p]) : Prop :=
  X.HasLocalBasisRelation ρ V fun c P P' => ∀ l : ℤ_[p], ‖l‖ < 1 → exp (zC p l) = c → P' = exp (zC p l • Θ) * P
def ClosedCurveField.IsHodgeTateAtValuation {d : ℕ} (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) (V : X.ValuationRings) (w : Fin d → ℤ) : Prop := X.HasLocalBasisRelation ρ V fun c P P' => P' = P * Matrix.diagonal fun i => c ^ w i
structure AnnulusChart where
  τ : ℕ → X.Ω
  tr : Transcendental (Qb p) (τ 0)
  rt : ∀ m, τ (m + 1) ^ p = τ m
  a : ℕ
  pos : 1 ≤ a
  ϖ : Qb p
  rad : ϖ = 0 ∨ ϖ = X.ζ a - 1
  g : ℤ[X]
  un : (∃ i, ¬ (p : ℤ) ∣ g.coeff i) ∧ (ϖ ≠ 0 → ¬ (p : ℤ) ∣ g.coeff 0)
variable {X} (c : AnnulusChart X)
def AnnulusChart.Z : Set (Qb p) := {z | ‖c.ϖ‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ ‖aeval z c.g‖ = 1}
def AnnulusChart.Y : Set X.ValuationRings := X.PP (c.τ 0) c.Z
def AnnulusChart.Y0 : Set X.ValuationRings := X.PP (c.τ 0) (c.Z \ {0})
def AnnulusChart.Bd (f : X.Ω) (M : ℝ) : Prop := ∀ V ∈ c.Y, f ∈ V ∧ ‖X.ev V f‖ ≤ M
def AnnulusChart.UnramifiedElements : Set X.Ω := {f | ∀ V ∈ c.Y0, ∀ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), s • V = V → s f = f}
def AnnulusChart.Rb : Set X.Ω := {f ∈ c.UnramifiedElements | ∃ M, c.Bd f M}
def AnnulusChart.κ (s : X.Au) : ℤ_[p] := Classical.epsilon (X.Km c.τ s)
abbrev AnnulusChart.G : Subgroup X.Au := X.PointwiseFixingSubgroup {c.τ 0}
def AnnulusChart.H : Subgroup X.Au := X.PointwiseFixingSubgroup (Set.range c.τ ∪ Set.range (X.c ∘ X.ζ))
def AnnulusChart.GeometricTowerGroup : Subgroup X.Au := X.PointwiseFixingSubgroup (Set.range c.τ ∪ X.ConstantField₃)
def AnnulusChart.IsFiniteStableSet (S : Set X.Ω) : Prop := S.Finite ∧ ∀ s ∈ c.G, ∀ x ∈ S, s x ∈ S
def AnnulusChart.IsUnramifiedOverTower (S : Set X.Ω) : Prop := ∀ V ∈ c.Y, ∀ s ∈ c.GeometricTowerGroup, s • V = V → s ∈ X.PointwiseFixingSubgroup S
def AnnulusChart.LiesOverEnd (w : Valuation X.Ω NNReal) : Prop := (∀ a, w (X.c a) = ‖a‖₊) ∧ ∃ b : Qb p, b ≠ 0 ∧ (b = 1 ∨ b = c.ϖ) ∧ ∀ a, w (c.τ 0 - X.c a) = max ‖b‖₊ ‖a‖₊
def AnnulusChart.IsApproximatedBy₂ (φ : X.ValuationRings → ℂ_[p]) (η : ℝ) (f : X.Ω) : Prop := (∃ M, c.Bd f M) ∧ ∀ V ∈ c.Y0, ‖φ V - X.ev V f‖ ≤ η
structure CompletedChartRing where
  A : Type
  [r : NormedCommRing A]
  [u : IsUltrametricDist A]
  [cp : CompleteSpace A]
  [al : NormedAlgebra ℚ_[p] A]
  [ac : MulSemiringAction c.G A]
  e : c.Y → A →+* ℂ_[p]
  k : ℂ_[p] →+* A
  j : X.Ω → A
  nm : ∀ a M, ‖a‖ ≤ M ↔ ∀ V, ‖e V a‖ ≤ M
  eq : ∀ (s : c.G) (V W : c.Y) a, W.1 = s.1 • V.1 → e W (s • a) = X.res s • e V a
  ek : ∀ V z, e V (k z) = z
  ej : ∀ f ∈ c.Rb, ∀ V, e V (j f) = X.ev V f
  de : Dense (j '' c.Rb)
attribute [instance] CompletedChartRing.r CompletedChartRing.u CompletedChartRing.cp CompletedChartRing.al CompletedChartRing.ac
def CompletedChartRing.IsAdmissibleChartRing {c : AnnulusChart X} (M : CompletedChartRing c) (T : Set X.Ω) (k : ℕ) (e : ℤ_[p]) : Prop := ∃ R : Subring M.A, R = M.j '' c.Rb ∧ ∀ (J : Subgroup c.G) (i : J →* X.Au) 𝒩, J = (X.PointwiseFixingSubgroup T).subgroupOf c.G → (∀ s, i s = s.1.1) →
  𝒩 = {N | ∃ U ⊆ c.UnramifiedElements, c.IsFiniteStableSet U ∧ N = (X.PointwiseFixingSubgroup U).comap i} → TateSenConditions p R (c.κ ∘ i) (X.χ.comp i) k e (c.H.comap i) 𝒩 ∧ ∀ x ∈ R, ∃ N ∈ 𝒩, ∀ s ∈ N, s • x = x
def ChartsCoverLine (t : X.Ω) (B : Set (Qb p)) {n : ℕ} (c : Fin n → AnnulusChart X) : Prop := B.Finite ∧ (∀ i, ∃ a b : Qb p, t = X.c a + X.c b * (c i).τ 0 ∨ t = X.c a + X.c b / (c i).τ 0) ∧
  Transcendental (Qb p) t ∧ ⋃ i, (c i).Y0 = X.PP t Bᶜ ∧ ∃ M : ℝ, ∀ i j, i ≠ j → ∀ V ∈ (c i).Y0 ∩ (c j).Y0, ‖X.ev V t‖ ≤ M
end
def ForAllClosedCurveFields (T : ∀ (p : ℕ) [Fact p.Prime], ClosedCurveField p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), p ≠ 2 → T p X
def ForAllCharts₂ (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), AnnulusChart X → Prop) : Prop := ForAllClosedCurveFields fun p _ X => ∀ c, T p X c
def PlaceValuesAndConjugacy : Prop := ForAllClosedCurveFields fun p _ X => (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ e : V →+* Qb p, ∀ f : V, e f = X.ev V f ∧ V.valuation (f - X.c (e f)) < 1) ∧ (∀ a, X.ev V (X.c a) = a) ∧
    (∀ s : X.Au, IsPlaceTrivialOnConstants ℚ_[p] (s • V) ∧ ∀ f ∈ V, X.ev (s • V) (s f) = X.res s (X.ev V f)) ∧
    ∀ S : Set X.Ω, S.Finite → ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U, ∃ s ∈ X.PointwiseFixingSubgroup S, s • V = V ∧ X.res s = σ) ∧
  ∀ t, Transcendental (Qb p) t → Algebra.IsAlgebraic ℚ_[p]⟮t⟯ X.Ω ∧ (∀ z, (X.PP t {z}).Nonempty ∧ ∀ V ∈ X.PP t {z}, ∀ W ∈ X.PP t {z}, ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = W) ∧
    ∀ f, f ≠ 0 → ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, V.valuation f = 1
def KummerTowerGroup : Prop := ForAllCharts₂ fun p _ X c => (∀ s ∈ c.G, X.Km c.τ s (c.κ s) ∧ (s ∈ c.H ↔ c.κ s = 0 ∧ X.χ s = 1) ∧ (∀ V ∈ c.Y, s • V ∈ c.Y) ∧ ∀ t ∈ c.G, c.κ (s * t) = c.κ s + X.χ s * c.κ t) ∧
  (∀ S : Set X.Ω, S.Finite → (∃ T ⊇ S, c.IsFiniteStableSet T ∧ (S ⊆ c.UnramifiedElements → T ⊆ c.UnramifiedElements)) ∧ ∃ m : ℕ, ∀ a b : ℤ_[p], ∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup S, c.κ s = p ^ m * a ∧ (X.χ s : ℤ_[p]) = 1 + p ^ m * b ∧ (b = 0 → s ∈ X.PointwiseFixingSubgroup X.ConstantField₃)) ∧
  (∀ a, ∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup X.ConstantField₃, c.κ s = a) ∧ ∀ j, ∃ c' : AnnulusChart X, (∀ m, c'.τ m = c.τ (m + j)) ∧ c'.a = c.a + j ∧ c'.Y = c.Y ∧ c'.Y0 = c.Y0 ∧ c'.UnramifiedElements = c.UnramifiedElements ∧ c'.LiesOverEnd = c.LiesOverEnd
def MaximumPrinciple₂ : Prop := ForAllCharts₂ fun _ _ X c => (∀ f (M : NNReal), (c.Bd f M ↔ (∀ V ∈ c.Y, f ∈ V) ∧ ∀ w, c.LiesOverEnd w → w f ≤ M) ∧
    ((∀ᶠ z in cofinite, z ∈ c.Z → ∀ V ∈ X.PP (c.τ 0) {z}, ‖X.ev V f‖ ≤ M) → c.Bd f M) ∧ (c.Bd f M → ∃ V ∈ c.Y0, c.Bd f ‖X.ev V f‖)) ∧ (∀ f, c.Bd f 0 → f = 0) ∧
  ∀ w w', c.LiesOverEnd w → c.LiesOverEnd w' → w (c.τ 0) = w' (c.τ 0) → ∃ s ∈ c.GeometricTowerGroup, ∀ f, w' f = w (s f)
def LaurentPolynomialChartBound : Prop := ForAllCharts₂ fun p _ X c => (∀ (a : ℤ →₀ Qb p) M, 0 ≤ M → (c.Bd (a.sum fun i x => X.c x * c.τ 0 ^ i) M ↔ ∀ i, c.Bd (X.c (a i) * c.τ 0 ^ i) M)) ∧
  ∀ (k : IntermediateField ℚ_[p] (Qb p)) f M, f ∈ adjoin ℚ_[p] (insert (c.τ 0) (X.c '' k)) → c.Bd f M → ∃ a b : ℤ →₀ Qb p, (∀ i, a i ∈ k ∧ b i ∈ k) ∧
    ∀ q, q = (b.sum fun i x => X.c x * c.τ 0 ^ i) → f * q = (a.sum fun i x => X.c x * c.τ 0 ^ i) ∧ q ≠ 0 ∧ c.Bd q 1 ∧ c.Bd q⁻¹ 1
def CyclotomicTowerNorms : Prop := ForAllClosedCurveFields fun p _ X => ∀ k, 1 ≤ k → ‖X.ζ k - 1‖ ^ (p ^ (k - 1) * (p - 1)) = (p : ℝ)⁻¹ ∧ (∀ x ∈ ℚ_[p]⟮X.ζ k⟯, (x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖X.ζ k - 1‖ ^ n) ∧ (‖x‖ ≤ 1 → ∃ q : ℤ_[p][X], x = q.eval₂
    ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom) (X.ζ k))) ∧ ∀ g : padicAbsGaloisGroup p, (padicCyclotomicChar g : ℤ_[p]) = 1 + p ^ k → KernelImageSplittingBound nb g (FixedElements₂ (padicCyclotomicChar (p := p)).ker (Set.univ : Set (Qb p))) p
def ChartRingProperties : Prop := ForAllCharts₂ fun p _ X c => ∃ R : Subring X.Ω, (∀ f, f ∈ R ↔ f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ ∧ c.Bd f 1) ∧ IsNoetherianRing R ∧ (∀ y, IsIntegral R y ↔ c.Bd y 1) ∧
  (∀ m : Ideal R, m.IsMaximal → ∃ w ∈ m, Prime w ∧ IsPrincipalIdealRing (R ⧸ Ideal.span {w})) ∧
  ∀ W : X.ValuationRings, (W = ⊤ ∨ W ∈ c.Y ∨ ∃ w, c.LiesOverEnd w ∧ W = w.valuationSubring) → ∀ y, (∀ s ∈ X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0}, s y ∈ W) → ∃ r ∈ R, W.valuation r = 1 ∧ c.Bd (r * y) 1
def TracesAlmostSurjectiveAtEnd {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) (H : Subgroup X.Au) : Prop := ∀ w, c.LiesOverEnd w → ∀ (I : Subgroup X.Au) S (M : NNReal), (∀ s, s ∈ I ↔ s ∈ H ∧ ∀ x, w x ≤ 1 → w (s x - x) < 1) →
  c.IsFiniteStableSet S → 1 < M → ∃ x, T1 I (X.PointwiseFixingSubgroup S) x ∧ w x ≤ M
def GeometricTowerGroupStatement : Prop := ForAllCharts₂ fun _ _ _ c => TracesAlmostSurjectiveAtEnd c c.GeometricTowerGroup
def TowerGroupStatement : Prop := ForAllCharts₂ fun _ _ _ c => TracesAlmostSurjectiveAtEnd c c.H
def ChartAlmostPurity : Prop := ForAllCharts₂ fun _ _ X c => ∀ S M, c.IsFiniteStableSet S → c.IsUnramifiedOverTower S → 1 < M → ∃ (n : ℕ) (a b : Fin n → X.Ω) (x : X.Ω), T1 c.H (X.PointwiseFixingSubgroup S) x ∧ c.Bd x M ∧
  (∀ i, c.Bd (a i) M ∧ c.Bd (b i) 1 ∧ ∀ s ∈ c.H ⊓ X.PointwiseFixingSubgroup S, s (a i) = a i ∧ s (b i) = b i) ∧ ∀ s ∈ c.H, (s ∈ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 1) ∧ (s ∉ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 0)
def AbhyankarTameRoots : Prop := ForAllCharts₂ fun p _ X c => ∀ S ⊆ c.UnramifiedElements, c.IsFiniteStableSet S → ∃ (e : ℕ) (c' : AnnulusChart X), ¬ p ∣ e ∧ (∀ m, c'.τ m ^ e = c.τ m) ∧ c'.Y = c.Y ∧ c'.Y0 = c.Y0 ∧ c'.UnramifiedElements = c.UnramifiedElements ∧ c'.IsUnramifiedOverTower S ∧
  c'.H.relIndex c.H = e ∧ ∀ m, c'.τ m ∈ c.UnramifiedElements
def TraceOneElementsExist : Prop := ForAllCharts₂ fun _ _ X c => ∀ S ⊆ c.UnramifiedElements, c.IsFiniteStableSet S → ∀ J ≤ c.H, ∀ M, 1 < M → ∃ x ∈ c.UnramifiedElements, T1 J (X.PointwiseFixingSubgroup S) x ∧ c.Bd x M ∧ ∀ s ∈ c.H ⊓ X.PointwiseFixingSubgroup S, s x = x
def P0 : Prop := ForAllCharts₂ fun p _ X c => ∀ k : ℕ, (∀ t ∈ c.G, c.κ t = p ^ k → (X.χ t = 1 → KernelImageSplittingBound c.Bd t (FixedElements₂ c.H Set.univ) p) ∧ (t ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → KernelImageSplittingBound c.Bd t (FixedElements₂ c.GeometricTowerGroup Set.univ) p)) ∧
  ∀ g ∈ c.G, 1 ≤ k → c.κ g = 0 → (X.χ g : ℤ_[p]) = 1 + p ^ k → KernelImageSplittingBound c.Bd g (FixedElements₂ (X.PointwiseFixingSubgroup {c.τ k} ⊓ X.χ.ker) Set.univ) p
def CompletedChartRingExists : Prop := ForAllCharts₂ fun _ _ _ c => Nonempty (CompletedChartRing c)
def ChartRingLevels : Prop := ForAllCharts₂ fun p _ X c => ∀ M : CompletedChartRing c, M.IsAdmissibleChartRing X.ConstantField₃ 0 0 ∧ ∀ S ⊆ c.UnramifiedElements, c.IsFiniteStableSet S → c.IsUnramifiedOverTower S → ∀ᶠ k in atTop, ∃ T ⊇ S, T.Finite ∧ T ⊆ c.UnramifiedElements ∧ c.H ⊓ X.PointwiseFixingSubgroup T = c.H ⊓ X.PointwiseFixingSubgroup S ∧
  M.IsAdmissibleChartRing T k (p ^ k) ∧ M.IsAdmissibleChartRing (T ∪ X.ConstantField₃) k 0
def UnramifiedContinuity : Prop := ForAllCharts₂ fun p _ X c => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]), X.IsFixingGroupRep S ρ → X.IsUnramifiedAtPlaces S ρ (c.τ 0) c.Y0 → ∀ ε > 0, ∃ T ⊇ S, T ⊆ c.UnramifiedElements ∧ c.IsFiniteStableSet T ∧ ∀ s ∈ c.G ⊓ X.PointwiseFixingSubgroup T, ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε
def KummerCocyclesCoboundary : Prop := ForAllCharts₂ fun p _ X c => ∀ V ∈ c.Y0, ∃ β : ℂ_[p], ∀ s ∈ c.G, s • V = V → zC p (c.κ s) + zC p (X.χ s) * X.res s • β = β
def TateBound₃ : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ U : OpenSubgroup (padicAbsGaloisGroup p), ∃ M : ℝ, ∀ ε > 0, ∃ g ∈ U.1 ⊓ padicInertiaSubgroup p, padicCyclotomicChar g ≠ 1 ∧ ‖(padicCyclotomicChar g : ℤ_[p]) - 1‖ < ε ∧
  KernelImageSplittingBound nb g (FixedElements₂ (U.1 ⊓ padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker) (Set.univ : Set ℂ_[p])) M
def SenOperatorUnique : Prop := ForAllClosedCurveFields fun p _ X => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]) V, X.IsFixingGroupRep S ρ → IsPlaceTrivialOnConstants ℚ_[p] V → (∀ Θ Ξ, X.IsSenOperatorAt ρ V Θ → X.IsSenOperatorAt ρ V Ξ → Θ = Ξ) ∧
  ∀ w, X.IsHodgeTateAtValuation ρ V w ↔ ∃ Θ, X.IsSenOperatorAt ρ V Θ ∧ ∃ P : GL (Fin d) ℂ_[p], Θ * P = P * Matrix.diagonal fun i => (w i : ℂ_[p])
def SenOperatorsOnChart : Prop := ForAllCharts₂ fun p _ X c => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]), X.IsFixingGroupRep S ρ → X.IsUnramifiedAtPlaces S ρ (c.τ 0) c.Y0 → ∃ Θ θ : X.ValuationRings → Matrix (Fin d) (Fin d) ℂ_[p],
  (∀ i j, ∀ η > 0, ∃ f, c.IsApproximatedBy₂ (Θ · i j) η f) ∧ ∀ V ∈ c.Y0, Θ V * θ V = θ V * Θ V + θ V ∧ (∃ β : ℂ_[p], X.IsSenOperatorAt ρ V (Θ V + β • θ V)) ∧
    ∀ C : Matrix (Fin d) (Fin d) ℚ_[p], (∀ s ∈ X.PointwiseFixingSubgroup S, Commute C ((ρ s).map (↑))) → Commute (C.map (algebraMap _ _)) (Θ V) ∧ Commute (C.map (algebraMap _ _)) (θ V)
def ChartCoverExists : Prop := ForAllClosedCurveFields fun p _ X => ∀ t (B : Set (Qb p)), Transcendental (Qb p) t → B.Finite → ∃ (n : ℕ) (c : Fin n → AnnulusChart X), ChartsCoverLine t B c
def ChartCoverGluing : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B n (c : Fin n → AnnulusChart X) (f : Fin n → X.Ω) (m : ℕ) (δ M : ℝ), ChartsCoverLine t B c → (∀ i, f i ∈ (Qb p)⟮t⟯ ∧ ∀ V ∈ (c i).Y0, f i ∈ V ∧ ‖X.ev V (f i)‖ ≤ M * max 1 ‖X.ev V t‖ ^ m) →
  0 ≤ δ → (∀ i j, ∀ V ∈ (c i).Y0 ∩ (c j).Y0, ‖X.ev V (f i) - X.ev V (f j)‖ ≤ δ) → ∃ q : (Qb p)[X], q.natDegree ≤ m ∧ ∀ i, ∀ V ∈ (c i).Y0, ‖q.eval (X.ev V t) - X.ev V (f i)‖ ≤ δ
def S2 : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B n (c : Fin n → AnnulusChart X) (φ : X.ValuationRings → ℂ_[p]) (S : Set X.Ω), ChartsCoverLine t B c → S.Finite → (∀ V, φ V = 0 ∨ φ V = 1) →
  (∀ i, ∀ η > 0, ∃ f ∈ adjoin (Qb p) S, (c i).IsApproximatedBy₂ φ η f) → ∀ V ∈ X.PP t Bᶜ, ∀ W ∈ X.PP t Bᶜ, φ V = φ W
def S1 : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B n (c : Fin n → AnnulusChart X) (φ : X.ValuationRings → ℂ_[p]) (η : ℝ), ChartsCoverLine t B c → (∀ i, ∃ f, (c i).IsApproximatedBy₂ φ η f) → ∀ V ∈ X.PP t Bᶜ, ∀ W ∈ X.PP t Bᶜ, ‖φ V - φ W‖ ≤ η
def ShiftInvarianceOverLine : Prop := ForAllClosedCurveFields fun p _ X => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]) t (B : Set (Qb p)), X.IsFixingGroupRep S ρ → Transcendental (Qb p) t → B.Finite → X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ) → ∀ V ∈ X.PP t Bᶜ,
  (∃! Θ, X.IsSenOperatorAt ρ V Θ) ∧ ∀ W ∈ X.PP t Bᶜ, (∀ Θ Ξ, X.IsSenOperatorAt ρ V Θ → X.IsSenOperatorAt ρ W Ξ → Θ.charpoly = Ξ.charpoly ∧ ∀ 𝒞 Φ, (∀ C ∈ 𝒞, ∀ s ∈ X.PointwiseFixingSubgroup S, Commute C ((ρ s).map (↑))) →
    IsShiftInvariant 𝒞 Θ.charpoly Φ → Φ.eval (fun i => Θ i.1 i.2) = Φ.eval fun i => Ξ i.1 i.2) ∧ ∀ w, X.IsHodgeTateAtValuation ρ V w → X.IsHodgeTateAtValuation ρ W w
def UnramifiedCoordinateExists : Prop := ForAllClosedCurveFields fun p _ X => ∀ (L : IntermediateField (Qb p) X.Ω) (D : Set (ValuationSubring L)) V, L.FG → L ≠ ⊥ → D.Finite → IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap L _) ∉ D →
  ∃ t ∈ L, ∃ B : Set (Qb p), Transcendental (Qb p) t ∧ B.Finite ∧ V ∈ X.PP t Bᶜ ∧ ∀ W ∈ X.PP t Bᶜ, W.comap (algebraMap L _) ∉ D ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W = W → s ∈ X.PointwiseFixingSubgroup L
def ShiftInvariantConstant : Prop := AWs fun p _ _ _ _ _ _ _ _ ρ O => ∀ V ∈ O, ∀ W ∈ O, ∀ Θ Ξ 𝒞 Φ, Sen p ρ V Θ → Sen p ρ W Ξ → (∀ C ∈ 𝒞, ∀ s, Commute C ((ρ s).1.map (↑))) → IsShiftInvariant 𝒞 Θ.charpoly Φ →
  Φ.eval (fun i => Θ i.1 i.2) = Φ.eval fun i => Ξ i.1 i.2
def ChartExamples : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ (X : ClosedCurveField p) (c c' : AnnulusChart X), c.ϖ = 0 ∧ c'.ϖ ≠ 0 ∧ 0 < c.g.natDegree
def SenChartImplications : Prop := (PadicExponential → CocycleDescent₂ → Decompletion₂ → TM) ∧ (TM → TateSenMatrices) ∧ (M1 → RationalFunctionGluing) ∧ (PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup ∧ ChartCoverExists) ∧ (PlaceValuesAndConjugacy → LaurentPolynomialChartBound ∧ UnramifiedCoordinateExists) ∧ (PlaceValuesAndConjugacy → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ ∧ AbhyankarTameRoots ∧ UnramifiedContinuity ∧ KummerCocyclesCoboundary ∧ CompletedChartRingExists ∧ GeometricTowerGroupStatement) ∧ (PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → ChartRingProperties ∧ P0) ∧
  (PlaceValuesAndConjugacy → KummerTowerGroup → GeometricTowerGroupStatement → TowerGroupStatement) ∧ (PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → MaximumPrinciple₂ → ChartRingProperties → IntegralClosureProjective → TraceDualSize → InertiaLifting → TowerGroupStatement → ChartAlmostPurity) ∧ (PlaceValuesAndConjugacy → KummerTowerGroup → ChartAlmostPurity → AbhyankarTameRoots → TraceOneElementsExist) ∧ (PlaceValuesAndConjugacy → KummerTowerGroup → MaximumPrinciple₂ → ChartAlmostPurity → TraceOneElementsExist → P0 → ChartRingLevels) ∧ (PadicExponential → Decompletion₂ → PlaceValuesAndConjugacy → TateBound₃ → SenOperatorUnique) ∧
  (PadicExponential → LA → PlaceValuesAndConjugacy → KummerTowerGroup → TateSenCompletion → TateSenMatrices → CompletedChartRingExists → AbhyankarTameRoots → ChartRingLevels → UnramifiedContinuity → KummerCocyclesCoboundary → SenOperatorsOnChart) ∧ (PlaceValuesAndConjugacy → MaximumPrinciple₂ → RationalFunctionGluing → ChartCoverGluing) ∧ (PlaceValuesAndConjugacy → ChartCoverGluing → S2) ∧ (PlaceValuesAndConjugacy → MaximumPrinciple₂ → ChartCoverGluing → S2 → S1) ∧ (PlaceValuesAndConjugacy → LA → SenOperatorUnique → SenOperatorsOnChart → ChartCoverExists → S1 → ShiftInvarianceOverLine) ∧ (PlaceValuesAndConjugacy → UnramifiedCoordinateExists → ShiftInvarianceOverLine → SenPolynomialConstant ∧ ShiftInvariantConstant)
end ProPGrothendieck.SenTheoryCharts
