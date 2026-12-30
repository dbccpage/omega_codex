import Gln.AutomorphicForms.GeneralLinear.Background.TemperedEveryPlace
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors
import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion
import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {R : Type} [CommRing R] {n : ℕ}
def IsLeftUnipotentInvariant {α : Type} (F : GL (Fin n) R → α) : Prop := ∀ y g, Uni y → F (y * g) = F g
def TyN (χ : R → ℂ) (f : GL (Fin n) R → ℂ) : Prop := ∀ y g, Uni y → f (y * g) = χ (sup 0 y) * f g
def UnipotentSaturation₂ (Ω : Set (GL (Fin n) R)) : Set (GL (Fin n) R) := {g | ∃ y, Uni y ∧ y * g ∈ Ω}
def HasCompactSupportModUnipotent [TopologicalSpace R] (f : GL (Fin n) R → ℂ) : Prop := ∃ Ω, IsCompact Ω ∧ ∀ g, f g ≠ 0 → g ∈ UnipotentSaturation₂ Ω
end
def IsContinuousCompactSupport₅ {L : Type} [TopologicalSpace L] (α : L → ℂ) : Prop := Continuous α ∧ HasCompactSupport α
def cj {L H : Type} [Group L] [Group H] [MeasurableSpace L] (ν : Measure L) (j : L →* H) (α : L → ℂ) (w : H → ℂ) (g : H) : ℂ := ∫ x, α x * w (g * j x) ∂ν
def HasHalfIntegerRealPart (z : ℂ) : Prop := ∃ m : ℤ, 2 * z.re = m
def IsModerateWeight (a' a : ℝ) (ω : ℝ → ℝ) : Prop := Continuous ω ∧ (∀ x, 0 < ω x) ∧ ∀ x y, ω (x + y) ≤ ω x * max (Real.exp (a * y)) (Real.exp (a' * y))
def EventuallyRecurrentNoZeroInDisc (r : ℝ) (c : ℤ → ℂ) : Prop := ∃ (Q : ℂ[X]) (j₁ : ℤ), (∀ x : ℂ, ‖x‖ < r → Q.eval x ≠ 0) ∧ ∀ j ≥ j₁, ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * c (j - i) = 0

section
variable {K : Type} [NormedField K] {n m : ℕ}
def IsBiInvariantHaarMeasure (ν : Measure (GL (Fin n) K)) : Prop := ν.IsHaarMeasure ∧ ν.IsMulRightInvariant ∧ ν.IsInvInvariant
def sz (g : GL (Fin n) K) : ℝ := 1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)
def bd (d : ℕ) (σ : ℝ) (t : Fin m → Kˣ) : ℝ := ∏ i : Fin m, ‖(t i).val‖ ^ ((d : ℝ) * ((m : ℝ) / 2 - i.val - σ))
def UniformTorusBound (d : ℕ) (σ : ℝ) {Y : Type} (W : Y → GL (Fin (m + 1)) K → ℂ) : Prop := ∀ Ω, IsCompact Ω → ∃ C : ℝ, ∀ y t, ∀ o ∈ Ω, ‖W y (up m.le_succ (dg t) * o)‖ ≤ C * bd d σ t
def NormInvariantUnipotentCentre (w : GL (Fin n) K → ℂ) : Prop := IsLeftUnipotentInvariant (fun g => ‖w g‖) ∧ ∀ z g, ‖w (blockScalarDiagonal n z * g)‖ = ‖w g‖
structure HarishChandraFunctionProperties (d : ℕ) (Ξ : GL (Fin (m + 1)) K → ℝ) : Prop where
  pos : ∀ g, 0 ≤ Ξ g
  maj : ∀ (ν : Measure (GL (Fin (m + 1)) K)) (σ : ℝ) (Y : Type) (W : Y → GL (Fin (m + 1)) K → ℂ) Ω, ν.IsHaarMeasure → 0 ≤ σ → (∀ y, NormInvariantUnipotentCentre (W y)) → UniformTorusBound d σ W → IsCompact Ω →
    ∃ C : ℝ, ∀ y g, ∫⁻ z in Ω, ‖W y (z * g)‖ₑ ∂ν ≤ ENNReal.ofReal (C * (Ξ g * sz g ^ (2 * m * d * σ)))
  lp : ∀ p : ℝ, 2 < p → ∃ ε : ℝ, 0 < ε ∧ ∀ μ : Measure (GeneralLinearGroup.det : GL (Fin (m + 1)) K →* Kˣ).ker, μ.IsHaarMeasure →
    MemLp (fun h => Ξ h.1 * sz h.1 ^ ε) (ENNReal.ofReal p) μ
  tor : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, ∀ (t : Fin (m + 1) → Kˣ) (π : Equiv.Perm (Fin (m + 1))), Ξ (dg t) ≤ C * dh (t ∘ π) ^ (d * θ)
def XiB (Ξ : GL (Fin n) K → ℝ) (c : GL (Fin n) K → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ h, ‖c h‖ ≤ C * (Ξ h * sz h ^ ε)
end

section
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ} {H : Type} [Group H]
open GeneralLinearForms.ArchimedeanWhittaker
def IsTestFunction₂ (α : GL (Fin n) 𝕜 → ℂ) : Prop := IsContinuousCompactSupport₅ α ∧ SmoothAt (MonoidHom.id _) α
def ld (g : GL (Fin n) 𝕜) : ℝ := Real.log (md g.val.det)
def caps (u : List ℂ) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := u.foldr (capelli (MonoidHom.id _)) f
def wd (w : List (Fin n × Fin n)) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := w.foldr (fun p => elementaryLieDerivative (MonoidHom.id _) p.1 p.2) f
variable (ν : Measure (GL (Fin n) 𝕜))
def Ann (l : Multiset ℂ) (F : GL (Fin n) 𝕜 → ℂ) : Prop := IsContinuousCompactSupport₅ F ∧ ∀ w, InfAt (MonoidHom.id _) w l → ∫ x, F x * w x ∂ν = 0
def WkI (j : GL (Fin n) 𝕜 →* H) (l : Multiset ℂ) (φ : H → ℂ) : Prop := l.card = n ∧ ∀ F, Ann ν l F → ∀ g, cj ν j F φ g = 0
def IsKernelPair₂ (u : List ℂ) (α α' : GL (Fin n) 𝕜 → ℂ) : Prop := IsContinuousCompactSupport₅ α ∧ IsContinuousCompactSupport₅ α' ∧ ∀ (l : Multiset ℂ) (s : ℂ),
  Ann ν l fun x => (α' x⁻¹ - (u.map fun a => (l.map fun z => a - z - s).prod).prod * α x⁻¹) * exp (s * ld x)
variable (lam : Measure (GL (Fin n) 𝕜))
structure UnipotentQuotientMeasureProperties : Prop where
  sf : SFinite lam
  rt : ∀ F : GL (Fin n) 𝕜 → ℝ≥0∞, Measurable F → IsLeftUnipotentInvariant F → ∀ x, ∫⁻ g, F (g * x) ∂lam = ∫⁻ g, F g ∂lam
  tor : ∀ F : GL (Fin n) 𝕜 → ℝ≥0∞, Measurable F → IsLeftUnipotentInvariant F → ∀ t : Fin n → 𝕜ˣ, ∫⁻ g, F (dg t * g) ∂lam = ENNReal.ofReal (dh t ^ (2 * dd 𝕜)) * ∫⁻ g, F g ∂lam
  fin : ∀ Ω, IsCompact Ω → lam (UnipotentSaturation₂ Ω) < ⊤
  ne : lam ≠ 0
def nw (ω : ℝ → ℝ) (f : GL (Fin n) 𝕜 → ℂ) : ℝ≥0∞ := ∫⁻ g, (‖f g‖ₑ * ENNReal.ofReal (ω (ld g))) ^ 2 ∂lam
def WeightedNormOperatorComparison : Prop := ∀ (a' a : ℝ) (u : List ℂ), -1 / 2 < a' → a' ≤ a → a < 0 → (∀ z ∈ u, HasHalfIntegerRealPart z) → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ω α α' f, IsModerateWeight a' a ω → IsKernelPair₂ ν u α α' → Continuous f → TyN ek f → HasCompactSupportModUnipotent f →
  nw lam ω (cj ν (MonoidHom.id _) α f) ≤ C * nw lam ω (cj ν (MonoidHom.id _) α' f)
def Low : Prop := ∀ (a' a : ℝ) (u : List ℂ), -1 / 2 < a' → a' ≤ a → a < 0 → (∀ z ∈ u, HasHalfIntegerRealPart z) → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ω f, IsModerateWeight a' a ω → SmoothAt (MonoidHom.id _) f → TyN ek f →
  nw lam ω f < ⊤ → nw lam ω f ≤ C * nw lam ω (caps u f)
def IsWeakWhittakerFunction (l : Multiset ℂ) (w : GL (Fin n) 𝕜 → ℂ) : Prop := Continuous w ∧ TyN ek w ∧ WkI ν (MonoidHom.id _) l w
def SmoothingImprovesBound (ν : Measure (GL (Fin (m + 1)) 𝕜)) (l : Multiset ℂ) (r : ℕ) : Prop := ∀ α (Y : Type) (W : Y → GL (Fin (m + 1)) 𝕜 → ℂ) (σ₀ σ : ℝ), IsTestFunction₂ α → σ₀ < 1 / 2 → 0 < σ → σ < 1 / 2 →
  (∀ y, IsWeakWhittakerFunction ν l (W y)) → UniformTorusBound (dd 𝕜) σ₀ W → UniformTorusBound (dd 𝕜) σ fun y => (cj ν (MonoidHom.id _) α)^[r + 1] (W y)
end

structure AdelicFactorPlace (k : Type) [Field k] [NumberField k] (K : Type) [NormedField K] where
  s : K →ₙ+* Ad k
  p : Ad k →+* K
  cs : Continuous s
  cp : Continuous p
  ps : ∀ x, p (s x) = x
  sp : ∀ x y, s x * y = s (x * p y)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
section
variable {K : Type} [NormedField K] (P : AdelicFactorPlace k K)
def AdelicFactorPlace.j : GL (Fin n) K →* G k n := emb P.s
def AdelicFactorPlace.π : G k n →* GL (Fin n) K := GeneralLinearGroup.map P.p
def AdelicFactorPlace.off (h : G k n) : G k n := h * (P.j (P.π h))⁻¹
def AdelicFactorPlace.ι (t : Kˣ) : (Ad k)ˣ := GeneralLinearGroup.det (P.j (blockScalarDiagonal 1 t : GL (Fin 1) K))
def AdelicFactorPlace.IsAwayFromPlace (u : Pl k) : Prop := ∀ x, pv u (P.s x) = 0
def AdelicFactorPlace.placeTensor (f : GL (Fin n) K → ℂ) (b : G k n → ℂ) (h : G k n) : ℂ := f (P.π h) * b (P.off h)
def AdelicFactorPlace.lam [AdeleTopologyProperties k] (b : G k n → ℂ) : Measure (GL (Fin n) K) := ((qm k n 0).withDensity fun h => ‖b (P.off h)‖ₑ ^ 2).map P.π
end
section
variable {𝕜 : Type} [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜)
structure AdelicFactorPlace.Inf : Prop where
  fin : ∀ u, P.IsAwayFromPlace u
  psi : ∀ x, psi (P.s x) = ArchimedeanWhittaker.ek x
  ln : ∀ t, ln (P.ι t) = Real.log (ArchimedeanWhittaker.md t.val)
def AdelicFactorPlace.InfinitesimalCharacterCompatible (τ : k →+* ℂ) : Prop := ∀ (n : ℕ) (φ : G k n → ℂ) (l : Multiset ℂ), RamanujanSelberg.HasInfinitesimalCharacter τ φ l ↔ InfAt P.j φ l
def AdelicFactorPlace.HasHalfIntegerInfinitesimalCharacter (f : Form k) (ν : Measure (GL (Fin f.n) 𝕜)) : Prop := ∃ l, (∀ z ∈ l, HasHalfIntegerRealPart z) ∧ ∀ v, InCuspidalClass f v → WkI ν P.j l v
end

variable (k) in
structure AuxiliaryPlaceData where
  u₀ : Pl k
  u₁ : Pl k
  u₂ : Pl k
  δ : (u₀.adicCompletion k)ˣ
  ϖ : (u₀.adicCompletion k)ˣ
  t : u₁.adicCompletion k
  ξ : ℕ → (u₁.adicCompletion k)ˣ →* ℂˣ
def AuxiliaryPlaceData.IsAdmissibleAuxiliaryPlaces (D : AuxiliaryPlaceData k) : Prop := D.u₀ ≠ D.u₁ ∧ D.u₀ ≠ D.u₂ ∧ D.u₁ ≠ D.u₂ ∧ HasAddCharConductorMaximalIdeal D.u₀ D.δ ∧ Unif D.u₀ D.ϖ ∧ IwahoriForms.IsUnitaryCharactersOfLevel D.u₁ D.t D.ξ
structure IsAdapted₂ (D : AuxiliaryPlaceData k) (A : G k m → ℂ) : Prop where
  cont : Continuous A
  ne : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A
  cn : HasCompactSupportModUnipotent A
  t0 : 2 ≤ m → Eqv D.u₀ D.δ D.ϖ A
  t1 : IwahoriForms.IwX D.u₁ D.t D.ξ⁻¹ A
  t2 : (∀ g, A g ≠ 0 → ReductionTheory.NK D.u₂ g) ∧ ∀ κ ∈ KO D.u₂ m, ∀ g, A (g * finitePlaceEmbedding D.u₂ κ) = A g
def unipotentSaturationCutoff (u : Pl k) (t : u.adicCompletion k) (A : G k m → ℂ) (g : G k m) : ℂ := if gv u g ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t) then A g else 0
def IsCuspidalEigenform₂ (h : 0 < m) (φ : G k m → ℂ) : Prop := ∃ hφ, InCuspidalClass ⟨m, h, φ, hφ⟩ φ ∧ IsPositiveScalarInvariant φ
variable (k m) in
def HasIwahoriTypePlaces : Prop := ∀ T : Finset (Pl k), ∃ u ∉ T, ∃ t ξ, IwahoriForms.IsUnitaryCharactersOfLevel u t ξ ∧ ∀ f : Form k, f.n = m → InCuspidalClass f f.φ → IwahoriForms.IwX u t ξ f.φ → f.IsTemperedAtAlmostAllPlaces
def HasTemperedWhittakerBound (v : Pl k) (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) : Prop := ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∀ t, ∀ κ ∈ KO v m, ‖w (up m.le_succ (dg t * κ))‖ ≤ C * bd 1 σ t
variable [AdeleTopologyProperties k]
def Den (F : G k m → ℂ) (d : ℝ → ℂ) : Prop := IsContinuousCompactSupport₅ d ∧ ∀ ρ : ℝ → ℂ, Continuous ρ → ∫ x, d x * ρ x = ∫ g, F g * ρ (lnd g) ∂qm k m 0
def lw (v : Pl k) (c : k) (φ : G k n → ℂ) (y : G k n) (x : GL (Fin n) (v.adicCompletion k)) : ℂ := co c 0 φ (y * finitePlaceEmbedding v x)
def LocalFunctionSpan (v : Pl k) (c : k) (f : Form k) (t : v.adicCompletion k) : Submodule ℂ (GL (Fin f.n) (v.adicCompletion k) → ℂ) :=
  Submodule.span ℂ {w | ∃ φ y, InCuspidalClass f φ ∧ LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t φ ∧ gv v y = 1 ∧ w = lw v c φ y}
def cf (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (w' : GL (Fin m) (v.adicCompletion k) → ℂ) : ℤ → ℂ := GammaMultiplicativity.Lc v ϖ fun h => w (up m.le_succ h) * w' h
def PtF (v : Pl k) (φ : G k (m + 1) → ℂ) (h : IsCuspForm φ) : Prop := ∀ ψ y, InCuspidalClass ⟨m + 1, m.succ_pos, φ, h⟩ ψ → gv v y = 1 → ∀ σ : ℝ, 0 < σ → UniformTorusBound 1 σ fun _ : Unit => lw v 1 ψ y

end GeneralLinearForms.AdaptedFunctions
