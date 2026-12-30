import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.LocalIntegralConvergence
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffFiniteExpansion
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.WeakIdentity
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerFactorisation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ParameterSums
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.InducingSection
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.DiagonalSigns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LevelCuts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.EigenvectorFromZeros (uh)

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} (S : Finset (Pl k))
def IsModulusBelowDifferent (M : (Ad k)ˣ) : Prop := S.Nonempty ∧ IsModulus₂ S M ∧ ∀ D, IsDif D → ∀ v ∈ S, ‖pv v M.val‖ * ‖pv v D.val‖ < 1
structure CompactMultiplicativeCharacter (M : (Ad k)ˣ) (X : Subgroup (G k m)) (χ : G k m → ℂ) (M₁ : (Ad k)ˣ) : Prop where
  on : ∀ x ∈ X, IsTrivialOffPlaces S x
  cpt : IsCompact (X : Set (G k m))
  mul : ∀ x ∈ X, ∀ y ∈ X, χ (x * y) = χ x * χ y
  abs : ∀ x ∈ X, ‖χ x‖ = 1
  md : IsModulus₂ S M₁ ∧ ∀ v, ‖pv v M₁.val‖ ≤ ‖pv v M.val‖
  lev : ∀ y, Near S 0 M₁ y → y ∈ X ∧ χ y = 1
  uni : ∀ y ∈ X, Uni y → χ y = psi (sup 0 y)
  ps1 : ∀ z : Ad k, pinf z = 0 → (∀ v, ‖pv v z‖ ≤ ‖pv v M₁.val‖) → (∀ v ∉ S, pv v z = 0) → psi z = 1
  par : ∀ u ∈ S, ∀ i, 0 < i → i ≤ m → ∃ (t : (u.adicCompletion k)ˣ) (c : ℂ), c ≠ 1 ∧ ‖t.val - 1‖ ≤ ‖pv u M.val‖ ∧ ‖t.val - 1‖ < 1 ∧
    ∀ o ∈ KO u m, finitePlaceEmbedding u (o⁻¹ * blockScalarDiagonal i t * o) ∈ X ∧ χ (finitePlaceEmbedding u (o⁻¹ * blockScalarDiagonal i t * o)) = c
def IsNonnegativeFiniteZetaSum (a κ : G k m → ℂ) (z : ℂ → ℂ) : Prop := ∃ (N : ℕ) (c : Fin N → ℝ) (y : Fin N → G k m), (∀ j, 0 ≤ c j ∧ IsTrivialOffPlaces S (y j)) ∧
  (∀ s, z s = ∑ j, c j * a (y j) * κ (y j) * exp ((s - 1 / 2) * lnd (y j))) ∧ (a 1 ≠ 0 → ∃ j, 0 < c j ∧ a (y j) ≠ 0)
end
def SingleColumnCutOperator : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) S (M : (Ad k)ˣ) (l : ℕ), l + 1 < n → IsModulusBelowDifferent S M → ∃ ν : G k n →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces S y ∧ ∃ x, y = RankinSelbergDefinitions.col (l + 1) x) ∧
  ∀ F : G k n → ℂ, Lev S M F → Lev S (M ^ 5) (act ν F) ∧ ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow (l + 1) g → Ofs S x → (IsPartialWhittakerType 1 S (l + 1) F → act ν F (g * x) = 0) ∧ ∀ p ≤ l, IsPartialWhittakerType 1 S p F → act ν F (g * x) = if IsRowCongruentToBasisVector S M l g then F (g * x) else 0
def St_cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) S (M : (Ad k)ˣ), IsModulusBelowDifferent S M → ∃ μ U, UnipotentCutoffData (n := m + 1) 1 S M 0 m μ (M ^ 5 ^ m) U ∧ IsCut S M μ (M ^ 5 ^ m) U
def OnA (X : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k], UniformInfinitePlaces k ℝ (k →+* ℂ) → Finset (Pl k) → (Ad k)ˣ → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) S M, (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → IsModulusBelowDifferent S M → WhittakerRays.IsUnramifiedCharacterOff (1 : k) S → X k A S M
def FiniteTranslateCutOperator : Prop := OnA fun k _ _ _ _ _ S M => ∀ m : ℕ, ∃ (μ : G k (m + 1) →₀ ℂ) (aS : G k m → ℂ), (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧ aS 1 ≠ 0 ∧ ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ →
  Lev Set.univ (M ^ 5 ^ m) (act μ Θ) ∧ ColumnMeansVanishOn 1 {g | ∀ u ∈ S, EigenvectorFromZeros.HasLastRowZeroOffDiagonal (gv u g)} (act μ Θ) ∧ ∀ h y, IsTrivialOffPlaces S h → Ofs S y → co 1 0 (act μ Θ) (uh h * y) = aS h * co 1 0 Θ y
def St_fac : Prop := OnA fun k _ _ _ _ A S M => ∀ (m : ℕ) a β (Φ₀ : G k (m + 1) → ℂ), HasLocalGodementJacquetData A S a β Φ₀ → Lev Set.univ M Φ₀ → ∃ κ w Θ, IsFactorisableAutomorphic (n := m + 1) A S (M ^ 5 ^ m) a β κ w Θ ∧ ∀ τ, w τ 1 ≠ 0
def CharacterMeanOperatorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) S (M : (Ad k)ˣ) X χ M₁ μc M' U, CompactMultiplicativeCharacter (m := m) S M X χ M₁ → IsCut (m := m) S M₁ μc M' U → ∃ μX, IsMean S X χ μX M'
def St_muD : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ) X χ M₁ μc M' U μX, S.Nonempty → CompactMultiplicativeCharacter (m := m) S M X χ M₁ → IsCut S M₁ μc M' U → IsMean S X χ μX M' →
  ∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → IsWhittakerTypeWeight S 1 (fun h => act μX (act μc Λ) (uh (cS S h))) ∧ (Λ 1 ≠ 0 → act μX (act μc Λ) 1 ≠ 0) ∧
    ∀ h, IsTrivialOffPlaces S h → act μX (act μc Λ) (uh h) ≠ 0 → ∃ y, ∃ x ∈ X, Uni y ∧ IsTrivialOffPlaces S y ∧ h = y * x
def St_muW : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ) X χ M₁ μc M' U μX, S.Nonempty → CompactMultiplicativeCharacter (m := m) S M X χ M₁ → IsCut S M₁ μc M' U → IsMean S X χ μX M' →
  ∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → IsWhittakerTypeWeight S (-1) (fun h => act μX (act μc Λ) (wl (m + 1) * transposeInverse₃ (uh (cS S h))))
def St_muZ : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) u₀ (M : (Ad k)ˣ) X χ M₁ μX M', u₀ ∈ S → CompactMultiplicativeCharacter (m := m) S M X χ M₁ → IsMean S X χ μX M' →
  ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → ∀ ν : G k (m + 1) →₀ ℂ, Lev S M' (act ν Θ) → ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μX (act ν Θ) ∘ transposeInverse₃)
def CongruenceGroupCharacterData : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) N a χ, MatrixZetaIntegrals.TwistingDatum S N a χ → IsModulusBelowDifferent S N → (∀ D, IsDif D → ∀ u ∈ S, ∀ i : ℕ, 0 < i → i ≤ m → ‖pv u N.val‖ * ‖pv u D.val‖ < ‖(i : u.adicCompletion k)‖) →
  ∃ X : Subgroup (G k m), (∀ x, x ∈ X ↔ Near S 0 N x) ∧ CompactMultiplicativeCharacter S N X (fun x => conj (χ (GeneralLinearGroup.det x))) (N ^ 2)
def UnipotentTranslateOperatorAtPlace : Prop := OnA fun k _ _ _ _ _ S M => ∀ m : ℕ, ∀ u₀ ∈ S, ∃ μ₀ : G k (m + 1) →₀ ℂ, (∀ y ∈ μ₀.support, IsTrivialOffPlaces {u₀} y ∧ Uni y) ∧ (∀ Λ : G k (m + 1) → ℂ, Lev S M Λ → Lev S (M ^ 5 ^ m) (act μ₀ Λ)) ∧
  (∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → Λ 1 ≠ 0 → act μ₀ Λ 1 ≠ 0) ∧
  ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → ∀ ν : G k (m + 1) →₀ ℂ, (∀ y ∈ ν.support, IsUnipotentFromRow m (gv u₀ y)) → ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act ν (act μ₀ Θ))
def St_sup : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) S (M : (Ad k)ˣ) (P : G k (m + 1) → ℂ) h, IsModulusBelowDifferent S M → IsPartialWhittakerType 1 S 0 P → Lev S M P → IsTrivialOffPlaces S h → P (wl (m + 1) * transposeInverse₃ (uh h)) ≠ 0 → lnd h ≤ -(m * (m + 1)) * ln M
def IsWeightOperatorOnPlaces {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} (S : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (B : ℝ) (μ : G k (m + 1) →₀ ℂ) (u₀ : Pl k) : Prop := (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧
  (∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → IsWhittakerTypeWeight S 1 (fun h => act μ Λ (uh (cS S h))) ∧ (Λ 1 ≠ 0 → act μ Λ 1 ≠ 0) ∧ IsWhittakerTypeWeight S (-1) (fun h => act μ Λ (wl (m + 1) * transposeInverse₃ (uh (cS S h)))) ∧ ∀ h, IsTrivialOffPlaces S h →
    (act μ Λ (uh h) ≠ 0 → ∃ y x, Uni y ∧ IsTrivialOffPlaces S y ∧ Near S 0 N x ∧ h = y * x ∧ act μ Λ (uh h) = psi (sup 0 y) * conj (χ (GeneralLinearGroup.det x)) * act μ Λ 1) ∧ (act μ Λ (wl (m + 1) * transposeInverse₃ (uh h)) ≠ 0 → lnd h ≤ B)) ∧
  ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μ Θ) ∧ ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μ Θ ∘ transposeInverse₃)
def St_mu : Prop := OnA fun k _ _ _ _ _ S M => ∀ (m : ℕ) N a χ, MatrixZetaIntegrals.TwistingDatum S N a χ → (∀ v, ‖pv v N.val‖ ≤ ‖pv v (M ^ 5 ^ m).val‖) →
  (∀ D, IsDif D → ∀ u ∈ S, ∀ i : ℕ, 0 < i → i ≤ m → ‖pv u N.val‖ * ‖pv u D.val‖ < ‖(i : u.adicCompletion k)‖) → ∃ μ u₀, IsWeightOperatorOnPlaces (m := m) S M N χ (-(m * (m + 1) * 2 * 5 ^ m) * ln N) μ u₀
def St_znS : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) (c : k) (a₁ : G k m → ℂ) (M : (Ad k)ˣ), IsWhittakerTypeWeight S c a₁ → IsModulus₂ S M → ∃ (N : ℕ) (t : Fin N → Fin m → (Ad k)ˣ) (κ : Fin N → G k m),
  (∀ j i, pinf (t j i).val = 1) ∧ (∀ j, Near Set.univ 0 1 (κ j) ∧ IsTrivialOffPlaces S (dg (t j) * κ j)) ∧
    ∀ z : G k m, glInfiniteComponent z = 1 → a₁ z ≠ 0 → (∀ u ∉ S, ReductionTheory.NK u z) → ∃ (j : Fin N) (y σ : G k m), Uni y ∧ glInfiniteComponent y = 1 ∧ Near Set.univ 0 M σ ∧ z = y * (dg (t j) * κ j) * σ
def ZetaIntegralLargeRealPart : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (c : ℤ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (a b : Sys k)
    (κ' : G k m → ℂ) (sh : G k (m + 1) → ℂ) (a₁ : G k m → ℂ), 0 < m → (c = 1 ∨ c = -1) → (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → NuK ν → WhittakerRays.IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff c S a sh → IsWhittakerTypeWeight S (c : k) a₁ →
  (∀ u ∉ S, (b u).card = m ∧ (0 : ℂ) ∉ b u) → (∃ C : ℝ, ∀ u ∉ S, ∀ z ∈ b u, ‖z‖ ≤ q u ^ C) → ∃ Z z : ℂ → ℂ, (∃ σ : ℝ, ContinuousOn Z {s | σ < s.re}) ∧ IsNonnegativeFiniteZetaSum S a₁ κ' z ∧
    (∀ Λ, IsEuler S (fun u => eulerFactorPolynomial (ten (a u) (b u))) Λ → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Z s = z s * Λ s) ∧
    ∀ (v : G k m → ℂ) W' w, Continuous v → (∃ C, ∀ g, ‖v g‖ ≤ C) → IsInvariantRationalUnipotentFromRow m v → Lev Set.univ M v → (∀ u ∉ S, Sat u v (b u)) → WhittakerFactorsAtInfinity A (-c) v κ' W' → (∀ τ, IsWhittakerTypeWithGauges ((-c : ℤ) : ℝ) (W' τ)) → (∀ τ, IsWhittakerModerateUnderCentre (c : ℝ) (w τ)) →
      IsGaugeDominated (rs (WhittakerProduct₂ w sh) a₁) → IsUnipotentEquivariant₃ (c : k) (rs (WhittakerProduct₂ w sh) a₁) → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → (∀ τ, INi volume ν (archZetaIntegrand m.le_succ (w τ) (W' τ) s)) ∧
        zt ((-c : ℤ) : k) (rs (WhittakerProduct₂ w sh) a₁) v (s - 1 / 2) = Z s * ∏ τ, ze volume ν m.le_succ (w τ) (W' τ) s
def ZetaIntegralFiniteParts₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (h0 : 0 < m) φ hφ (S : Finset (Pl k)) M a b κ' (sh : G k (m + 1) → ℂ) a₁ b₁,
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → NuK ν → WhittakerRays.IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → IsWhittakerTypeWeight S 1 a₁ → IsWhittakerTypeWeight S (-1) b₁ → Par ⟨m, h0, φ, hφ⟩ S b → ∃ ZA ZB za zb κ'', ArchimedeanConverse.ZetaIntegralFiniteParts₃ A ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB ∧ IsNonnegativeFiniteZetaSum S a₁ κ' za ∧ IsNonnegativeFiniteZetaSum S b₁ κ'' zb ∧
    ∀ Λ Λ', IsEuler S (fun u => eulerFactorPolynomial (ten (a u) (b u))) Λ → IsEuler S (fun u => eulerFactorPolynomial (ten ((a u).map (·⁻¹)) ((b u).map (·⁻¹)))) Λ' → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ZA s = za s * Λ s ∧ ZB s = zb s * Λ' s

end GeneralLinearForms.LevelCuts
