import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsExponentLoweringOperator (γ : ℂ) {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (L : List CharacterEntry) (J J' : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ), (∀ G ∈ NormalisedPrincipalSeries (sh1 L n (-tau 𝕜)), J (fun g => vv 0 g * G g) = J' G) →
    (∀ F ∈ NormalisedPrincipalSeries (n := n + 1) L, ∀ a b : Fin (n + 1), a < b → J (dH a b F) = (if a.val + 1 = b.val then γ else 0) * J F) →
    ∀ f ∈ NormalisedPrincipalSeries L, PolynomialDifferentialOperatorSum w k p (kap 𝕜 n (sh1 L n (-tau 𝕜))) f ∈ NormalisedPrincipalSeries (sh1 L n (-tau 𝕜)) ∧ J f = J' (PolynomialDifferentialOperatorSum w k p (kap 𝕜 n (sh1 L n (-tau 𝕜))) f)
def LoweringIterate {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (L : List CharacterEntry) :
    ℕ → (GL (Fin (n + 1)) 𝕜 → ℂ) → GL (Fin (n + 1)) 𝕜 → ℂ
  | 0 => id
  | A + 1 => fun f => PolynomialDifferentialOperatorSum w k p (kap 𝕜 n (sh1 L n (-((A + 1 : ℕ) : ℤ) • tau 𝕜))) (LoweringIterate w k p L A f)
def HasRestrictionDecay (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (V : Set (GL (Fin (n + 1)) 𝕜 → ℂ)) (K : ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), ∀ f ∈ V, ∀ B, PBk N f B → ∀ x, ‖l (res f x)‖ ≤ C * B * nx x ^ (-K)
def DegreeMulRankAddOne (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ℝ := dd 𝕜 * n + 1
def rwM (e : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a b => if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 e b else 0

def PartitionOfUnityLeibnizRule : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f : GL (Fin (n + 1)) 𝕜 → ℂ), Sm f → (∀ j, Sm (vv (𝕜 := 𝕜) (n := n) j) ∧ Sm (ub (𝕜 := 𝕜) (n := n) j)) ∧ (∀ g : GL (Fin (n + 1)) 𝕜, ∑ j, vv j g * ub j g = 1) ∧
  (∀ a b j, dH a b (fun g => vv j g * f g) = fun g => (if b = j then vv a g * f g else 0) + vv j g * dH a b f g) ∧
  ∀ L, f ∈ NormalisedPrincipalSeries L → ∀ j, (fun g => vv j g * f g) ∈ NormalisedPrincipalSeries (sh1 L n (tau 𝕜)) ∧ (fun g => ub j g * f g) ∈ NormalisedPrincipalSeries (sh1 L n (-tau 𝕜))
def St_left : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L, ∀ (a : Fin (n + 1)) (g : GL (Fin (n + 1)) 𝕜),
  ∑ l, vv l g * dH a l f g = kap 𝕜 n L * vv a g * f g
def St_alg : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (γ : ℂ), γ ≠ 0 → ∃ (ι : Type) (_ : Fintype ι) (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ),
  IsExponentLoweringOperator γ w k p 𝕜
def DerivativeProductNormBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (w : List (Fin (n + 1) × Fin (n + 1))) (k : Fin (n + 1)) (N : ℕ), ∃ C : ℝ, ∀ f : GL (Fin (n + 1)) 𝕜 → ℂ, Sm f → ∀ B,
  PBk (N + w.length) f B → PBk N (holomorphicFieldWord w fun g => ub k g * f g) (C * B)
def LoweringOperatorIterate : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (γ : ℂ) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ), IsExponentLoweringOperator γ w k p 𝕜 →
  ∀ (L : List CharacterEntry) (A : ℕ), (∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L, LoweringIterate w k p L A f ∈ NormalisedPrincipalSeries (sh1 L n (-(A : ℤ) • tau 𝕜))) ∧
    (∀ f f' : GL (Fin (n + 1)) 𝕜 → ℂ, f ∈ NormalisedPrincipalSeries L → f' ∈ NormalisedPrincipalSeries L → ∀ a : ℂ, LoweringIterate w k p L A (a • f + f') = a • LoweringIterate w k p L A f + LoweringIterate w k p L A f') ∧
    (∀ (R : ℝ) (N : ℕ), ∃ (C : ℝ) (N' : ℕ), ∀ M, IsNearExponentList (n + 1) L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) M, ∀ B, PBk N' f B → PBk N (LoweringIterate w k p M A f) (C * B)) ∧
    ∀ (v : Fin (n + 1) → ℂ) (F : ℂ → GL (Fin (n + 1)) 𝕜 → ℂ), HS F → (∀ s, F s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) → HS fun s => LoweringIterate w k p (auxiliaryItem₄ L (s • v)) A (F s)
def St_res : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (x : Fin n → 𝕜), (∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L, res f x ∈ NormalisedPrincipalSeries L) ∧
  ∀ F : ℂ → GL (Fin (n + 1)) 𝕜 → ℂ, HS F → HS fun s => res (F s) x
def RestrictionDecayBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (R : ℝ) (N : ℕ), ∃ C r : ℝ, ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) M, ∀ B, PBk N f B → ∀ x,
  PBk N (res f x) (C * B * nx x ^ (r + dd 𝕜 / 2 * (M.getD n 0).2.re))
def JacquetFunctionalDecay : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsLam μ c l → ∀ (L : List CharacterEntry) (R K : ℝ), ∃ (N : ℕ) (C a₀ : ℝ), ∀ M, IsNearExponentList n L R M →
  (M.getD n 0).2.re ≤ -a₀ → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) M, ∀ B, PBk N f B → ∀ x, ‖l M (res f x)‖ ≤ C * B * nx x ^ (-K)
def JapaneseBracketWeightIntegrable : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ), μ.IsAddHaarMeasure →
  Integrable (fun x : Fin n → 𝕜 => nx x ^ (-DegreeMulRankAddOne 𝕜 n) * (1 + ‖x‖)) (Measure.pi fun _ => μ)

def JacquetIntegralRecursion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (γ : ℂ) (L : List CharacterEntry) (J : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ),
  (∀ F ∈ NormalisedPrincipalSeries (n := n + 1) L, ∀ a b : Fin (n + 1), a < b → J (dH a b F) = (if a.val + 1 = b.val then γ else 0) * J F) →
  ∀ g ∈ NormalisedPrincipalSeries (sh1 L n (-tau 𝕜)), ∀ a k : Fin (n + 1), a.val + 1 = k.val → γ * J (fun x => vv k x * g x) =
    ∑ l : Fin (n + 1), if l < k then J (fun x => vv l x * (-dH a l g x + if l = a then ((n : ℂ) + 1 - k.val + kap 𝕜 n (sh1 L n (-tau 𝕜))) * g x else 0)) else 0
def RestrictionSmoothNormBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (N : ℕ), ∃ C : ℝ, ∀ G : GL (Fin (n + 1)) 𝕜 → ℂ, Sm G → ∀ B, PBk N G B → ∀ o : GL (Fin (n + 1)) 𝕜, IsUnitaryGL o →
  PBk N (fun h : GL (Fin n) 𝕜 => G (up (Nat.le_succ n) h * o) * mp h.val.det (-1 / 2)) (C * B)

end GeneralLinearForms.JacquetFunctionals
