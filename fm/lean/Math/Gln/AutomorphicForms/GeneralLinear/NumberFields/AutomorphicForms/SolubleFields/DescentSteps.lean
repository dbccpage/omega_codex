import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Statement02
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Statement

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)

structure Scene : Type 1 where
  M : GoodFieldModel.Model
  P : GoodFieldModel.RealPlace M
  R : Systems
  core : Descent.Core
  cond : ∃ ι, EpsilonFactors₂.RationalConductorFormula ι M.j
  liftingCondition : GoodFieldModel.GoodFieldModelHypotheses M
  tied : Tied M R
  rules : Rules R
  moves : Moves R
  factors : Factors R
def SettingExists : Prop := Descent.Core → Nonempty Scene
def HasTraceNormOne {k : Type} [Field k] [NumberField k] (a : Sys k) : Prop := HasMeanInnerProduct (tr a) (tr a) 1
def en (z : ℂ) : CharacterEntry := (⌊2 * z.re⌋, z.im * I)
def shifts (Y : Multiset CharacterEntry) : Multiset ℂ := Y.bind fun x => {x.2 + (x.1.natAbs : ℂ) / 2, x.2 + (x.1.natAbs : ℂ) / 2 + 1}

variable (Z : Scene) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] [AdeleTopologyProperties ℚ]
def Lists (φ : C(Z.M.H k, ℂ)) (l : (k →+* ℂ) → Multiset ℂ) : Prop := ∀ (x : Z.M.Z) ζ, extend φ (x⁻¹ * Z.P.ι (eW ζ) * x) = tx (l (Z.P.b k x)) ζ
def HasCond (γ : Sys k) (N : ℝ) : Prop := ∃ μ ε, EpsilonFactors₂.HasFunctionalEquation q (lr (inductionToRat γ)) μ N ε
def St_over : Prop := ∀ φ (γ : Sys k) d, TraceMatchesFrobenius (Z.M.Fr k) φ γ → Automorphic.IsChar d φ → IsWeaklyAutomorphic (inductionToRat γ) ∧ (∀ᶠ v in cofinite, (γ v).card = d) ∧ Automorphic.IsChar (d * finrank ℚ k) (Automorphic.ind φ) ∧
  ∃ ψ : C(Z.M.H ℚ, ℂ), Z.M.Tr ψ (inductionToRat γ) ∧ extend ψ = Automorphic.ind φ ∧ Automorphic.ind ψ = Automorphic.ind φ
def St_lists : Prop := IsTotallyComplex k → ∀ φ γ, TraceMatchesFrobenius (Z.M.Fr k) φ γ → (∀ w, Outer w → Automorphic.ind φ (Z.P.ι w) = 0) ∧ ∃ l, (∀ l', Lists Z k φ l' ↔ l' = l) ∧
  (∀ ζ, Automorphic.ind φ (Z.P.ι (eW ζ)) = ∑ σ, tx (l σ) ζ) ∧ ∀ σ, l (ComplexEmbedding.conjugate σ) = (l σ).map (-conj ·) ∧ ∀ z ∈ l σ, ∃ m : ℤ, 2 * z.re = m
def ParameterListMatch [IsTotallyComplex k] : Prop := ∀ (E : Setting k) φ (f : Form k) S τ l w, Par f S τ → TraceMatchesFrobenius (Z.M.Fr k) φ τ → Lists Z k φ l → (l w.embedding).map en = E.Φ f w
structure St_gamma : Prop where
  eqn : IsTotallyComplex k → ∀ φ γ l, TraceMatchesFrobenius (Z.M.Fr k) φ γ → Lists Z k φ l → ∃ N ε, EpsilonFactors₂.HasFunctionalEquation q (lr (inductionToRat γ)) (shifts (∑ w : InfinitePlace k, (l w.embedding).map en)) N ε
  fac : ∀ (Y : Multiset CharacterEntry) s, (∀ x ∈ Y, x.2.re = 0) → letI g := exp (Y.map fun x => (s + x.2) ^ 2).sum
    GaussianGammaProductLeft ℂ Y s = g * ig (shifts Y) s ∧ I ^ (Y.map (·.1.natAbs)).sum * GaussianGammaProductRight ℂ Y s = g * conj (ig (shifts Y) (1 - conj s))
def St_order : Prop := ∀ m (v : Pl k) (t : v.adicCompletion k), t ≠ 0 → ‖t‖ < 1 → ∃ B, ∀ (f : Form k) S o l φ, f.n = m → Growth.Cond f S o l → v ∈ S → InCuspidalClass f φ → HasLevelAlong v (finitePlaceEmbedding v) t φ → o v ≤ B
def St_size : Prop := Growth.ForAllRanksAndPlaceSets k fun m S => ∃ C : ℝ, ∀ (f : Form k) α o l μ N ε, f.n = m → Par f S α → Growth.Cond f S o l → EpsilonFactors₂.HasFunctionalEquation q (lr α) μ N ε →
  N ≤ C * ∏ v ∈ S, q v ^ o v ∧ ∏ v ∈ S, q v ^ o v ≤ C * N
def St_tensor : Prop := ∀ n r γ γ' N N' N'', Z.R k γ → Z.R k γ' → (∀ᶠ v in cofinite, (γ v).card = n ∧ (γ' v).card = r) →
  HasCond k γ N → HasCond k γ' N' → HasCond k (pair γ γ') N'' → N'' ≤ N ^ (2 * r) * N' ^ (2 * n)
def Shallow (T : Finset (Pl ℚ)) (t : ℕ) (Y : RealIsobaricSum ℚ) (γ : Sys ℚ) : Prop := Has Y γ ∧ (∀ p ∉ T, Y.HasIsobaricSatakeParameters p (γ p)) ∧
  ∀ i, 2 ≤ (Y.f i).n ∧ ∀ p ∈ T, ∃ φ, InCuspidalClass (Y.f i) φ ∧ HasLevelAlong p (finitePlaceEmbedding p) (t : p.adicCompletion ℚ) φ
def Ready (r : ℕ) (b : Sys k) : Prop := 2 ≤ r ∧ (∀ S τ, NoTransfers.IsCuspidalSystemOfRank S r τ → Z.R k τ) ∧ Z.R k b ∧ HasTraceNormOne b ∧ ∀ᶠ v in cofinite, (b v).card = r + 1
def St_level [IsTotallyComplex k] : Prop := ∀ (E : Setting k) r b, Ready Z k r b → ∃ M₀ > 0, ∀ M T, M₀ ∣ M → DeepCharacters.IsPlacesOverModulus M T → ∃ j ≥ 2, ∃ ω : Pl ℚ → ℂ,
  ∀ f τ, f.n = r → E.Test f τ → (∃ Y, Shallow T (M ^ j) Y (inductionToRat (pair b τ))) ∧ ∀ p ∉ T, (inductionToRat (pair b τ) p).prod = ω p
def St_deep : Prop := Descent.Core → ∀ M T j χ (D : ℕ) (ω : Pl ℚ → ℂ), DeepCharacters.IsPlacesOverModulus M T → 2 ≤ j → EpsilonFactors₂.IsDeepEvenCharacterNegOne M j χ → ∃ C ≠ (0 : ℂ), ∀ Y γ μ N ε (m : ℤ), Shallow T (M ^ j) Y γ → Y.rank = D →
  (∀ p ∉ T, (γ p).prod = ω p) → EpsilonFactors₂.HasFunctionalEquation q (lr (tw γ (DeepCharacters.dc χ))) μ N ε → μ.sum.re = m → ∃ Λ, ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips Λ ∧
    (Arcs.FarRight fun s => Λ s * ig μ s = PartialEulerProduct₂ T (tw γ (DeepCharacters.dc χ)) s) ∧ ∀ s, Λ s = I ^ m * C * (M : ℂ) ^ (2 * j * D * (1 / 2 - s)) * conj (Λ (1 - conj s))
def St_automorphic : Prop := IsTotallyComplex k → ∀ r b, Ready Z k r b → IsWeaklyAutomorphic b
def St_swap : Prop := AtPrime fun k K _ _ _ _ _ => GoodField K → (Matched k Z.R ∨ ∀ b, Z.R k b → IsWeaklyAutomorphic b) → GoodField k
def St_ranks : Prop := AtPrime fun k K _ _ _ _ _ => GoodField K → ∀ S n (a : Sys k), NoTransfers.IsCuspidalSystemOfRank S n a → Z.R k a ∨ ∃ (m : ℕ) (ρ : Fin m → Sys k),
  (∀ t, Z.R k (ρ t) ∧ HasTraceNormOne (ρ t) ∧ ∀ᶠ v in cofinite, (ρ t v).card = n) ∧ HasMeanInnerProduct (∑ t, tr (ρ t)) (tr a) 1
def St_complex : Prop := AtPrime fun k K _ _ _ _ _ => IsTotallyComplex k → GoodField K → GoodField k
def St_real : Prop := ¬ IsTotallyComplex k → (∀ (E : Type) [Field E] [NumberField E] [Algebra k E], finrank k E = 2 → IsTotallyComplex E → GoodField E) → ∀ b, Z.R k b → IsWeaklyAutomorphic b
def St_down : Prop := Descent.Core → Cyclic.St_cyclic → Down

end GeneralLinearForms.OneLevel
