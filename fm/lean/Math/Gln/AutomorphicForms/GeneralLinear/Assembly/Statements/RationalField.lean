import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.RationalField
import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement
import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

def ToE : Prop := ∀ (f : Form ℚ) S a, Par f S a → ∃ E : Eigenform f.n, ∀ v ∉ S, E.params v = a v
def OfE : Prop := ∀ n ≥ 1, ∀ E : Eigenform n, ∃ f : Form ℚ, Par f E.S E.params
def EigenformOfFormStatement : Prop := ToE
def St_den : Prop := ∀ (S : Finset (Pl ℚ)) (H : Subgroup (Ad ℚ)ˣ), IsClosed (H : Set (Ad ℚ)ˣ) → (∀ x : ℚˣ, Units.map (algebraMap ℚ (Ad ℚ)).toMonoidHom x ∈ H) →
  (∀ v ∉ S, ∀ t : (v.adicCompletion ℚ)ˣ, GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G ℚ 1) ∈ H) → H = ⊤
def Central : Prop := ∀ n ≥ 1, ∀ (E : Eigenform n) (z : (Ad ℚ)ˣ), ∃ c : ℂ, ∀ g, E.φ (blockScalarDiagonal n z * g) = c * E.φ g
def St_cen : Prop := St_den → Central
def CuspConstantTermsVanish : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (φ : G ℚ n → ℂ), IsCusp φ → IsCuspidalFunction₂ φ
def FormOfEigenformImplication : Prop := Central → CuspConstantTermsVanish → OfE

def WeakProductsOverRat : Prop := Frame → ToE → OfE → WPr ℚ
def St_uni : Prop := ∀ (d : ℕ) (U : unitaryGroup (Fin d) ℂ), ∀ z ∈ U.val.charpoly.roots, ‖z‖ = 1
def Half (μ : Multiset ℂ) : Prop := ∀ m ∈ μ, ∃ j : ℕ, 2 * m.re = j
def Completed (a : Sys ℚ) : Prop := ∃ (β : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ), (∀ p, ∀ z ∈ β p, ‖z‖ = 1) ∧ Half μ ∧ Nonempty (Completion β μ) ∧
  ∀ᶠ p : Nat.Primes in cofinite, ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → β p = a v
def RepresentedSystemCompletion : Prop := St_uni → ∀ (F : Frame) (a : Sys ℚ), Represents F.IsFrob a → Completed a

def fac (e : Multiset (Nat.Primes × ℂ)) (s : ℂ) : ℂ := (e.map fun x => 1 - x.2 * ((x.1 : ℕ) : ℂ) ^ (-s)).prod
def st (F : ℂ → ℂ) (s : ℂ) : ℂ := conj (F (conj s))
def Eqn (μ : Multiset ℂ) (H : ℂ → ℂ) : Prop := ∃ (N D : Multiset (Nat.Primes × ℂ)) (T : Multiset ℝ) (Q : ℝ) (η : ℂ) (Ξ : ℂ → ℂ), (∀ x ∈ N + D, ‖x.2‖ ≤ 1) ∧ 0 < Q ∧
  Differentiable ℂ Ξ ∧ (∀ s, Ξ s = 0 → s.re = 1 / 2) ∧ (∀ s, Ξ s = η * st Ξ (1 - s)) ∧ ∀ s : ℂ, 1 < s.re →
    Ξ s * fac D s = (T.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod * (Q : ℂ) ^ s * (μ.map fun m => Gammaℝ (s + m)).prod * fac N s * H s
def PrimeEulerProductEquation (β : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) : Prop := ∃ H, Eqn μ H ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => ((β p).map fun x => (1 - x * ((p : ℕ) : ℂ) ^ (-s))⁻¹).prod) (H s)
def PartialEulerProductEquation (S : Finset (Pl ℚ)) (a : Sys ℚ) : Prop := ∃ μ H, Half μ ∧ Eqn μ H ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) (H s)
def CompletionEulerProductEquation : Prop := ∀ β μ, Nonempty (Completion β μ) → PrimeEulerProductEquation β μ
def St_move : Prop := ∀ β β' μ, (∀ p, ∀ z ∈ β p + β' p, ‖z‖ ≤ 1) → (∀ᶠ p in cofinite, β p = β' p) → PrimeEulerProductEquation β μ → PrimeEulerProductEquation β' μ
def St_off : Prop := CompletionEulerProductEquation → St_move → ∀ (S : Finset (Pl ℚ)) (a : Sys ℚ), Completed a → (∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1) → PartialEulerProductEquation S a
def Good : Prop := (∀ n, TemperedAlmostEverywhereInRank ℚ n) ∧ ∀ (f : Form ℚ) S a, Par f S a → (∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1) → PartialEulerProductEquation S a

def St_nz : Prop := ∀ (μ : Multiset ℂ) (L H : ℂ → ℂ) (u : ℝ), Half μ → Eqn μ L → DifferentiableOn ℂ H {s | 0 < s.re} → (∀ s : ℂ, 2 < s.re → L s = H s / (s - 1 - u * I)) →
  ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → H s ≠ 0
def St_t1 : Prop := St_nz → Good → WhittakerExponentBound.T1F ℚ

structure Step (A B N D R H : ℂ → ℂ) : Prop where
  ent : Differentiable ℂ A ∧ Differentiable ℂ B ∧ Differentiable ℂ N ∧ Differentiable ℂ D ∧ Differentiable ℂ R
  sym : (∃ η, ∀ s, A s = η * st A (1 - s)) ∧ ∀ s, B s = st B (1 - s)
  ne : ∀ s : ℂ, 1 < s.re → A s ≠ 0 ∧ B s ≠ 0 ∧ H s ≠ 0
  two : ∀ s : ℂ, 1 < s.re → A (s + 2) * D (s + 2) * (B s * N s * H s) = R s * (A s * D s) * (B (s + 2) * N (s + 2) * H (s + 2))
def St_step : Prop := ∀ μ H, Half μ → Eqn μ H → ∃ (A B : ℂ → ℂ) (N D : Multiset (Nat.Primes × ℂ)) (c : ℂ), Step A B (fac N) (fac D) (fun s => c * (μ.map (s + ·)).prod) H
def St_cmp : Prop := ∀ (A B N D R H : ℂ → ℂ) (m : Multiset ℂ), Step A B N D R H → CayleyRelation.CayleyShiftRelation H (st H) m → ∃ C : ℂ, ∀ s,
  (m.map fun z => (s - 1 + z) * (s - 2 + z)).prod * (N (s - 2) * D s * st N (1 - s) * st D (3 - s)) = C * (R (s - 2) * st R (1 - s)) * (N s * D (s - 2) * st N (3 - s) * st D (1 - s))
def Fast (g : ℝ → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ ∀ j : ℕ, Tendsto (fun x : ℝ => (x : ℂ) ^ j * (g x - c)) atTop (𝓝 0)
def St_fast : Prop := (∀ g h, Fast g → Fast h → Fast (fun x => g x * h x) ∧ Fast fun x => g x / h x) ∧
  ∀ e, Fast (fun x => fac e x) ∧ Fast (fun x => fac e (x - 2)) ∧ Fast fun x => st (fac e) (1 - x) / st (fac e) (3 - x)
def St_poly : Prop := ∀ (g : ℝ → ℂ) (r r' : Multiset ℂ) (C : ℂ), Fast g →
  (∀ᶠ x : ℝ in atTop, (r.map fun z : ℂ => x - z).prod * g x = C * (r'.map fun z : ℂ => x - z).prod) → r = r'
def Exps : Prop := ∀ μ H m, Half μ → Eqn μ H → CayleyRelation.CayleyShiftRelation H (st H) m → ∀ z ∈ m, ∃ j : ℤ, 2 * z.re = j
def St_exps : Prop := St_step → St_cmp → St_fast → St_poly → Exps
def InfinitePlaceStep : Prop := Exps → Good → HalfIntegralAtInfinity ℚ

def St_end : Prop := (∀ n, TemperedAlmostEverywhereInRank ℚ n) → WPr ℚ → WhittakerExponentBound.T1F ℚ → HalfIntegralAtInfinity ℚ → Main.Laplace ∧ Main.Everywhere ℚ ∧ Main.SelbergClass ℚ ℚ

end GeneralLinearForms.LanglandsGroupStatements
