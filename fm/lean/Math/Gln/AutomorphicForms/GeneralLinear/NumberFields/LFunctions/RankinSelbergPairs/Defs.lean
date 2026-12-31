import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RootExchangeBounds
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.DeepTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN LocalTorusSeries WhittakerFactorsAtPlace₂ FactorsOverPlaces cu IsTrivialAtInfinityAndOn₂ iteratedLocalOperators)
open GeneralLinearForms.Growth.RootExchange₄ (el cl HeisenbergExchange)

def shift (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R := of fun i k => if i.val = k.val + 1 then 1 else 0
def cycle (R : Type) [CommRing R] (n m : ℕ) : Matrix (Fin n) (Fin n) R := of fun i k => if k.val = (i.val + m) % n then 1 else 0
def St_matrices : Prop := ∀ (n m : ℕ) (le : m + 1 ≤ n), ∃ (ξ ξ' : GL (Fin n) ℤ) (h₀ : GL (Fin (m + 1)) ℤ), Uni ξ ∧ Uni ξ' ∧ h₀.val = -(shift ℤ (m + 1) - 1) ^ n ∧
  cycle ℤ n (m + 1) * (up le h₀⁻¹ * ξ).val * (1 + shift ℤ n) ^ (m + 1) = ξ'.val ∧
  (∀ i k : Fin (m + 1), (ξ.val * shift ℤ n * ξ⁻¹.val) (i.castLE le) (k.castLE le) = (shift ℤ (m + 1) - 1) i k + if k.val + 1 = n then h₀.val i 0 else 0) ∧
  (∀ i k : Fin n, k.val + 1 < i.val → (ξ.val * shift ℤ n * ξ⁻¹.val) i k = 0) ∧ sup 0 ξ' - sup 0 ξ + (if m + 1 = n then h₀.val (Fin.last m) 0 else 0) = n * (m + 1)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n m : ℕ}
variable (v) in
structure Place where
  μ : Measure (kv v)
  ψ : AddChar (kv v) ℂ
  δ : (kv v)ˣ
  ϖ : (kv v)ˣ
  self : WeightedShifting.IsSelfDual μ ψ δ
  unif : Unif v ϖ
def Left (ψ : AddChar (kv v) ℂ) (W : GLv v n → ℂ) : Prop := ∀ u g, Uni u → W (u * g) = ψ (sup 0 u) * W g
def Central (ω : (kv v)ˣ →* ℂ) (W : GLv v n → ℂ) : Prop := ∀ z g, W (blockScalarDiagonal n z * g) = ω z * W g
def IsWhittaker (ψ : AddChar (kv v) ℂ) (W : GLv v n → ℂ) : Prop := Left ψ W ∧ ∃ t ≠ 0, IsCongruenceRightInvariant v t W
def translates (W : GLv v n → ℂ) : Set (GLv v n → ℂ) := Set.range fun ν => act ν W
def twist (χ : (kv v)ˣ → ℂ) (W : GLv v n → ℂ) (g : GLv v n) : ℂ := W g * χ (GeneralLinearGroup.det g)
def model (f : Form K) (ψ : AddChar (kv v) ℂ) : Set (GLv v f.n → ℂ) :=
  {W | ∃ (V : Submodule ℂ (G K f.n → ℂ)) (π : Representation ℂ (GLv v f.n) V), IsComponent f π V.subtype ∧ W ∈ whittakerModel π ψ}
def coset (e : (kv v)ˣ) (g : GLv v n) : Set (GLv v n) := {x | ∃ u, Uni u ∧ ∃ k ∈ PrincipalCongruenceSubgroup₉ v n e.val, x = u * g * k}
def torus (n : ℕ) (c : (kv v)ˣ) : GLv v n := dg fun i => c ^ (n - 1 - i.val)
structure IsHowe (ψ : AddChar (kv v) ℂ) (e : (kv v)ˣ) (H : GLv v n → ℂ) : Prop where
  left : Left ψ H
  right g : ∀ k ∈ PrincipalCongruenceSubgroup₉ v n e.val, H (g * k) = ψ (sup 0 k) * H g
  poly (g p : GLv v n) (P : Polynomial ℤ) : P.coeff 0 = 1 → p.val = P.aeval (shift (kv v) n) → H (g * p) = H g

namespace Place
variable (L : Place v)
def Scale (c e : (kv v)ˣ) : Prop := ‖e.val‖ < 1 ∧ ‖c.val‖ * ‖e.val‖ ^ 2 = ‖L.δ.val‖
def Deep (χ : (kv v)ˣ → ℂ) (c e : (kv v)ˣ) : Prop := L.Scale c e ∧ ∀ x : (kv v)ˣ, ‖x.val - 1‖ ≤ ‖e.val‖ → χ x = L.ψ (c * (x.val - 1))
def stable (N : ℕ) (Ω : ℂ) (c : (kv v)ˣ) (s : ℂ) : ℂ := Ω⁻¹ * L.ψ (N * c.val) * (‖c.val‖ : ℂ) ^ (N * (1 / 2 - s))
def Tempered (W : GLv v n → ℂ) : Prop := ∀ σ > (0 : ℝ), ∀ Ω, IsCompact Ω → ∃ C, ∀ l : Fin n → ℤ, ∀ o ∈ Ω,
  ‖W (dg (fun i => L.ϖ ^ l i) * o)‖ ≤ C * q v ^ (σ * ∑ i, |(l i : ℝ)| - twoRhoPairing l / 2)
def Vanishes (d : Datum v n m) : Prop := d.Φ 0 = 0 ∧ hat L.μ L.ψ d.Φ 0 = 0
def Cells : Prop := ∀ m, (∀ (A : GLv v m → ℂ) t l, t ≠ 0 → IsCongruenceRightInvariant v t A → cell L.μ L.ϖ A l = (q v : ℂ) ^ twoRhoPairing l * GammaMultiplicativity.mK v fun κ => A (dg (fun i => L.ϖ ^ l i) * κ)) ∧
  ∀ e : (kv v)ˣ, ‖e.val‖ < 1 → ∃ r > (0 : ℝ), ∀ l l', ∀ o ∈ KO v m,
  cell L.μ L.ϖ ((coset e (dg (fun i => L.ϖ ^ l i) * o)).indicator 1) l' = if l' = l then r * (q v : ℂ) ^ twoRhoPairing l else 0
def Howe : Prop := ∀ n, ∀ t ≠ (0 : kv v), ∃ ε > (0 : ℝ), ∀ c e, L.Scale c e → ‖e.val‖ ≤ ε → ∃ ν, ∀ W : GLv v n → ℂ, Left L.ψ W → IsCongruenceRightInvariant v t W →
  act ν W 1 = W 1 ∧ IsHowe (L.ψ.mulShift c) e fun g => act ν W (torus n c * g * (torus n c)⁻¹)
def Mirabolic : Prop := ∀ n c e (H : GLv v n → ℂ), L.Scale c e → IsHowe (L.ψ.mulShift c) e H →
  (∀ g, (IsUnipotentFromRow (n - 1) g ∨ ∀ i k : Fin n, k.val = 0 → g.val i k = if i = k then 1 else 0) → H g ≠ 0 → g ∈ coset e 1) ∧
  ∀ m < n, ∀ (h : GLv v m) x, ex0 H (block n h x) ≠ 0 → h ∈ coset e 1 ∧ ‖x‖ ≤ ‖e.val‖
def Localised : Prop := ∀ n m (le : m ≤ n) c e (χ ω' : (kv v)ˣ →* ℂ) (H : GLv v n → ℂ) (H' : GLv v m → ℂ), 0 < m → L.Deep χ c e →
  IsHowe (L.ψ.mulShift c) e H → IsHowe (L.ψ.mulShift (-c)) e H' → Central ω' H' → H 1 = 1 → H' 1 = 1 →
  ∃ (ξ : GLv v n) (Φ : (Fin m → kv v) → ℂ), ∃ o ∈ KO v m, ∃ a ≠ (0 : ℂ), let d : Datum v n m := ⟨fun g => H (g * ξ), twist χ H', Φ⟩
    IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧ L.Vanishes d ∧ d.left le = a • (coset e 1).indicator 1 ∧ ∀ h,
      rowIntegral L.μ (sharp m d.W) h * sharp m d.W' h * (if m = n then hat L.μ L.ψ Φ (c.val • lastRow₄ h) else 1) =
        a * (ω' (-1) * χ (-1) ^ m) ^ (n - 1) * L.ψ (n * m * c.val) / (√‖c.val‖ : ℂ) ^ (m * ((n : ℤ) - m - 1).natAbs) * (coset e o).indicator 1 h
def Stable : Prop := ∀ n m (le : m ≤ n) ω ω' (W : GLv v n → ℂ) (W' : GLv v m → ℂ), 0 < m → IsWhittaker L.ψ W → IsWhittaker L.ψ⁻¹ W' → Central ω W → Central ω' W' → W ≠ 0 → W' ≠ 0 →
  ∃ ε > (0 : ℝ), ∀ (χ : (kv v)ˣ →* ℂ) c e, L.Deep χ c e → ‖e.val‖ ≤ ε → ∃ d ∈ rankinSelbergData (translates W) (twist χ '' translates W'), L.Vanishes d ∧ ∃ a ≠ (0 : ℂ), ∃ k : ℤ, ∀ s,
    zeta L.μ L.ϖ n (d.left le) s = a * qs v s ^ k ∧
    zeta L.μ L.ϖ n (d.right L.μ L.ψ) (1 - s) = (ω' (-1) * χ (-1) ^ m) ^ (n - 1) * L.stable (n * m) (ω c ^ m * ω' c ^ n * χ c ^ (n * m)) c s * (a * qs v s ^ k)
def Monomials : Prop := ∀ n m (le : m ≤ n) (W : GLv v n → ℂ) (W' : GLv v m → ℂ) (k : ℤ), 0 < m → IsWhittaker L.ψ W → IsWhittaker L.ψ⁻¹ W' → W ≠ 0 → W' ≠ 0 →
  (∃ d ∈ rankinSelbergData (translates W) (translates W'), ∀ s, zeta L.μ L.ϖ n (d.left le) s = qs v s ^ k) ∧ ∃ d ∈ rankinSelbergData (translates W) (translates W'), ∀ s, zeta L.μ L.ϖ n (d.right L.μ L.ψ) s = qs v s ^ k
def Series : Prop := ∀ n m (le : m ≤ n), 0 < m → (∀ t ≠ (0 : kv v), ∃ B : ℝ, ∀ (W : GLv v n → ℂ) (h : GLv v m) x, Left L.ψ W → IsCongruenceRightInvariant v t W → ex0 W (block n h x) ≠ 0 → ‖x‖ ≤ B) ∧
  ∀ d ∈ (rankinSelbergData {W | IsWhittaker L.ψ W ∧ L.Tempered W} {W | IsWhittaker L.ψ⁻¹ W ∧ L.Tempered W} : Set (Datum v n m)), ∀ A ∈ [d.left le, d.right L.μ L.ψ],
    SmN v A ∧ Converges L.μ L.ϖ n A ∧ ∃ a : ℤ → ℂ, (∀ᶠ k in atBot, a k = 0) ∧ ∀ s : ℂ, 0 < s.re → HasSum (fun k => a k * qs v s ^ k) (zeta L.μ L.ϖ n A s)
def Models : Prop := IsStandard L.μ L.ψ → ∀ (f : Form K), Eigen f → ∀ c : ℤˣ, let ψ := L.ψ.mulShift (c.val : kv v)
  (∃ W ∈ model f ψ, W ≠ 0) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsComponent f π i → whittakerModel π ψ = model f ψ) ∧
  ∀ W ∈ model f ψ, IsWhittaker ψ W ∧ (W ≠ 0 → translates W = model f ψ) ∧ (WPr K → WhittakerExponentBound.T1F K → Main.Unramified K → L.Tempered W)
end Place

def IsCentre (f : Form K) (η : (Ad K)ˣ →* ℂ) : Prop := IsChar η ∧ ∀ z g, f.φ (blockScalarDiagonal f.n z * g) = η z * f.φ g
structure Twists (L : Place v) (D : (Ad K)ˣ) (Y : RealIsobaricSum K) (γ : Sys K) (η : (Ad K)ˣ →* ℂ) (ε : ℝ) (χ : (Ad K)ˣ →* ℂ) (Y' : RealIsobaricSum K) (γ' : Sys K) : Prop where
  one : cu χ v = 1 → lr γ' v = lr γ v ∧ epsilon Y' D v = epsilon Y D v
  deep c e s : L.Deep (cu χ v) c e → ‖e.val‖ ≤ ε →
    epsilon Y' D v s * eulerFactorPolynomial (lr γ' v) (qs v s) = L.stable Y.rank (cu η v c * cu χ v c ^ Y.rank) c s * EpsilonFactors₂.eul' v (lr γ' v) (qs v s)
structure IsFamily (Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n) (φ' : AdelicBoundedContinuous K m) : Prop where
  first : Continuous Φ ∧ ∀ x, IsCuspidalFunction₂ (Φ x)
  second : IsCuspidalFunction₂ φ' ∧ IsSmoothVector₃ φ' ∧ ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ'
  lt : m < n → (∀ x, Φ x = Φ 0) ∧ IsSmoothVector₃ (Φ 0) ∧ ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M (Φ 0)
  eq : m = n → ∀ N, ∃ M C, ∀ x, ‖Φ x‖ ≤ C * ∏ i, gz N M (x i)
def folded (le : m ≤ n) (c : K) (Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n) (φ' : AdelicBoundedContinuous K m) (g : G K m) : ℂ :=
  (if m = n then ∑' ξ : NonzeroVector K m, Φ (ra ξ.1 ᵥ* g.val) (up le g) else co c m (Φ 0) (up le g)) * φ' g
def unfolded (le : m ≤ n) (c : K) (Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n) (φ' : AdelicBoundedContinuous K m) (s : ℂ) (g : G K m) : ℂ :=
  co c 0 (Φ (lastRow₄ g)) (up le g) * co (-c) 0 φ' g * exp ((s - (n - m) / 2) * lnd g)
def partialL (S : Finset (Pl K)) (γ : Sys K) (s : ℂ) : ℂ := ∏' u : {u // u ∉ S}, (eulerFactorPolynomial (γ u) (qs u.1 s))⁻¹
def finitePart (S : Finset (Pl K)) (Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ) (x : Fin m → Ad K) : ℂ := if ∀ u ∉ S, ‖pv u ∘ x‖ ≤ 1 then ∏ u ∈ S, Φ u (pv u ∘ x) else 0
def dualMean (m : ℕ) (w : GL (Fin n) K) (φ : G K n → ℂ) (g : G K n) : ℂ := co (-1) m (fun x => φ (transposeInverse₃ x * rat w)) (rat w * transposeInverse₃ g * rat w)

variable (K)
def St_cells : Prop := ∀ (v : Pl K) (L : Place v), L.Cells
def St_howe : Prop := ∀ (v : Pl K) (L : Place v), L.Howe
def St_mirabolic : Prop := ∀ (v : Pl K) (L : Place v), L.Mirabolic
def St_localised : Prop := ∀ (v : Pl K) (L : Place v), L.Localised
def St_stable : Prop := ∀ (v : Pl K) (L : Place v), L.Stable
def St_monomials : Prop := ∀ (v : Pl K) (L : Place v), L.Monomials
def St_series : Prop := ∀ (v : Pl K) (L : Place v), L.Series
def St_models : Prop := ∀ (v : Pl K) (L : Place v), L.Models
def Standard (P : (∀ u : Pl K, Place u) → Prop) : Prop := ∀ L : ∀ u : Pl K, Place u, (∀ u, IsStandard (L u).μ (L u).ψ) → P L
def St_twists : Prop := Standard K fun L => (∀ (f : Form K) η φ u z g, IsCentre f η → InCuspidalClass f φ → φ (g * finitePlaceEmbedding u (blockScalarDiagonal f.n z)) = cu η u z * φ g) ∧
  (EpsilonFactors K → ∀ D f f' ω ω' Y, IsDif D → Eigen f → Eigen f' → IsCentre f ω → IsCentre f' ω' → Has Y (product f f') → ∃ ε : Pl K → ℝ, (∀ u, 0 < ε u) ∧ ∀ χ, IsChar χ →
    ∃ Y' γ', Has Y' γ' ∧ Y'.rank = f.n * f'.n ∧ (∀ u a e, Y.HasIsobaricSatakeParameters u a → IsUnramifiedWithValueAt χ u e → Y'.HasIsobaricSatakeParameters u (a.map (· * e))) ∧ ∀ u, Twists (L u) D Y (product f f') (ω ^ f'.n * ω' ^ f.n) (ε u) χ Y' γ')
def St_chevalley : Prop := ∃ M > 0, ∀ (v : Pl K), ∀ N > 0, ∃ T : Finset (Pl K), v ∉ T ∧ ∀ x : K, ConverseTheoremPreliminaries.SU ∅ x → (∀ u ∈ T, u.valuation K (x - 1) < 1) → ∃ z : K, z ^ N = x ^ M
def St_characters : Prop := ∀ (v : Pl K) (L : Place v), ∀ ε > (0 : ℝ), ∃ c e, ‖e.val‖ ≤ ε ∧
  (∃ θ, IsChar θ ∧ L.Deep (cu θ v) c e ∧ ∀ u ≠ v, ∃ z, IsUnramifiedWithValueAt θ u z) ∧ ∃ θ, IsChar θ ∧ L.Deep (cu θ v) c e ∧ IsTrivialAtInfinityAndOn₂ ∅ θ ∧ ∀ᶠ u in cofinite, ∃ z, IsUnramifiedWithValueAt θ u z
def St_unfold : Prop := ∀ n m (le : m ≤ n) (Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n) φ', 0 < m → IsFamily Φ φ' →
  (∀ (c : ℤˣ) (s : ℂ), n + 1 ≤ s.re → Integrable (unfolded le (c.val : K) Φ φ' s) (qm K m 0)) ∧ ∀ Ψ ψ', IsFamily Ψ ψ' →
    (∀ g, folded le 1 Φ φ' g = exp ((n - m - 1 : ℂ) * lnd g) * folded le (-1) Ψ ψ' (transposeInverse₃ g)) → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, n + 1 ≤ s.re →
      Z s = ∫ g, unfolded le 1 Φ φ' s g ∂qm K m 0 ∧ Z (1 - s) = ∫ g, unfolded le (-1) Ψ ψ' s g ∂qm K m 0
def St_euler : Prop := ∀ n m (le : m ≤ n) (Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n) φ' (S : Finset (Pl K)) (a b : Sys K) (c : ℤˣ) (s : ℂ), 0 < m → IsFamily Φ φ' → IsUnramifiedCharacterOff (1 : K) S → n + 1 ≤ s.re →
  (∀ u ∉ S, (∀ x, Sat u (Φ x) (a u)) ∧ Sat u φ' (b u) ∧ (∀ z ∈ a u + b u, ‖z‖ = 1) ∧ (m = n → ∀ x, Φ x = if ‖pv u ∘ x‖ ≤ 1 then Φ (x - ev u ∘ pv u ∘ x) else 0)) →
  ∫ g, unfolded le (c.val : K) Φ φ' s g ∂qm K m 0 = partialL S (fun u => ten (a u) (b u)) s * ∫ g in {g | ∀ u ∉ S, NK u g}, unfolded le (c.val : K) Φ φ' s g ∂qm K m 0
def St_poisson : Prop := Standard K fun L => ∀ n (S : Finset (Pl K)) (V : Submodule ℂ (AdelicBoundedContinuous K n)) (F : (Fin n → EE K) → AdelicBoundedContinuous K n), IsUnramifiedCharacterOff (1 : K) S → IsClosed (V : Set (AdelicBoundedContinuous K n)) →
  (∀ x, F x ∈ V) → ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → ∃ F' : (Fin n → EE K) → AdelicBoundedContinuous K n, Continuous F' ∧ (∀ y, F' y ∈ V) ∧ (∀ N : ℕ, ∃ C, ∀ y, (1 + ‖y‖) ^ N * ‖F' y‖ ≤ C) ∧
    ∀ Φ (l : AdelicBoundedContinuous K n →L[ℂ] ℂ) (g : G K n), (∀ u ∈ S, IsLocallyConstant (Φ u) ∧ HasCompactSupport (Φ u)) →
      ∑' ξ : Fin n → K, finitePart S Φ (ra ξ ᵥ* g.val) * l (F (pinf ∘ (ra ξ ᵥ* g.val))) =
        Real.exp (-lnd g) * ∑' ξ : Fin n → K, finitePart S (fun u => hat (L u).μ (L u).ψ (Φ u)) (g.inv *ᵥ ra ξ) * l (F' (pinf ∘ (g.inv *ᵥ ra ξ)))
def St_patterns : Prop := ∀ n m (w : GL (Fin (n + 1)) K), 0 < m → m ≤ n → w.val = partialLongWeylElement K _ m → ∃ A B : ℕ → AdelicBoundedContinuous K (n + 1) →L[ℂ] AdelicBoundedContinuous K (n + 1), (∀ j ∈ Set.Ico m n, HeisenbergExchange m j (B j)) ∧
  ∀ (φ : AdelicBoundedContinuous K (n + 1)) g, IsInvariantRationalUnipotentFromRow (n + 1) φ → A m φ g = co 1 m φ g ∧ A n φ g = dualMean m w φ g ∧ ∀ j ∈ Set.Ico m n,
    A j φ g = avg (fun z : Fin m → Ad K => B j φ (el (cl (j + 1) z) * g)) ∧ A (j + 1) φ g = avg fun x : Fin m → Ad K => B j φ (el (Growth.RootExchange₄.rw j x) * g)
def St_vector : Prop := ∀ n m j V (φ : AdelicBoundedContinuous K (n + 1)), m ≤ j → j < n → Growth.Spc V → φ ∈ V → IsSmoothVector₃ φ → ∃ φ₁ ∈ V, IsSmoothVector₃ φ₁ ∧ ∀ l : AdelicBoundedContinuous K (n + 1) →L[ℂ] ℂ,
  (∀ x z : Fin m → EE K, ee (x ⬝ᵥ z) * l (RightTranslationOperator₂ (jE (el (cl (j + 1) z) * el (Growth.RootExchange₄.rw j x))) φ) = l (RightTranslationOperator₂ (jE (el (cl (j + 1) z))) φ)) →
  Integrable (fun z : Fin m → EE K => l (RightTranslationOperator₂ (jE (el (cl (j + 1) z))) φ)) ∧ ∫ z : Fin m → EE K, l (RightTranslationOperator₂ (jE (el (cl (j + 1) z))) φ) = l φ₁
def St_exchange : Prop := Standard K fun L => ∀ n m (lt : m < n) (w : GL (Fin n) K) (S : Finset (Pl K)) M V (φ : AdelicBoundedContinuous K n), 0 < m → w.val = partialLongWeylElement K _ m → IsUnramifiedCharacterOff (1 : K) S → IsModulus₂ S M →
  Growth.Spc V → (∀ ψ ∈ V, Lev Set.univ M ψ) → φ ∈ V → IsSmoothVector₃ φ → ∃ φ₁ ∈ V, IsSmoothVector₃ φ₁ ∧ ∀ ν, ∃ ν₁,
    (∀ u ∈ S, ∀ W h, Left (L u).ψ W → IsCongruenceRightInvariant u (pv u M.val) W → sharp m (act (ν₁ u) W) (up lt.le h) = rowIntegral (L u).μ (sharp m (act (ν u) W)) h) ∧
    ∀ h, co 1 m (iteratedLocalOperators S ν φ) (up lt.le h) = exp ((n - m - 1 : ℂ) * lnd h) * dualMean m w (iteratedLocalOperators S ν₁ φ₁) (up lt.le h)
def FactorisedWhittakerSpace : Prop := Standard K fun L => ∀ (f : Form K) S a (c : ℤˣ), Par f S a → IsUnramifiedCharacterOff (1 : K) S → ∃ η M W, ∃ V : Submodule ℂ (AdelicBoundedContinuous K f.n), IsChar η ∧ IsModulus₂ S M ∧ Growth.Spc V ∧
  (∀ u ∈ S, W u ∈ model f ((L u).ψ.mulShift (c.val : kv u)) ∧ W u 1 = 1 ∧ IsCongruenceRightInvariant u (pv u M.val) (W u)) ∧ (∃ φ ∈ V, IsSmoothVector₃ φ ∧ co (c.val : K) 0 φ 1 = 1) ∧
  ∀ φ ∈ V, In η S a φ ∧ Lev Set.univ M φ ∧ ∃ κ, FactorsOverPlaces S (co (c.val : K) 0 φ) W κ
def St_global : Prop := Main.Unramified K → Standard K fun L => ∀ (f f' : Form K) (le : f'.n ≤ f.n) S a b χ, Par f S a → Par f' S b → IsUnramifiedCharacterOff (1 : K) S → IsChar χ → (∀ u ∉ S, ∃ z, IsUnramifiedWithValueAt χ u z) →
  ∃ A B : ℂ → ℂ, A (f.n + 1) ≠ 0 ∧ ∀ θ (z : Pl K → ℂ) (d : ∀ u : Pl K, Datum u f.n f'.n), IsChar θ → IsTrivialAtInfinityAndOn₂ ∅ θ → (∀ u ∉ S, IsUnramifiedWithValueAt (χ * θ) u (z u)) →
    (∀ u ∈ S, d u ∈ rankinSelbergData (model f (L u).ψ) (twist (cu (χ * θ) u) '' model f' (L u).ψ⁻¹)) → (∃ u ∈ S, (L u).Vanishes (d u)) → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, f.n + 1 ≤ s.re →
      Z s = A s * partialL S (fun u => (ten (a u) (b u)).map (· * z u)) s * ∏ u ∈ S, zeta (L u).μ (L u).ϖ f.n ((d u).left le) s ∧
      Z (1 - s) = B s * partialL S (fun u => (ten (a u) (b u)).map fun x => conj (x * z u)) s * ∏ u ∈ S, zeta (L u).μ (L u).ϖ f.n ((d u).right (L u).μ (L u).ψ) s
def Premises : Prop := WPr K ∧ WhittakerExponentBound.T1F K ∧ Main.Everywhere K ∧ EpsilonFactors₂.All K ∧ EpsilonFactors₂.Product K ∧ EpsilonFactors K
def St_equation : Prop := Premises K → ∀ (v : Pl K) (L : Place v) (f f' : Form K) (le : f'.n ≤ f.n) ω' Y D, IsStandard L.μ L.ψ → Eigen f → Eigen f' → IsCentre f' ω' → Has Y (product f f') → IsDif D →
  ∀ d ∈ rankinSelbergData (model f L.ψ) (model f' L.ψ⁻¹), ∀ s : ℂ, 0 < s.re → s.re < 1 → EpsilonFactors₂.eul' v (lr (product f f') v) (qs v s) * zeta L.μ L.ϖ f.n (d.right L.μ L.ψ) (1 - s) =
    cu ω' v (-1) ^ (f.n - 1) * epsilon Y D v s * eulerFactorPolynomial (lr (product f f') v) (qs v s) * zeta L.μ L.ϖ f.n (d.left le) s
def St_factors : Prop := Premises K → Factors K
def Degrees : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → Deg t v
def St_degrees : Prop := Degrees K
def St_locality : Prop := Premises K → Degrees K → ∀ R : Family, IsRec R → LiftsRec K R → Locality K R

end GeneralLinearForms.Pairs
