import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GeometricSection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.FourierCoefficients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.UltrametricLemma
noncomputable section
open Classical Matrix Filter Finset
namespace PadicSections.G.PointAndCuspSections
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
section A
variable {F : Type} [CommRing F]
def CoefficientFunctional (w : ℕ → ℕ → F) (P : MvPolynomial (Fin 2) F) : F := ∑ d ∈ P.support, P.coeff d * w (d 0) (d 1)
def NewtonProductPolynomial (F : Type) [CommRing F] (i : ℕ) (j : Fin 2) : Polynomial (MvPolynomial (Fin 2) F) :=
  ∏ s ∈ range i, (Polynomial.C (MvPolynomial.X j) - (1 + Polynomial.X) ^ s)
def ForwardDifferencesDivisible (l : ℕ) (x : F) (k : ℕ) (φ : ℕ → F) : Prop := ∀ i n, x ^ (k + i * l) ∣ (fwdDiff 1)^[i] φ n
def gl (l : ℕ) (T : F) : F := ∑ i ∈ Ico 1 l, (i : F) ^ (l - 2) * T ^ i
def pr (b : ℕ → F) (N : ℕ) (b' : ℕ → F) (n : ℕ) : F := (∏ ν ∈ range n, b ν) * ∏ ν ∈ Ico n N, b' ν
end A
def E1 : Prop := ∀ (l : ℕ) (F : Type) [CommRing F] (x : F) (k k' : ℕ) (φ ψ : ℕ → F), ForwardDifferencesDivisible l x k φ →
  (ForwardDifferencesDivisible l x k' ψ → ForwardDifferencesDivisible l x (k + k') (φ * ψ) ∧ ForwardDifferencesDivisible l x (min k k') (φ - ψ)) ∧ ForwardDifferencesDivisible l x (k + l) (fwdDiff 1 φ) ∧
  ForwardDifferencesDivisible l x k (fun n => φ (n + 1)) ∧ ∀ z t t' : F, x ^ (l + k') ∣ z - 1 → x ^ k' ∣ t - t' → ForwardDifferencesDivisible l x k' fun n => t * z ^ n - t'
def E2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [CommRing F] (x T t z : F), l ≠ 2 → (l : F) = 0 → x ^ l ∣ t - 1 → x ^ l ∣ z - 1 →
  ForwardDifferencesDivisible (l - 1) x l fun n => (∏ c ∈ range l, (T - t * z ^ n * (1 + x) ^ c)) - (T - 1) ^ l - x ^ (l - 1) * gl l T
def E3 : Prop := ∀ (s N n : ℕ) (F : Type) [CommRing F] (x A A' G G' ρ : F) (b b' : ℕ → F) (L : List F) (M : ℕ), 1 ≤ s →
  ForwardDifferencesDivisible s x (s + 1) (fun ν => b ν - A - x ^ s * G) → ForwardDifferencesDivisible s x (s + 1) (fun ν => b' ν - A' - x ^ s * G') → A = ρ * A' →
  n + L.length + M ≤ N → x ^ (s * M + 1) ∣
    ((L.map fun r => Polynomial.X - Polynomial.C r).prod * (Polynomial.X - Polynomial.C ρ) ^ M).sum (fun i c => c * pr b N b' (n + i)) -
    x ^ (s * M) * A ^ n * A' ^ (N - (n + L.length + M)) * (L.map fun r => A - r * A').prod * (G - ρ * G') ^ M
def E4 : Prop := ∀ (F J : Type) [Field F] [Fintype J] (Q t : ℕ) (H : Polynomial F) (a z : J → F) (a' : F), Function.Injective z →
  (∀ k, z k ≠ 0) → H ≠ 0 → H.natTrailingDegree + t = Q → Fintype.card J ≤ t →
  (∀ e ≤ t, ∑ i ∈ range (Q - e + 1), H.coeff i * ∑ k, a k * z k ^ (i + e) + H.coeff (Q - e) * a' = 0) → a = 0 ∧ a' = 0
def CharPFunctionalLemma : Prop := ∀ (l Q r : ℕ) [Fact l.Prime] (F J : Type) [Field F] [CharP F l] [Fintype J] (w : ℕ → ℕ → F) (B : Set J) (a u v : J → F),
  l ≠ 2 → l ∣ Q → l ∣ r → 2 * (Fintype.card J + l) ≤ r → l * (Fintype.card J + 3) * (2 * r + 2) ≤ Q →
  (∀ k, u k ≠ 0 ∧ v k ≠ 0 ∧ u k ≠ v k) → (∀ k k', k ∉ B → k' ∉ B → u k = u k' → v k = v k' → k = k') →
  (∀ k ∈ B, ∀ k' ∈ B, u k * v k' = u k' * v k → k = k') →
  (∀ x < Q, ∀ y < Q, x + y ≤ Q → w x y =
    ∑ k, a k * if k ∈ B then (if x + y = Q then u k ^ x * v k ^ y else 0) else (1 + u k) ^ x * (1 + v k) ^ y) →
  (∀ i < Q, ∀ j < Q, ∀ k, (k = 0 ∧ Q < i + j) ∨ (k ≤ 3 * r ∧ Q + r ≤ i + j) → CoefficientFunctional w ((NewtonProductPolynomial F i 0 * NewtonProductPolynomial F j 1).coeff k) = 0) → a = 0
section N
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
def NodeCoefficientFunctional (E : CyclotomicNodeFunctions.Cy l C) (a : ℕ) (Φ : CyclotomicNodeFunctions.Fn C) (P : CyclotomicNodeFunctions.BivariatePolynomial C) : C := CoefficientFunctional (fun x y => Φ (E.nd a x y)) P
def NewtonCoefficientsBeyondLine (E : CyclotomicNodeFunctions.Cy l C) : Prop := ∀ κ : ℕ, ∃ r₀, ∀ Φ, CyclotomicNodeFunctions.Ord l 1 Φ → (∀ T, CyclotomicNodeFunctions.IsPrimePowerTorsionFamily l T → ‖Φ T‖ ≤ 1) → ∀ a i j,
  (l ^ a < i + j → ‖NodeCoefficientFunctional E a Φ (E.N a i 0 * E.N a j 1)‖ < 1) ∧
  ∀ r ≥ r₀, l ^ a + r ≤ i + j → ‖NodeCoefficientFunctional E a Φ (E.N a i 0 * E.N a j 1)‖ ≤ ‖E.ε a - 1‖ ^ (κ * r)
def NewtonBasisFactorBound (E : CyclotomicNodeFunctions.Cy l C) : Prop := ∀ a I i (j : Fin 2), CyclotomicNodeFunctions.HasCoeffNormBound₂
  (E.N (a + 1) (I * l ^ a + i) j - (MvPolynomial.X j ^ l ^ a - 1) ^ I * E.N (a + 1) i j) (CyclotomicNodeFunctions.lp l (1 / l))
variable (E : PruferCharEmbedding l)
def HasOrderLtOne {r : ℕ} (f : PruferNode l r → ℂ_[l]) : Prop := ∃ h < (1 : ℝ), HasGrowthOrder E h f
def IsInvariantDerivativeAt (f : PruferGroup l → ℂ_[l]) (y : PruferGroup l) (z : ℂ_[l]) : Prop :=
  ∃ g : PruferGroup l → ℂ_[l], HasOrderLtOne E (fun x : PruferNode l 1 => g (x 0)) ∧ (∀ x, f x - f y = S E (x - y) * g x) ∧ g y = z
def O1 (h : ℝ) (f : PruferGroup l → ℂ_[l]) : Prop := HasGrowthOrder E h fun x : PruferNode l 1 => f (x 0)
abbrev lp := CyclotomicNodeFunctions.lp
def la (l : ℕ) : ℝ := 1 / ((l : ℝ) - 1)
def InUpperCell (d : ℕ) (x : PruferNode l 2) : Prop := 1 < sm x ∧ ⌊l * fr (x 0)⌋ + d + 1 = l ∧ ⌊l * fr (x 1)⌋ = d
def IsPowerFunction (o : Prop) (t : Fin 2 → ℂ_[l]) (f : PruferNode l 2 → ℂ_[l]) : Prop :=
  ∃ β, Rts t β ∧ ∀ x, f x = if o ∧ sm x ≠ 1 then 0 else β x
end N
def SubunitOrderDivision : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (h : ℝ) (f : PruferGroup l → ℂ_[l]) (y : PruferGroup l), h < 1 → O1 E h f →
  (f y = 0 → ∃ g, O1 E h g ∧ ∀ x, f x = S E (x - y) * g x) ∧ ((∀ x ≠ y, f x = 0) → f = 0)
def OrderProductStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (h h' : ℝ) (f g : PruferGroup l → ℂ_[l]) (y : PruferGroup l), 0 ≤ h → 0 ≤ h' → h + h' < 1 →
  O1 E h f → O1 E h' g → (∃! z, IsInvariantDerivativeAt E f y z) ∧ ∀ z w, IsInvariantDerivativeAt E f y z → IsInvariantDerivativeAt E g y w → IsInvariantDerivativeAt E (f - g) y (z - w) ∧
    IsInvariantDerivativeAt E (f * g) y (z * g y + f y * w) ∧ IsInvariantDerivativeAt E (fun x => f (-x)) (-y) (-z) ∧
    (∀ σ, Iso σ → IsInvariantDerivativeAt E (fun x => σ (f x)) y (chi σ * σ z)) ∧
    (∀ K, Bd E K (fun x : PruferNode l 1 => f (x 0)) → ‖z‖ ≤ K) ∧ ∀ y', IsInvariantDerivativeAt E (fun x => f (x + y')) (y - y') z
def InvariantDerivativeBound : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (h K : ℝ) (f : PruferGroup l → ℂ_[l]) (y u : PruferGroup l) z, h < 1 → O1 E h f →
  (∀ x, ‖f x‖ ≤ K) → IsInvariantDerivativeAt E f y z → ‖z‖ ≤ K * lp l (-la l) ∧ (1 ≤ a → addOrderOf u = l ^ a →
    (h * l ^ a < 2 → ‖S E u * z - (f (y + u) - f y)‖ ≤ K * lp l (1 / l ^ a)) ∧ (h * l ^ a < 1 → ‖S E u * z‖ ≤ K * lp l (1 / l ^ a)))
def InvariantDerivativeProduct : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (h h' : ℝ) (f g f' g' : PruferGroup l → ℂ_[l]), h < 1 → h' < 1 → h + h' ≤ 1 →
  O1 E h f → O1 E h' g → f * g = 0 → (∀ y, IsInvariantDerivativeAt E f y (f' y) ∧ IsInvariantDerivativeAt E g y (g' y)) → O1 E 0 (f' * g + f * g')
def TrivialModuleSmallValuesStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (V : PruferNode l 2 → ℂ_[l]) (K : ℝ), HasGrowthOrder E 1 V →
  (∀ x, (sm x ≤ 1 → ‖V x‖ ≤ K) ∧ ∀ σ, IsIsometryFixingField k σ → ‖σ (V x) - V x‖ ≤ K) → ∀ x, ‖V x‖ ≤ K
def UniformRadiusBoundStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ), ρ < 1 → ∃ ρ' < (1 : ℝ), (∀ c ∈ k.1, ‖c‖ < 1 → ‖c‖ ≤ ρ') ∧
  ∀ w : ℂ_[l], ‖w‖ ≤ 1 → (∀ σ, IsIsometryFixingField k σ → ‖σ w - w‖ ≤ ρ) → ∃ c ∈ k.1, ‖w - c‖ ≤ ρ'
def CountableFamilyLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (J : Type) [Countable J] (z : ℕ → J → ℂ_[l]),
  (∀ j, (∃ K, ∀ n, ‖z n j‖ ≤ K) ∧ ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ σ, IsIsometryFixingField k σ → ‖σ (z n j - z N j) - (z n j - z N j)‖ ≤ ε) →
  ∃ (φ : ℕ → ℕ) (w : J → ℂ_[l]), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (nhds w)
def LoopWithErrorTerm : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (V : PruferNode l 2 → ℂ_[l]) (q : Au l → PruferNode l 2 → ℂ_[l]) (K K₀ : ℝ), IsOrderOneVanishingOnSimplex E V → 0 < K →
  (∀ σ, IsIsometryFixingField k σ → Bd E K₀ (q σ) ∧ ∀ x, 1 < sm x →
    ‖chi σ * σ (V x) - V x - q σ x‖ ≤ K * if 1 ≤ sm (l • -x) then lp l (1 / (2 * l)) else 1) →
  ∃ β, HasGrowthOrder E 0 β ∧ β 0 = 0 ∧ ∀ x, (1 < sm x → ‖V x - β x‖ ≤ K) ∧
    ∀ σ, IsIsometryFixingField k σ → ‖chi σ * σ (β x) - β x - q σ x‖ ≤ K * lp l (1 / (2 * l))
def O5 : Prop := ∀ (l d : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (J : Type) [Fintype J] (Φ : PruferNode l 2 → ℂ_[l]) (ρ : ℝ) (B : Set J)
    (a : J → ℂ_[l]) (t u : J → Fin 2 → ℂ_[l]) (f : J → PruferNode l 2 → ℂ_[l]), l ≠ 2 → d < l → ρ < 1 → HasGrowthOrder E 1 Φ →
  (∀ j, ‖a j‖ ≤ 1 ∧ IsPowerFunction (j ∈ B) (t j) (f j) ∧ u j = (if j ∈ B then t j else t j - 1) ∧ (∀ i, ‖u j i‖ = 1) ∧ ‖u j 0 - u j 1‖ = 1) →
  (∀ j j', j ∉ B → j' ∉ B → ‖t j - t j'‖ < 1 → j = j') → (∀ j ∈ B, ∀ j' ∈ B, ‖t j 0 * t j' 1 - t j' 0 * t j 1‖ < 1 → j = j') →
  (∀ x, ‖Φ x‖ ≤ 1 ∧ (sm x ≤ 1 → Φ x = ∑ j, a j * f j x) ∧ (sm x ≤ 1 ∨ InUpperCell d x → ∀ σ, IsIsometryFixingField k σ → ‖σ (Φ x) - Φ x‖ ≤ ρ)) →
  ∀ j, ‖a j‖ < 1
def O6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (A B : ℤ_[l]) (ρ : ℝ) (f ν u N : PruferGroup l → ℂ_[l]), l ≠ 2 → ρ < 1 →
  (∀ θ ≠ 0, ‖ν θ‖ = 1 ∧ ‖u θ‖ = 1 ∧ ‖f θ‖ ≤ l ∧ ‖N θ - zc A * ν θ * f θ - zc B * u θ / S E θ‖ ≤ 1 ∧
    (∀ a : ℕ, 1 ≤ fr θ * l ^ a → fr θ * l ^ a < 2 → ‖f θ‖ = lp l (-CyclotomicNodeFunctions.pp l a)) ∧
    ∀ σ, IsIsometryFixingField k σ → ‖chi σ * σ (N θ) - N θ‖ ≤ ρ) → ‖A‖ < 1 ∧ ‖B‖ < 1
def PeriodComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) ψ p (n : PruferNode l 2 → ℂ_[l]), PeriodModuleDatum E ψ p → Bd E 1 n → ‖n 0‖ = 1 →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, chi σ * ψ σ x * ψ σ (-x) * σ (n x) * dq E σ (x 0 + x 1) = n x * dq E σ (x 0) * dq E σ (x 1)) →
  ∃ c : ℂ_[l], ‖c‖ = 1 ∧ ∀ x z, 1 < sm x → IsInvariantDerivativeAt E (fun y => p ![y, x 1]) (x 0) z →
    z * p (-x) * S E (x 0) * S E (x 1) = c * n x * S E (x 0 + x 1)
section W
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) {I : Type} [Fintype I]
abbrev N2 (l : ℕ) [Fact l.Prime] := PruferNode l 2 → ℂ_[l]
structure WallActionDatum (c : I → ℤ_[l]) where
  ψ : Au l → N2 l
  p : N2 l
  n : N2 l
  V : N2 l
  q : Au l → N2 l
  κ : Au l → PruferNode l 2 →+ PruferGroup l
  w : Fin 2 → N2 l
  u : I → Au l → N2 l
  ps : I → N2 l
  δ : I → I → Au l → N2 l
  pd : PeriodModuleDatum E ψ p ∧ Bd E 1 n ∧ ‖n 0‖ = 1 ∧ (∀ i, Bd E 1 (w i)) ∧ ‖w 0 0 - w 1 0‖ = 1 ∧ IsOrderOneVanishingOnSimplex E V ∧ ∃ K, ∀ σ, IsIsometryFixingField k σ → Bd E K (q σ)
  bd : ∀ σ, IsIsometryFixingField k σ → ∀ r j, Bd E 1 (u r σ) ∧ Bd E 1 (δ r j σ)
  eq : ∀ σ, IsIsometryFixingField k σ → ∀ x, chi σ * ψ σ x * ψ σ (-x) * σ (n x) * dq E σ (x 0 + x 1) = n x * dq E σ (x 0) * dq E σ (x 1) ∧
    (∀ r j, u j σ (-x) - u r σ (-x) = S E (x 0) * S E (x 1) * δ r j σ x) ∧
    (∀ i, x i = 0 → q σ x = 0 ∧ ∀ r, u r σ x = w i x - E.1 (κ σ x) / ψ σ x * σ (w i x)) ∧
    (1 < sm x → (∀ r, u r σ x = E.1 (κ σ x) / ψ σ x * σ (ps r x) - ps r x) ∧ chi σ * σ (V x) - V x =
      q σ x + ∑ r, ∑ j, zc (c r * c j) * (ps r x * n x * S E (x 0 + x 1) * δ r j σ x))
variable {E k} {c : I → ℤ_[l]} (D : WallActionDatum E k c)
def cu (l : ℕ) [Fact l.Prime] : Fin 3 → Option ℂ_[l] := ![some 0, some 1, none]
def WallActionDatum.IsCuspStableLine (r : I) (i : Fin 3) : Prop := ∃ Z s : N2 l, Bd E 1 Z ∧ ∀ x, s x = (if i = 2 then S E (x 0 + x 1) else 1) ∧
  (∀ j : Fin 2, j.castSucc ≠ i → x j = 0 → Z x = D.w j x * s x) ∧
  (s x ≠ 0 → ∀ σ, IsIsometryFixingField k σ → D.u r σ x = Z x / s x - E.1 (D.κ σ x) / D.ψ σ x * σ (Z x / s x))
def tt (y : ℂ_[l]) : Option ℂ_[l] → Fin 2 → ℂ_[l]
  | some z => ![z / y, (1 - z) / (1 - y)]
  | none => ![1 / y, 1 / (y - 1)]
structure WallActionDatum.Pt (Y : I → Option ℂ_[l]) (r : I) (y : ℂ_[l]) (v : N2 l) (g : I → N2 l) : Prop where
  un : ‖y‖ = 1 ∧ ‖1 - y‖ = 1 ∧ ∃ (β : N2 l) (η : PruferNode l 2 →+ PruferGroup l), Rts ![y, 1 - y] β ∧ ∀ x, v x = β x * E.1 (η x)
  fx : ∀ σ, IsIsometryFixingField k σ → ∀ x, σ (v x) = E.1 (D.κ σ x) * v x ∧ ∀ j, E.1 (D.κ σ x) * σ (g j x) + D.u j σ x * D.p x = g j x
  od : (∀ j, HasGrowthOrder E 1 (v * g j)) ∧ ∀ θ, O1 E (fr θ) fun z => g r ![z, θ]
  vl : ∃ (γ : ℂ_[l]) (A : N2 l) (a : I → ℂ_[l]) (f : I → N2 l), ‖γ‖ = 1 ∧ HasGrowthOrder E 1 A ∧
    (∀ j ≠ r, ‖a j‖ = 1 ∧ IsPowerFunction (Y j = none) (tt y (Y j)) (f j)) ∧ ∀ x, (1 ≤ sm x → v x * g r x = γ) ∧
      (∀ σ, IsIsometryFixingField k σ → σ (A x) = A x) ∧ (sm x ≤ 1 → ‖g r (-x)‖ ≤ 1 ∧ ∀ j ≠ r, v (-x) * (g j (-x) - g r (-x)) = A x + a j * f j x)
def Cob (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (κ : Au l → PruferNode l 2 →+ PruferGroup l) : Prop :=
  ∃ η : PruferNode l 2 →+ PruferGroup l, ∀ σ, IsIsometryFixingField k σ → ∀ x, E.1 (κ σ x) * σ (E.1 (η x)) = E.1 (η x)
def IsResiduallySeparated (Y : I → Option ℂ_[l]) : Prop := ∀ r j, r ≠ j → Y r ≠ Y j ∧ ∀ y z, Y r = some y → Y j = some z → ‖y‖ ≤ 1 ∧ ‖y - z‖ = 1
def WallActionDatum.IsAdmissibleConfiguration (Y : I → Option ℂ_[l]) : Prop := IsResiduallySeparated Y ∧ (∀ r, (∃ i, Y r = cu l i ∧ D.IsCuspStableLine r i) ∨ ∃ y v g, Y r = some y ∧ D.Pt Y r y v g) ∧
  ∀ r j, r ≠ j → Y r ∈ Set.range (cu l) → Y j ∈ Set.range (cu l) → Cob E k D.κ
def Hh (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (κ : Au l → PruferNode l 2 →+ PruferGroup l) (h : ℂ_[l]) : Prop :=
  ∀ σ, IsIsometryFixingField k σ → IsInvariantDerivativeAt E (fun z => E.1 (κ σ ![z, 0])) 0 (h - chi σ * σ h)
end W
def O2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) (D : WallActionDatum E k c) Y r y v g, l ≠ 2 →
  D.Pt Y r y v g → ∃ (h γ e : ℂ_[l]) (L : N2 l), Hh E k D.κ h ∧ ‖γ‖ = 1 ∧ ‖e‖ = lp l (-la l) ∧ ∀ x, 1 < sm x →
    D.ps r x * D.n x * S E (x 0 + x 1) = γ * (L x - h) * D.p (-x) * v (-x) * S E (x 0) * S E (x 1) ∧ ‖L x‖ ≤ lp l (-la l) ∧
    ∀ d : ℕ, d ≤ 1 → InUpperCell d x → ‖L x - d * e‖ ≤ lp l (1 / l - la l)
def KummerDerivativeUniqueBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) κ h, Hh E k κ h → (∀ h', Hh E k κ h' → h' = h) ∧ (Cob E k κ → ‖h‖ ≤ 1)
def WallActionCornerProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) (D : WallActionDatum E k c),
  (∀ x, 1 ≤ sm x → ∀ z : ℂ_[l], (∀ σ, IsIsometryFixingField k σ → E.1 (D.κ σ x) / D.ψ σ x * σ z = z) → (∃ m : ℂ_[l], m ≠ 0 ∧ ∀ σ, IsIsometryFixingField k σ →
    σ m = E.1 (D.κ σ x) * m) → z = 0) ∧ ∀ x, ‖D.p x‖ ≤ if 1 ≤ sm (l • x) then lp l (1 / l) else 1
def WallActionIntermediateEstimate : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) (D : WallActionDatum E k c) Y (C : ℤ_[l]),
  l ≠ 2 → D.IsAdmissibleConfiguration Y → C ≠ 0 → (∀ r j, r ≠ j → ‖c r * c j‖ ≤ ‖C‖) → ∀ r j, r ≠ j → Y r ∉ Set.range (cu l) → ‖c r * c j‖ < ‖C‖
def WallActionLoop : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) (D : WallActionDatum E k c) Y (C : ℤ_[l]),
  l ≠ 2 → D.IsAdmissibleConfiguration Y → Cob E k D.κ → C ≠ 0 → (∀ r j, r ≠ j → ‖c r * c j‖ ≤ ‖C‖) → ∀ (i : Fin 2) r, Y r = cu l i.castSucc →
  ∃ (ρ : ℝ) (β y : N2 l), ρ < 1 ∧ ∀ x ≠ 0, x i = 0 → ‖β x‖ ≤ 1 ∧ ‖y x‖ = 1 ∧ ∀ σ, IsIsometryFixingField k σ → E.1 (D.κ σ x) / D.ψ σ x * σ (y x) = y x ∧
    ‖chi σ * σ (β x) - β x - ∑ j with j ≠ r ∧ Y j ∈ Set.range (cu l),
      zc (c r * c j) / zc C * (y x * D.n x * S E (x 0 + x 1) * D.δ r j σ x)‖ ≤ ρ
def WallDlogPrimitive : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) (D : WallActionDatum E k c) (i : Fin 2) r x,
  Cob E k D.κ → D.IsCuspStableLine r i.castSucc → x ≠ 0 → x i = 0 → ∀ f, IsInvariantDerivativeAt E (fun z => D.p (Function.update (-x) i z)) 0 f →
  ∃ F ν : ℂ_[l], ‖F‖ = 1 ∧ ‖ν‖ = 1 ∧ (∀ σ, IsIsometryFixingField k σ → σ F = E.1 (D.κ σ (-x)) / D.ψ σ (-x) * F) ∧ ∀ j i', i' ≠ i.castSucc → D.IsCuspStableLine j i' →
    ∃ m u : ℂ_[l], ‖u‖ = 1 ∧ ‖m - ν * f - if i' = 2 then u / S E (x 0 + x 1) else 0‖ ≤ 1 ∧
      ∀ σ, IsIsometryFixingField k σ → S E (x 0 + x 1) * D.δ r j σ x * F = chi σ * σ m - m
def WallActionSinglePoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) (D : WallActionDatum E k c) Y,
  l ≠ 2 → D.IsAdmissibleConfiguration Y → ∀ r j, r ≠ j → c r * c j = 0
section T
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l)
abbrev M2 (l : ℕ) [Fact l.Prime] := Matrix (Fin 2) (Fin 2) ℂ_[l]
def J1 (U U' : NodeMatrixFamily l 3) : Prop := (∀ a b, Bd E 1 fun x => U' x a b) ∧ ∀ x, U x = U ![x 0, x 1, 0] + S E (x 2) • U' x
def IsWeightedMean {I : Type} [Fintype I] (c : I → ℤ_[l]) (U : Au l → M2 l) (W : I → Au l → M2 l) : Prop := ∀ σ, IsIsometryFixingField k σ →
  U σ = ∑ r, zc (c r) • W r σ ∧ ∀ τ, IsIsometryFixingField k τ → ∀ r j, (W r σ * (U σ)⁻¹ - 1) * (W j τ * (U τ)⁻¹ - 1) = 0
def IsFirstJetDatum (A B : PruferGroup l →+ PruferGroup l) (U U' : Fam l 3) (Θ : NodeMatrixFamily l 2) : Prop :=
  RankTwoModuleDatum E k U A B ∧ H0 U ∧ WallSenOperatorDatum E k (fun σ x => U σ (w3 x)) Θ A B ∧ ∀ σ, IsIsometryFixingField k σ → J1 E (U σ) (U' σ)
variable {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]}
def pv (P : Pc ι) (z : MarkedLineTower l a3) : ℂ_[l] := if h : z ∈ P.W then P.f ⟨z, h⟩ else 0
def yv (P : Pc ι) : Option ℂ_[l] := if tM l a3 ∈ P.W then some (pv P (tM l a3)) else none
variable {E} {e : PruferGroup l → SectionDatumSenTheory.Qb} (ι) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3)
def wv (x : PruferNode l 2) : ℂ_[l] := X.d (X.γ 1) (w3 x) 0 / X.d (X.γ 1) (w3 x) 1
def uh (π : TripodTowerAut l) (x : PruferNode l 2) : ℂ_[l] := U π (w3 x) 0 1 / U π (w3 x) 1 1
structure WallNormalForm (ψ : Au l → N2 l) (p : N2 l) (ρ : PruferNode l 2 → MarkedLineTower l a3) (γ : ℂ_[l]) : Prop where
  ism : (∀ y, ι (e y) = E.1 y) ∧ l ≠ 2 ∧ IsRelativeHomologyAction E e X U ∧ PeriodModuleDatum E ψ p ∧ Rts (q3 l) ρ ∧ γ = p 0 ∧ Bd E 1 (wv X) ∧ wv X 0 = 1
  vl : ∀ x, (X.W 2).1.valuation (X.ρ (w3 x) - cM l a4 (ρ x)) < 1
  ac : ∀ φ g σ (π : TripodTowerAut l) κ κ', X.Adm φ g σ → TripodAutLiesOver ι π σ → X.Act φ σ (U π) → (∀ z : MarkedLineTower l a3, g z = π z) → IsKummerCharacter₄ (fun y => cO (e y)) X.ρ φ κ' →
    IsKummerCharacter₄ e ρ π κ → ∀ x, E.1 (κ' (w3 x)) • U π (w3 x) = !![E.1 (κ x), uh U π x * ψ σ x; 0, ψ σ x] ∧
      (x 0 = 0 → uh U π x = 0) ∧ (x 1 = 0 → uh U π x = wv X x - E.1 (κ x) / ψ σ x * σ (wv X x))
  pj : ∀ (k : FinitePadicSubfield l) (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) P, (∀ c, j (cO c) = ι c) → j xO ∈ k.1 → Per X j ![0, 1, xO] ![1, -1, 1] P →
    ∀ x, γ * P (w3 x) 1 1 = p x
def IsFixedPeriodVector (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) (κ : Au l → PruferNode l 2 →+ PruferGroup l) (p β g a : N2 l) : Prop := HasGrowthOrder E 1 (β * g) ∧ ∀ x,
  (∀ σ, IsIsometryFixingField k σ → E.1 (κ σ x) * σ (g x) + uh U (s σ) x * p x = g x) ∧
  (sm x ≤ 1 → β (-x) * (g (-x) - if x 0 ≠ 0 ∧ x 1 = 0 then wv X (-x) * p (-x) else 0) = a x)
end T
def WeightedCocycleSumStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) U W Θ (Λ : I → M2 l), ∑ r, c r = 1 →
  Coc k U → IsSen U Θ → (∀ r, Coc k (W r) ∧ IsSen (W r) (Λ r)) → IsWeightedMean k c U W → Θ = ∑ r, zc (c r) • Λ r
def ExistsOrderOneMatrix : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) A B U U' Θ, IsFirstJetDatum E k A B U U' Θ → ∃ F : NodeMatrixFamily l 3,
  (∀ a b, HasGrowthOrder E 1 fun x => F x a b) ∧ (∀ x, IsSen (fun σ => U σ x) (Θ ![x 0, x 1] + S E (x 2) • F x)) ∧ ∀ x,
    IsSen (fun σ => !![chi σ * U σ (w3 x) 1 1, U' σ (w3 x) 1 0; 0, U σ (w3 x) 0 0]) !![Θ x 1 1 + 1, F (w3 x) 1 0; 0, 0] ∧ ∀ σ, IsIsometryFixingField k σ →
      chi σ • (U σ (w3 x) * (F (w3 x)).map σ) + U' σ (w3 x) * (Θ x).map σ = (Θ x + 1) * U' σ (w3 x) + F (w3 x) * U σ (w3 x)
def WeightedFirstJetStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (I : Type) [Fintype I] (c : I → ℤ_[l]) A B U U' Θ (W W' : I → Fam l 3)
    (Λ : I → NodeMatrixFamily l 2) (d : I → Au l → N2 l), ∑ r, c r = 1 → IsFirstJetDatum E k A B U U' Θ → (∀ r, IsFirstJetDatum E k A B (W r) (W' r) (Λ r)) →
  (∀ r σ, IsIsometryFixingField k σ → ∀ x, (W r σ x).det = (U σ x).det) → (∀ x, Wall x → IsWeightedMean k c (fun σ => U σ x) fun r σ => W r σ x) →
  (∀ x, 1 ≤ sm x → ∃ z : I → ℂ_[l], ∀ σ, IsIsometryFixingField k σ → ∑ r, zc (c r) * d r σ x = 0 ∧ ∀ r, (sm x = 1 → d r σ x = 0) ∧
    W' r σ (w3 x) 1 0 = U' σ (w3 x) 1 0 + d r σ x * U σ (w3 x) 0 0 ∧
    d r σ x * U σ (w3 x) 0 0 = chi σ * U σ (w3 x) 1 1 * σ (z r) - z r * U σ (w3 x) 0 0) →
  ∃ (V : N2 l) (q : Au l → N2 l), IsOrderOneVanishingOnSimplex E V ∧ ∀ σ, IsIsometryFixingField k σ → Bd E 1 (q σ) ∧ ∀ x, (x 0 = 0 ∨ x 1 = 0 → q σ x = 0) ∧
    (1 < sm x → chi σ * σ (V x) - V x = q σ x + ∑ r, ∑ j, zc (c r * c j) * (Λ r x 0 1 * (d j σ x - d r σ x)))
def ExistsWallNormalForm : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U, (∀ y, ι (e y) = E.1 y) →
  l ≠ 2 → IsRelativeHomologyAction E e X U → ∃ ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ
def NormalFormFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  (∀ π σ π' σ', Iso σ → TripodAutLiesOver ι π σ → Iso σ' → TripodAutLiesOver ι π' σ' → ∀ x, U (π * π') x = U π x * (U π' x).map σ) ∧ ∀ c ∈ ClosedCommutatorSubgroup l, ∀ x,
    (U c.toRingEquiv x).det = 1 ∧ (Wall x → (∀ c' ∈ ClosedCommutatorSubgroup l, (U c.toRingEquiv x - 1) * (U c'.toRingEquiv x - 1) = 0) ∧
      ∀ a b, IsUnramifiedCharacter₄ (ClosedCommutatorSubgroup l) fun c' => (U c'.toRingEquiv x - 1) a b)
def NormalFormSecondProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∃ n : N2 l, Bd E 1 n ∧ ‖n 0‖ = 1 ∧ (∀ σ, Iso σ → ∀ x,
    chi σ * ψ σ x * ψ σ (-x) * σ (n x) * dq E σ (x 0 + x 1) = n x * dq E σ (x 0) * dq E σ (x 1)) ∧ ∀ c ∈ ClosedCommutatorSubgroup l, ∀ U', J1 E (U c.toRingEquiv) U' →
    ∀ x, U' (w3 x) 1 0 * S E (x 0) * S E (x 1) = n x * S E (x 0 + x 1) * U c.toRingEquiv (w3 (-x)) 0 1
def D4c : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) D (b : RatFuncAlgebraicClosure₄) (β : N2 l),
  IsTowerDerivationSetting X j ![0, 1, xO] ![1, -1, 1] D → ‖j b‖ = 1 → ‖1 - j b‖ = 1 → b = xO ∨ 1 ≤ ‖j (b - xO)‖ → Rts ![j b, 1 - j b] β →
  ∀ m, ∃ K : ℝ, ∀ k h, HasOrdersDivisibleOffCusps X m k h → ∃ V, Lam E m ((l : ℝ) ^ (m + 3)) V ∧ ∀ x μ (i : Fin 2 → ℕ), (∀ a, fr (x a) * l ^ m = i a) →
    IsDlogEigenpartResidue X D m h (w3 x) μ → ‖β x * ((μ.sum fun c v => if 1 ≤ ‖j (c - b)‖ then j (v / (b - c)) else 0) +
      j (μ b * (i 0 / b - i 1 / (1 - b)) / l ^ m)) - V x‖ ≤ K / (l : ℝ) ^ k
def D7c : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) D (b : RatFuncAlgebraicClosure₄) (β : N2 l) P,
  IsTowerDerivationSetting X j ![0, 1, xO] ![1, -1, 1] D → ‖j b‖ = 1 → ‖1 - j b‖ = 1 → b = xO ∨ 1 ≤ ‖j (b - xO)‖ → Rts ![j b, 1 - j b] β →
  IsLimitOfCuspResidues X j ![0, 1, xO] D P → ∀ i m, Lam E m ((l : ℝ) ^ (m + 3)) fun x => β x * ∑ c, P (w3 x) i c / j (b - ![0, 1, xO] c)
def V1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ k s κ (P : Pc ι) (b : SectionDatumSenTheory.Qb) β, Sec ι k s → ι b ∈ k.1 → ‖ι b‖ = 1 → ‖1 - ι b‖ = 1 → (∀ z, yv P = some z → ‖ι b - z‖ = 1) →
    Rts ![ι b, 1 - ι b] β → (∀ σ, IsIsometryFixingField k σ → Kq P P (s σ) σ ∧ IsKummerCharacter₄ e ρ (s σ) (κ σ) ∧ ∀ x, σ (β x) = E.1 (κ σ x) * β x) →
  ∃ g, IsFixedPeriodVector X U k s κ p β g fun x => γ * ι b * ((ι b - 1) * pv P (ρ x / (tM l a3 - cM l a3 b)) / β x + if x = 0 then 1 else 0)
def V2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ k s κ (P : Pc ι) y, Sec ι k s → yv P = some y → ‖y‖ = 1 → ‖1 - y‖ = 1 → (∀ σ, IsIsometryFixingField k σ → Kq P P (s σ) σ ∧ IsKummerCharacter₄ e ρ (s σ) (κ σ)) →
  ∃ g, (∀ θ, O1 E (fr θ) fun z => g ![z, θ]) ∧
    IsFixedPeriodVector X U k s κ p (fun x => pv P (ρ x)) g fun x => γ * if x 0 = 0 then 1 else if x 1 = 0 then 0 else y
def V3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ (P : Pc ι) i, yv P = cu l i → ∃ Z s : N2 l, Bd E 1 Z ∧ ∀ x, s x = (if i = 2 then S E (x 0 + x 1) else 1) ∧
    (i ≠ 0 → x 0 = 0 → Z x = 0) ∧ (i ≠ 1 → x 1 = 0 → Z x = wv X x * s x) ∧ (s x ≠ 0 → ∀ π σ κ, Iso σ → TripodAutLiesOver ι π σ →
      Kq P P π σ → IsKummerCharacter₄ e ρ π κ → uh U π x = Z x / s x - E.1 (κ x) / ψ σ x * σ (Z x / s x))
def PlacePairComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (ρ : PruferNode l 2 → MarkedLineTower l a3) (P P' : Pc ι), Rts (q3 l) ρ →
  (∀ x y, pv P (ρ x / ρ y) = pv P' (ρ x / ρ y)) → yv P = yv P' → ∃ f ∈ ClosedCommutatorSubgroup l, Kq P P' f.toRingEquiv 1
def TwoSectionFixedPlaces : Prop := ∀ (l N : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (ρ : PruferNode l 2 → MarkedLineTower l a3) k s κ (P : Fin N → Pc ι) γ,
  (∀ y, ι (e y) = E.1 y) → l ≠ 2 → Rts (q3 l) ρ → Sec ι k s → IsPointOrCuspSectionFamily ι k s P γ → (∀ σ, IsIsometryFixingField k σ → IsKummerCharacter₄ e ρ (s σ) (κ σ)) →
  IsResiduallySeparated (fun r => yv (P r)) ∧ ∀ r j, r ≠ j → (yv (P r) ∈ Set.range (cu l) → yv (P j) ∈ Set.range (cu l) → Cob E k κ) ∧
    (yv (P r) ∉ Set.range (cu l) → ∃ b, yv (P r) = some (ι b) ∧ ι b ∈ k.1 ∧ ‖ι b‖ = 1 ∧ ‖1 - ι b‖ = 1)
def PlaceRootValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (ρ : PruferNode l 2 → MarkedLineTower l a3) (P : Pc ι), Rts (q3 l) ρ →
  (∀ y, yv P = some y → Rts ![y, 1 - y] fun x => pv P (ρ x)) ∧ ∀ b β, ι b ≠ 0 → ι b ≠ 1 → yv P ≠ some (ι b) → Rts ![ι b, 1 - ι b] β →
    ∃ f, IsPowerFunction (yv P = none) (tt (ι b) (yv P)) f ∧ ∀ x, sm x ≤ 1 →
      pv P (ρ x / (tM l a3 - cM l a3 b)) / β x = f x / (yv P).elim 1 (· - ι b)
def ConjugationExactMean : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ N k s (P : Fin N → Pc ι) g c, Sec ι k s → H0 (fun σ => U (s σ)) → IsPointOrCuspSectionFamily ι k s P g → Mean k s g c → ∃ s' g', Sec ι k s' ∧
    H0 (fun σ => U (s' σ)) ∧ IsPointOrCuspSectionFamily ι k s' P g' ∧ ∀ σ, IsIsometryFixingField k σ → ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (ClosedCommutatorSubgroup l) n → ∑ r, zc (c r) * n (g' r σ) = 0
def TowerDatumMembershipStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → SectionDatumSenTheory.Qb) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (X : F4 E e) U ψ p ρ γ, WallNormalForm ι X U ψ p ρ γ →
  ∀ N k s κ (P : Fin N → Pc ι) g c, Sec ι k s → H0 (fun σ => U (s σ)) → IsPointOrCuspSectionFamily ι k s P g → ∑ r, c r = 1 →
    (∀ σ, IsIsometryFixingField k σ → IsKummerCharacter₄ e ρ (s σ) (κ σ) ∧ ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (ClosedCommutatorSubgroup l) n → ∑ r, zc (c r) * n (g r σ) = 0) →
  ∃ D : WallActionDatum E k c, D.ψ = ψ ∧ D.p = p ∧ D.κ = κ ∧ D.w = ![0, wv X] ∧ D.u = fun r σ => uh U (SectionDatumSenTheory.tw (g r σ) (s σ))
def SinglePointOddPrime : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) → One ι k s
def H1N : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) → Geo ι k s
def ExistsPointAndCuspDatum : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l), l ≠ 2 → ∃ (k : FinitePadicSubfield l) (c : Fin 2 → ℤ_[l]) (D : WallActionDatum E k c),
  D.IsAdmissibleConfiguration ![some (-1), some 1]
end PadicSections.G.PointAndCuspSections
