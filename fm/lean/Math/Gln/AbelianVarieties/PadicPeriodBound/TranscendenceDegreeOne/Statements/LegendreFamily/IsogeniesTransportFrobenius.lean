import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.Fibre
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.Main

open Complex Matrix Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
abbrev Φ₃ : Raw BaseSubfield₂ 1 1 := thFam.raw 3
abbrev M2 (S : Type) := Mx 1 S
abbrev Pt := Fin 1 → ℂ
instance instFactPrimeOfNatNat_abelianVarieties : Fact (Nat.Prime 7) := ⟨by norm_num⟩
def z₀ : Pt := fun _ => I
def tp {S : Type} [CommRing S] {k : ℕ} (a : M2 S) (c : TensorCoordinates₂ 1 k S) : TensorCoordinates₂ 1 k S := slotwiseTensorAction (fun _ => a) c
def W0 {k : ℕ} (c : TensorCoordinates₂ 1 k ℤ) : Prop := ∀ (S : Type) [CommRing S] (a b : S), tp !![a, -b; b, a] (fun s => (c s : S)) = (a ^ 2 + b ^ 2) ^ k • fun s => (c s : S)
def Prim (N : ℕ) (m : Fin 2 → ℤ) : Prop := ¬∀ a, (N : ℤ) ∣ m a
def Ker (N : ℕ) (g : M2 ℤ) (m : Fin 2 → ℤ) : Prop := g.det = N ∧ ∀ a, (N : ℤ) ∣ (g *ᵥ m) a

def moebiusAction₄ (g : M2 ℤ) (τ : Pt) : Pt := fun _ => (τ 0 * g 0 0 - g 0 1) / (g 1 1 - τ 0 * g 1 0)
def PeriodChangeMatrix (g : M2 ℤ) (τ : Pt) : M2 ℂ := Φ₃.per (moebiusAction₄ g τ) * g.map (↑) * (Φ₃.per τ)⁻¹
def hv : Fin 4 → Fin 2 → ZMod 2 := ![![0, 0], ![1, 1], ![1, 0], ![0, 1]]
def Prm (g : M2 ℤ) (π : Equiv.Perm (Fin 4)) : Prop := ∀ i, g.map (↑) *ᵥ hv i = hv (π i)
def rt {S : Type} [CommRing S] (t : S) : Fin 4 → S := ![0, 0, 1, t]
def xc (τ : Pt) (z : ℂ) : ℂ := (thS (τ 0) 1 z / thS (τ 0) 0 z) ^ 2
def LegendreMoebiusStatement : Prop := (∀ τ, moebiusAction₄ 1 τ = τ) ∧ (∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ 0 → moebiusAction₄ !![a, -b; b, a] z₀ = z₀ ∧ PeriodChangeMatrix !![a, -b; b, a] z₀ = !![a + b * I, 0; 0, a - b * I]) ∧
  (∀ g : M2 ℤ, 0 < g.det → ∀ τ ∈ Φ₃.T, moebiusAction₄ g τ ∈ Φ₃.T ∧ AnalyticAt ℂ (moebiusAction₄ g) τ ∧ moebiusAction₄ (-g) τ = moebiusAction₄ g τ ∧ PeriodChangeMatrix g τ 0 1 = 0 ∧ PeriodChangeMatrix g τ 0 0 * PeriodChangeMatrix g τ 1 1 = g.det ∧
    (∀ k (c : TensorCoordinates₂ 1 k ℤ), (Φ₃.deRhamFormOfTensor (tp g c) · (moebiusAction₄ g τ)) = tp (PeriodChangeMatrix g τ) (Φ₃.deRhamFormOfTensor c · τ)) ∧
    ∀ g' : M2 ℤ, 0 < g'.det → moebiusAction₄ (g' * g) τ = moebiusAction₄ g' (moebiusAction₄ g τ) ∧ PeriodChangeMatrix (g' * g) τ = PeriodChangeMatrix g' (moebiusAction₄ g τ) * PeriodChangeMatrix g τ) ∧
  (∀ g : M2 ℤ, Odd g.det → ∃ π, π 0 = 0 ∧ Prm g π) ∧ (∀ (N : ℕ) (g : M2 ℤ), N.Prime → g.det = N → ∃ m, Prim N m ∧ Ker N g m) ∧
  ∀ N ∈ [1, 3], ∀ m (π : Equiv.Perm (Fin 4)), π 0 = 0 → ∃ g, Ker N g m ∧ Prm g π
structure Vel (g : M2 ℤ) (π : Equiv.Perm (Fin 4)) (h : ℕ) (τ : Pt) (t t' μ κ : ℂ) (w : ℕ → Fin 4 → ℂ) : Prop where
  ne : ∀ k < h, ∀ i, w k i ≠ 0
  map : ∀ i z, (∏ k ∈ Finset.range h, fiT t ![0, 1, 1, 1] (w k) i i) * thS (moebiusAction₄ g τ 0) (π i) (μ * z) =
    ![μ, 1, 1, 1] i * exp (κ * μ / 2 * z ^ 2) * thS (τ 0) i z * ∏ k ∈ Finset.range h, fiT t (thS (τ 0) · z) (w k) i i
  sum : ∀ i ≠ 0, -μ ^ 2 * rt t' (π i) = κ * μ - rt t i + 2 * ∑ k ∈ Finset.range h, (![0, 0, -1, -t] i * w k 1 ^ 2 + ![0, -t, t, t] i * w k 0 ^ 2) / w k i ^ 2
  prd : ∀ i i' i'', [0, i, i', i''].Nodup → μ ^ 2 * (rt t' (π i') - rt t' (π i)) * ∏ k ∈ Finset.range h, (w k i * w k i') ^ 4 =
    (rt t i' - rt t i) ^ (2 * h + 1) * ∏ k ∈ Finset.range h, (w k i'' * w k 0) ^ 4
def VeluIsogenyStatement : Prop := ∀ (h : ℕ) g m π, ∀ τ ∈ Φ₃.T, (h = 0 ∨ (2 * h + 1).Prime ∧ Prim (2 * h + 1) m) → Ker (2 * h + 1) g m → Prm g π →
  Vel g π h τ (thT (τ 0)) (thT (moebiusAction₄ g τ 0)) (PeriodChangeMatrix g τ 0 0) (PeriodChangeMatrix g τ 1 0) fun k i => Φ₃.Y (2 * h + 1) ((k + 1) • m) i τ

section
variable {p : ℕ} [Fact p.Prime]
def Gd (x : ℂ_[p]) : Prop := ‖x‖ = 1 ∧ ‖x - 1‖ = 1
def cf {F : Type} [Field F] (y : F) : ℕ → M2 F × M2 F
  | 0 => (0, 1)
  | i + 1 => ((cf y i).2, (2 * y * (y - 1) * (i + 1) : F)⁻¹ • (!![-y, -1; y, y] * (cf y i).2 + !![-1, 0; 1, 1] * (cf y i).1 -
      (2 * (2 * y - 1) * i : F) • (cf y i).2 - (2 * (i - 1) : F) • (cf y i).1))
def TransportMatrix₃ (y x : ℂ_[p]) : M2 ℂ_[p] := fun a b => ∑' i, (cf y i).2 a b * (x - y) ^ i
def Sml (P : ℂ_[p][X]) : Prop := ∀ n, ‖P.coeff n‖ < 1
def lq (y : ℂ_[p]) : ℂ_[p][X] := X * (X - 1) * (X - C y)
structure LiftsFrobenius (y y' μ κ : ℂ_[p]) (a b c : ℂ_[p][X]) : Prop where
  sml : Sml (a - X ^ p) ∧ Sml (b - 1) ∧ Sml (c - lq y ^ (p / 2))
  curveCondition : a * (a - b ^ 2) * (a - C y' * b ^ 2) = lq y * c ^ 2
  der : derivative a * b - 2 * a * derivative b = C μ * c
  snd : C (μ ^ 2) * a = (C (p : ℂ_[p]) * X - C (κ * μ)) * b ^ 2 - 4 * lq y * (derivative (derivative b) * b - derivative b ^ 2) - 2 * derivative (lq y) * derivative b * b
variable (j : ℂ →+* ℂ_[p])
def tj (τ : Pt) : ℂ_[p] := j (thT (τ 0))
def Tr (τ τ' : Pt) (γ : M2 ℤ_[3]) : Prop := ‖tj j τ' - tj j τ‖ < 1 ∧ Φ₃.Sends (Φ₃.val j τ (j ∘ Φ₃.y τ')) (fun F => j (F τ')) γ
def IsIntegralAt₃ (τ : Pt) (F : Fn 1) : Prop := F ∈ Φ₃.AnalyticSubring τ ∧ ∀ d, ‖j (MvPowerSeries.coeff d (Φ₃.ser τ F))‖ ≤ 1
end
def SeriesStatement : Prop := ∀ τ ∈ Φ₃.T, ∀ i a b, MvPowerSeries.coeff (Finsupp.single 0 i) (Φ₃.ser τ fun y => (Φ₃.per y * (Φ₃.per τ)⁻¹) a b) = (cf (thT (τ 0)) i).2 a b
def TransportMatrixLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (y : ℂ_[p]), p ≠ 2 → Gd y → (∀ i a b, ‖(cf y i).2 a b‖ ≤ (i + 2) ^ 8 ∧ ‖(i.factorial : ℂ_[p]) * (cf y i).2 a b‖ ≤ 1) ∧
  TransportMatrix₃ y y = 1 ∧ ∀ x, ‖x - y‖ < 1 → (TransportMatrix₃ y x).det = 1 ∧ ∀ x', ‖x' - y‖ < 1 → TransportMatrix₃ x x' * TransportMatrix₃ y x = TransportMatrix₃ y x'
def ValStmt : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), ∀ τ ∈ Φ₃.T, p ≠ 2 → Gd (tj j τ) → Φ₃.Slow j 8 τ ∧ ∀ x, Φ₃.Near j τ x →
  (∀ a b, (Φ₃.per · a b) ∈ Φ₃.SlowGrowthSubring j τ ∧ Φ₃.val j τ x (Φ₃.per · a b) = (TransportMatrix₃ (tj j τ) (x 0) * (Φ₃.per τ).map j) a b) ∧
  ∀ k (c : TensorCoordinates₂ 1 k ℤ), (fun s => Φ₃.val j τ x (Φ₃.deRhamFormOfTensor c s)) = tp (TransportMatrix₃ (tj j τ) (x 0)) fun s => j (Φ₃.deRhamFormOfTensor c s τ)
def ChStmt : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]) (φ : Pt → Pt) x x', ∀ τ ∈ Φ₃.T, φ τ ∈ Φ₃.T → AnalyticAt ℂ φ τ → IsIntegralAt₃ j τ (fun y => thT (φ y 0)) →
  Φ₃.Near j τ x → x' 0 = Φ₃.val j τ x (fun y => thT (φ y 0)) → Φ₃.Near j (φ τ) x' ∧
    ∀ F ∈ Φ₃.SlowGrowthSubring j (φ τ), F ∘ φ ∈ Φ₃.SlowGrowthSubring j τ ∧ Φ₃.val j τ x (F ∘ φ) = Φ₃.val j (φ τ) x' F
def LegendreTransportLemma : Prop := ∀ τ ∈ Φ₃.T, (∀ a m m' c, (∀ i, Φ₃.Y (3 ^ a) m i τ = c * Φ₃.Y (3 ^ a) m' i τ) → ∀ s, (m s : ZMod (3 ^ a)) = m' s) ∧
  (∀ σ : ℂ →+* ℂ, σ (thT (τ 0)) = thT (τ 0) → ∃ γ : M2 ℤ_[3], Φ₃.Sends (fun F => σ (F τ)) (fun F => F τ) γ) ∧
  ∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), 3 < p → Gd (tj j τ) → Tr j τ τ 1 ∧
    (∀ a m, (∀ i, IsIntegralAt₃ j τ (Φ₃.Y (3 ^ a) m i)) ∧ (∃ i, ‖j (Φ₃.Y (3 ^ a) m i τ)‖ = 1) ∧ (Prim 3 m → ∀ i, ‖j (Φ₃.Y 3 m i τ)‖ = 1)) ∧
    ∀ τ' ∈ Φ₃.T, (‖tj j τ' - tj j τ‖ < 1 → ∃ γ, Tr j τ τ' γ) ∧ ∀ γ, Tr j τ τ' γ → IsUnit γ ∧ ∀ τ'' ∈ Φ₃.T, ∀ γ', Tr j τ' τ'' γ' → Tr j τ τ'' (γ' * γ)
def StepStmt : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]) (g₀ : M2 ℤ) γ, ∀ τ ∈ Φ₃.T, 3 < p → (g₀.det = 1 ∨ g₀.det = 3) → Tr j τ z₀ γ →
  ∃ (g : M2 ℤ) (γ' : M2 ℤ_[3]), g.det = g₀.det ∧ Tr j (moebiusAction₄ g τ) (moebiusAction₄ g₀ z₀) γ' ∧ γ' * g.map (↑) = g₀.map (↑) * γ ∧
    TransportMatrix₃ (tj j (moebiusAction₄ g τ)) (tj j (moebiusAction₄ g₀ z₀)) * (PeriodChangeMatrix g τ).map j = (PeriodChangeMatrix g₀ z₀).map j * TransportMatrix₃ (tj j τ) (-1)
def Skew (φ : M2 ℂ_[7]) : Prop := ‖φ 0 0‖ = 1 ∧ ‖φ 1 1‖ = 1 ∧ ‖φ 1 0‖ = 1 ∧ ‖φ 0 0 ^ 2 - φ 1 1 ^ 2‖ = 1 ∧ φ 0 1 ≠ 0 ∧ ‖φ 0 1‖ ≤ 7⁻¹
def LegendreFamilyAuxiliaryStatement : Prop := ∀ (j : ℂ →+* ℂ_[7]) m, Prim 3 m → ∃ g, Ker 3 g m ∧ ‖-1 - tj j (moebiusAction₄ g z₀)‖ < 1 ∧ Skew (TransportMatrix₃ (tj j (moebiusAction₄ g z₀)) (-1) * (PeriodChangeMatrix g z₀).map j)

def Stab {F : Type} [Field F] {k : ℕ} (W : Submodule F (TensorCoordinates₂ 1 k F)) (a : M2 F) : Prop := ∀ c ∈ W, tp a c ∈ W
def Hyp {F : Type} [Field F] (a : M2 F) : Prop := ∃ r r', a.trace = r + r' ∧ a.det = r * r' ∧ r * r' ≠ 0 ∧ ∀ n ≠ 0, r ^ n ≠ r' ^ n
def Has {F : Type} [Field F] {k : ℕ} (W : Submodule F (TensorCoordinates₂ 1 k F)) : Prop := ∃ B : M2 F, B.det ≠ 0 ∧ ∀ c, W0 c → tp B (fun s => (c s : F)) ∈ W
def LegendreDensity : Prop := ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] k (W : Submodule F (TensorCoordinates₂ 1 k F)) a b, Has W → Stab W a → Stab W b → Hyp a → Hyp b →
  (a * b - b * a).det ≠ 0 → W = ⊤
def DensityAtSeven : Prop := ∀ k (W : Submodule ℂ_[7] (TensorCoordinates₂ 1 k ℂ_[7])) (u : ℂ_[7]) φ, Has W → u ≠ 0 → Stab W !![u, 0; 0, -u] → Skew φ → Stab W φ → W = ⊤
def DensityAtThree : Prop := ∀ k (W : Submodule ℚ_[3] (TensorCoordinates₂ 1 k ℚ_[3])), Has W → Stab W !![0, -1; 1, 0] →
  (∀ m, Prim 3 m → ∃ (g : M2 ℤ) (γ : M2 ℤ_[3]), Ker 3 g m ∧ IsUnit γ ∧ Stab W ((γ * g.map ((↑) : ℤ → ℤ_[3])).map ((↑) : ℤ_[3] → ℚ_[3]))) → W = ⊤

def EventuallyInSubfields (P : IntermediateField ℚ ℂ → Prop) : Prop := ∃ K ≥ BaseSubfield₂, FiniteDimensional ℚ K ∧ ∀ K' ≥ K, P K'
def LegendreClassesLemma : Prop := ∀ k, W0 (pow e₀ k) ∧ ∀ c : TensorCoordinates₂ 1 k ℤ, (W0 c → EventuallyInSubfields fun K => Φ₃.Class 3 K z₀ c) ∧
  ∀ τ (g : M2 ℤ), (g.det = 1 ∨ g.det = 3) → EventuallyInSubfields (fun K => Φ₃.Class 3 K τ c) → EventuallyInSubfields fun K => Φ₃.Class 3 K (moebiusAction₄ g τ) (tp g c)

abbrev TransportType := ∀ (p : ℕ) [Fact p.Prime], ℂ_[p] → ℂ_[p] → M2 ℂ_[p]
def Flat (T : TransportType) : Prop := ∀ (p : ℕ) [Fact p.Prime] (y y' x x' : ℂ_[p]), p ≠ 2 → Gd y → ‖y' - y ^ p‖ < 1 → ‖x - y‖ < 1 → ‖x' - y'‖ < 1 →
  T p x x' * TransportMatrix₃ y x = TransportMatrix₃ y' x' * T p y y'
def Rat (T : TransportType) : Prop := ∀ m : ℕ, ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime], C ≤ p → ∃ (φ : M2 ℤ[X]) (δ : ℤ[X]), δ.natDegree ≤ C * p ∧ (∀ a b, (φ a b).natDegree ≤ C * p) ∧
  ∀ x : ℂ_[p], Gd x → ‖aeval x δ‖ = 1 ∧ ∀ a b, ‖aeval x (φ a b) - aeval x δ * T p x (x ^ p) a b‖ ≤ ((p : ℝ) ^ m)⁻¹
def Isog (T : TransportType) : Prop := ∀ (p : ℕ) [Fact p.Prime] (y y' μ κ : ℂ_[p]) a b c, p ≠ 2 → Gd y → ‖y' - y ^ p‖ < 1 → μ ≠ 0 → LiftsFrobenius y y' μ κ a b c → T p y y' = !![μ, 0; κ, p / μ]
def KedlayaProposition : Prop := ∃ T, Flat T ∧ Rat T ∧ Isog T
def CanonicalIsogenyLiftsFrobenius : Prop := ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]) (g : M2 ℤ), ∀ τ ∈ Φ₃.T, q ≠ 2 → g.det = q → Prm g 1 → Gd (tj j τ) → ‖j (PeriodChangeMatrix g τ 0 0)‖ < 1 →
  ‖tj j (moebiusAction₄ g τ) - tj j τ ^ q‖ < 1 ∧ (∃ (ε : ℤˣ) (a b c : _), LiftsFrobenius (tj j τ) (tj j (moebiusAction₄ g τ)) (ε • j (PeriodChangeMatrix g τ 0 0)) (ε • j (PeriodChangeMatrix g τ 1 0)) a b c) ∧
  ∀ z, thS (τ 0) 0 z ≠ 0 → ‖j (xc τ z)‖ ≤ 1 → thS (moebiusAction₄ g τ 0) 0 (PeriodChangeMatrix g τ 0 0 * z) ≠ 0 ∧ ‖j (xc (moebiusAction₄ g τ) (PeriodChangeMatrix g τ 0 0 * z)) - j (xc τ z) ^ q‖ < 1
def DegreeOnePrimeIsNorm : Prop := ∀ n : ℕ, EventuallyInSubfields fun K => ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q → (∀ c ∈ K, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) →
  ∃ a b : ℤ, a ^ 2 + b ^ 2 = q ∧ 2 * 3 ^ n ∣ b ∧ ‖j (a + b * I)‖ < 1
def LegendreFrobeniusLemma : Prop := ∀ k (J : Type) [Finite J] (g : J → M2 ℤ) (c : J → TensorCoordinates₂ 1 k ℤ), (∀ i, (∃ n, (g i).det = 3 ^ n) ∧ W0 (c i) ∧ IsAlgebraic ℚ (thT (moebiusAction₄ (g i) z₀ 0))) →
  EventuallyInSubfields fun K => Φ₃.Frob K (fun i => moebiusAction₄ (g i) z₀) fun i => tp (g i) (c i)
def LegendreMembership : Prop := Holds fun Φ l => Φ.Seeded l

end MumfordTateTateForms.LG.Sd
