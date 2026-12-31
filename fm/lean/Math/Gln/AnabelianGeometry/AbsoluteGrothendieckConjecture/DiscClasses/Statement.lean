import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Statements

namespace AbsoluteGrothendieck.DiscClassDeformation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (shift GaussField₂)
noncomputable section

section Ring
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

structure Rg (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) : Prop where
  np : ‖(p : CC)‖ = (p : ℝ)⁻¹
  add : ∀ i a b, β i (a + b) = β i a + β i b
  bdd : ∃ C : ℝ, ∀ i a, ‖β i a‖ ≤ C
  gen : Gen β r
abbrev br (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (a : Fin (m + 1) → Fin h → ℤ_[p]) : PS m CC :=
  ex fun i => β i (a i)
def Sys (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) : Prop :=
  ∀ i a, ∃! ξ, ξ ∈ Ξ i ∧ r i * ‖β i a - β i ξ‖ < expConvergenceRadius p
def MemLocalizationAwayS (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) : Prop := ∃ K, NLe β r x K
def MemPowerMulHolomorphic (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (a : ℤ) : Prop :=
  ∃ y ∈ HolomorphicFunctions β r, x = sK m CC ^ a * ik y
def dg (I : Fin (m + 1) →₀ ℕ) : ℕ := ∑ j : Fin m, I j.succ
def Ord (x : LeafSeriesFractionField m CC) (a : ℤ) (i : ℕ) : Prop := ∃ (B : ℕ) (g : PS m CC), x * sK m CC ^ B = ik g ∧
  ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → (I 0 : ℤ) < B + a → MvPowerSeries.coeff I g = 0
def Van (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) (n : ℤ) (i : ℕ) : Prop := ∃ (B : ℕ) (g : PS m CC),
  x * sK m CC ^ B = ik g ∧
  ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → ∑ j, w j * (I j : ℤ) < B + n → MvPowerSeries.coeff I g = 0
def MemLocalizedIdealPower (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (i : ℕ) : Prop :=
  MemLocalizationAwayS β r x ∧ ∀ a, Ord x a i
def MemPowerMulHolomorphicModIdeal (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (a : ℤ) (i : ℕ) : Prop :=
  ∃ z, MemLocalizedIdealPower β r z i ∧ MemPowerMulHolomorphic β r (x - z) a
def NormLeModIdealPower (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (i : ℕ) (x : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ z, MemLocalizedIdealPower β r z i ∧ NLe β r (x - z) K
def EventuallyForAllEpsilon (Q : ℝ → ℕ → Prop) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N, N0 ≤ N → Q ε N
def CauchyCondition (Q : ℝ → ℕ → ℕ → Prop) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N N', N0 ≤ N → N0 ≤ N' → Q ε N N'
def HasNearComponents (β0 β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (K ε : ℝ) (f0 f1 : PS m CC) : Prop :=
  ∃ (T : Finset (Fin (m + 1) → Fin h → ℤ_[p])) (g g' : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
    f0 = ∑ a ∈ T, br β0 a * g a ∧ f1 = ∑ a ∈ T, br β1 a * g' a ∧ ∀ a ∈ T, HasGaussNormLe r (g a) K ∧ HasGaussNormLe r (g' a - g a) ε
def Lin (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : Prop :=
  ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)
def Tate (f : padicComplexPowerSeries p h) : Prop := ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r
def Far (Γ : Finset CC) (μ : ℝ) : Prop := ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → μ < ‖γ - γ'‖
structure Tau (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) {q : ℕ}
    (χ : Fin q → AddChar (Fin h → ℤ_[p]) CC) (τ : Fin q → LeafSeriesFractionField m CC → LeafSeriesFractionField m CC) : Prop where
  triv : ∀ t a, r 0 * ‖β 0 a‖ < expConvergenceRadius p → χ t a = 1
  val : ∀ t a (g : PS m CC), MvPowerSeries.IsRestricted r g →
    τ t (ik (br β a * g)) = ik (MvPowerSeries.C (χ t (a 0)) * (br β a * g))
  add : ∀ t x y, MemLocalizationAwayS β r x → MemLocalizationAwayS β r y → τ t (x + y) = τ t x + τ t y
  mul : ∀ t x y, MemLocalizationAwayS β r x → MemLocalizationAwayS β r y → τ t (x * y) = τ t x * τ t y
  os : ∀ t x, MemLocalizationAwayS β r x → MemLocalizationAwayS β r (τ t x)
  der : ∀ t (w : Fin (m + 1) → ℤ) x, MemLocalizationAwayS β r x → τ t (EulerDerivationFractionField w x) = EulerDerivationFractionField w (τ t x)
  ord : ∀ x a i, MemLocalizationAwayS β r x → (MemPowerMulHolomorphicModIdeal β r x a i ↔ ∀ t, Ord (τ t x) a i)
  dense : ∀ (c : Fin q → PS m CC) (n : ℤ) (i : ℕ), ∃ y ∈ HolomorphicFunctions β r, ∀ t, Ord (τ t (ik y) - ik (c t)) n i

structure UltrametricBound (CC : Type) [NontriviallyNormedField CC] {V : Type} [AddCommGroup V] [Module CC V]
    (B : V → ℝ → Prop) : Prop where
  mono : ∀ x K K', B x K → K ≤ K' → B x K'
  add : ∀ x y K, B x K → B y K → B (x + y) K
  smul : ∀ (c : CC) x K, B x K → B (c • x) (‖c‖ * K)
  zero : ∀ K, 0 ≤ K → B 0 K
end Ring

section Leaf
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

structure StD (r : Fin (m + 1) → ℝ) (hh : Fin R → PS m CC) (U : Fin f → Fin R → PS m CC) : Prop where
  rg : Rg L.β r
  w0 : L.w 0 = 1
  holT : ∀ i j, L.T i j ∈ HolomorphicFunctions L.β r
  hold : ∀ i, L.d i ∈ HolomorphicFunctions L.β r
  holρ : ∀ k i, L.ρ k i ∈ HolomorphicFunctions L.β r
  coeffHolomorphic : ∀ i, hh i ∈ HolomorphicFunctions L.β r
  holU : ∀ k i, U k i ∈ HolomorphicFunctions L.β r
  auxiliaryDerivationDatum : ∀ i, WeightedEulerOperator L.w (L.d i) = ∑ l, L.d l * L.T l i
  dρ : ∀ k, ∑ i, L.d i * L.ρ k i = 0
  ρth : ∀ k, ∃ c : PS m CC, ∀ i, WeightedEulerOperator L.w (L.ρ k i) + ∑ l, L.T i l * L.ρ k l = c * L.ρ k i
  hd : ∑ i, hh i * L.d i = MvPowerSeries.X 0
  hU : ∀ k l, ∑ i, U k i * L.ρ l i = if l = k then MvPowerSeries.X 0 else 0
def ExistsDiscData (r : Fin (m + 1) → ℝ) : Prop := ∃ hh U, StD L r hh U
def Cond (μ : ℝ) (r : Fin (m + 1) → ℝ) : Prop :=
  0 < μ ∧ 1 ≤ μ * r 0 ∧ ∀ (i : Fin m) a, ‖(L.w i.succ : CC) * L.β i.succ a‖ * r i.succ ≤ μ * r 0
def mn (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) : LeafSeriesFractionField m CC := ψ i * L.dK j - ψ j * L.dK i
def IsCocycleWithLocalizedMinors (r : Fin (m + 1) → ℝ) (ψ : Fin R → LeafSeriesFractionField m CC) : Prop := ψ ∈ L.W1 ∧ ∃ K, L.Bd r ψ K
def MinorsMemPowerMulHolomorphic (r : Fin (m + 1) → ℝ) (ψ : Fin R → LeafSeriesFractionField m CC) (a : ℤ) : Prop := ∀ i j, MemPowerMulHolomorphic L.β r (mn L ψ i j) a
def nr (hh : Fin R → PS m CC) (ψ : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC :=
  fun j => (sK m CC)⁻¹ * ∑ i, ik (hh i) * mn L ψ j i
def pj (U : Fin f → Fin R → PS m CC) (x : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC :=
  fun j => x j - (sK m CC)⁻¹ * ∑ k, (∑ i, x i * ik (L.ρ k i)) * ik (U k j)
def GrK (r : Fin (m + 1) → ℝ) (μ : ℝ) (γ : CC) (ψ : Fin R → LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ψ ∈ L.W1 ∧ ∀ k : ℕ, L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ) ^ k) ψ) (K * μ ^ k)
def Gens (r : Fin (m + 1) → ℝ) (μ : ℝ) {q : ℕ} (v : Fin q → Fin R → LeafSeriesFractionField m CC) (γ : Fin q → CC) : Prop :=
  (∀ k, v k ∈ L.GrowthSpace r μ (γ k)) ∧ ∀ ψ, IsCocycleWithLocalizedMinors L r ψ → ∃ c : Fin q → LeafSeriesFractionField m CC, (∀ k, MemLocalizationAwayS L.β r (c k)) ∧
    ψ - ∑ k, c k • v k ∈ L.W0
def Split (r : Fin (m + 1) → ℝ) (μ : ℝ) : Prop := ∃ (Γ : Finset CC) (l : ℕ), ∀ ψ ∈ L.W1, ∀ a : ℤ, MinorsMemPowerMulHolomorphic L r ψ a →
  ∃ φ : CC → Fin R → LeafSeriesFractionField m CC, (∀ γ ∈ Γ, φ γ ∈ L.GrowthSpace r μ γ ∧ MinorsMemPowerMulHolomorphic L r (φ γ) (a - l)) ∧ ψ - ∑ γ ∈ Γ, φ γ ∈ L.W0
def HasHorizontalCoordinates (r : Fin (m + 1) → ℝ) : Prop := ∃ (q : ℕ) (Φ : (Fin R → LeafSeriesFractionField m CC) → Fin q → LeafSeriesFractionField m CC) (a0 : ℕ),
  (∀ ψ φ, IsCocycleWithLocalizedMinors L r ψ → IsCocycleWithLocalizedMinors L r φ → Φ (ψ + φ) = Φ ψ + Φ φ) ∧
  (∀ ψ, IsCocycleWithLocalizedMinors L r ψ → (∀ c : CC, Φ ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ) = (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • Φ ψ) ∧
    (∀ j, Φ ((ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • ψ) = (ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • Φ ψ) ∧
    (∀ k, Φ (L.na ψ) k = (sK m CC)⁻¹ * EulerDerivationFractionField L.w (Φ ψ k)) ∧
    ∀ (a : ℤ) (i : ℕ), ((∀ j l, MemPowerMulHolomorphicModIdeal L.β r (mn L ψ j l) a i) → ∀ k, Ord (Φ ψ k) (a - a0) i) ∧
      ((∀ k, Ord (Φ ψ k) a i) → ∀ j l, MemPowerMulHolomorphicModIdeal L.β r (mn L ψ j l) (a - a0) i)) ∧
  ∀ (n : ℤ) (i : ℕ) (k : Fin q), ∃ y, IsCocycleWithLocalizedMinors L r y ∧ ∀ l, Ord (Φ y l - if l = k then 1 else 0) n i
def ism (y : L.Iso) (ψ : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC := fun i => ∑ l, y.γK (ψ l) * ik (y.J' l i)
end Leaf

variable (p : ℕ) [Fact p.Prime]

def Uniq_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ),
    Rg β r →
    (∀ (y : Fin (m + 1) → CC) (κ : ℝ), 0 ≤ κ → κ < 1 → (∀ i, r i * ‖y i‖ ≤ κ * expConvergenceRadius p) →
      HasGaussNormLe r (ex y) 1 ∧ HasGaussNormLe r (ex y - 1) κ) ∧
    (∃ k : ℕ, ∀ i a, r i * ‖β i ((p : ℤ_[p]) ^ k • a)‖ < expConvergenceRadius p) ∧ (∃ Ξ, Sys β r Ξ) ∧ ∀ Ξ, Sys β r Ξ →
      (∀ (g0 : PS m CC) (K : ℝ), 0 ≤ K → HLe β r g0 K → ∃ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC,
        g0 = ∑ a ∈ Fintype.piFinset Ξ, br β a * g a ∧ ∀ a, HasGaussNormLe r (g a) K) ∧
      ∀ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC, (∀ a ∈ Fintype.piFinset Ξ, MvPowerSeries.IsRestricted r (g a)) →
        ∑ a ∈ Fintype.piFinset Ξ, br β a * g a = 0 → ∀ a ∈ Fintype.piFinset Ξ, g a = 0

def Norm_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ),
    Rg β r →
    (∀ (x : LeafSeriesFractionField m CC) (K : ℝ) (A : ℕ) (g : PS m CC), 0 ≤ K → NLe β r x K → x * sK m CC ^ A = ik g → g ∈ HolomorphicFunctions β r →
      HLe β r g (K * r 0 ^ A)) ∧
    (∀ x : LeafSeriesFractionField m CC, (∀ ε : ℝ, 0 < ε → NLe β r x ε) → x = 0) ∧
    (∀ (i : ℕ) (x : LeafSeriesFractionField m CC), (∀ ε : ℝ, 0 < ε → NormLeModIdealPower β r i x ε) → MemLocalizedIdealPower β r x i) ∧
    (∀ (i : ℕ) (a : ℤ) (x : ℕ → LeafSeriesFractionField m CC), (∀ N, MemPowerMulHolomorphicModIdeal β r (x N) a i) →
      CauchyCondition (fun ε N N' => NLe β r (x N - x N') ε) → ∃ y, MemPowerMulHolomorphic β r y a ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε) ∧
    ∀ (a : ℤ) (x : ℕ → LeafSeriesFractionField m CC), (∀ N, MemLocalizationAwayS β r (x N)) → CauchyCondition (fun ε N N' => NLe β r (x N - x N') ε) →
      (∀ i, ∃ y, MemPowerMulHolomorphicModIdeal β r y a i ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε) →
      ∃ y, MemPowerMulHolomorphic β r y a ∧ EventuallyForAllEpsilon fun ε N => NLe β r (x N - y) ε

def Tau_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ),
    Rg β r → ∃ (q : ℕ) (χ : Fin q → AddChar (Fin h → ℤ_[p]) CC) (τ : Fin q → LeafSeriesFractionField m CC → LeafSeriesFractionField m CC), Tau β r χ τ

def PolydiscRestrictionProperties : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (io : ℂ_[p] →+* CC) (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (r : Fin (m + 1) → ℝ) (f : padicComplexPowerSeries p h), (∀ x, ‖io x‖ = ‖x‖) → Lin io β → Rg β r → Tate f →
    (∃ (T : Finset (Fin (m + 1) → Fin h → ℤ_[p])) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
      (∀ a ∈ T, MvPowerSeries.IsRestricted r (g a)) ∧ onL io β f = ∑ a ∈ T, br β a * g a ∧
      ∀ (χ : AddChar (Fin h → ℤ_[p]) CC) (ζ : Fin h → ℂ_[p]), (∀ a, r 0 * ‖β 0 a‖ < expConvergenceRadius p → χ a = 1) →
        (∀ l, χ (Pi.single l 1) = io (ζ l)) →
        onL io β (shift p ζ f) = ∑ a ∈ T, MvPowerSeries.C (χ (a 0)) * (br β a * g a)) ∧
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, Lin io β1 →
      (∀ i a, ‖β1 i a - β i a‖ ≤ η) → HasNearComponents β β1 r K ε (onL io β f) (onL io β1 f)

def Run_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (μ : ℝ),
    ‖(p : CC)‖ = (p : ℝ)⁻¹ → 0 < μ →
    (∀ (Γ : Finset CC) (P Q : Polynomial CC) (B B' : ℝ), 0 ≤ B → 0 ≤ B' → PLe Γ μ P B →
      (PLe Γ μ Q B → PLe Γ μ (P + Q) B) ∧ (PLe Γ μ Q B' → PLe Γ μ (P * Q) (B * B')) ∧
      PLe Γ μ (Polynomial.derivative P) (B / μ) ∧
      ∀ Γ' : Finset CC, (∀ γ' ∈ Γ', ∃ γ ∈ Γ, ‖γ' - γ‖ ≤ μ) → PLe Γ' μ P B) ∧
    (∀ (Γ : Finset CC) (P : Polynomial CC), ∃ B : ℝ, 0 ≤ B ∧ PLe Γ μ P B) ∧
    (∀ Γ : Finset CC, ∃ Γ' : Finset CC, Γ' ⊆ Γ ∧ Far Γ' μ ∧ ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ‖γ - γ'‖ ≤ μ) ∧
    ∀ (Γ Γ' : Finset CC) (ε : ℝ), (∀ γ ∈ Γ, ∀ γ' ∈ Γ', μ < ‖γ - γ'‖) → 0 < ε →
      ∃ P : Polynomial CC, PLe Γ μ (P - 1) ε ∧ PLe Γ' μ P ε

def Alg_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (m q i : ℕ) (w : Fin (m + 1) → ℤ)
    (e : (Fin q → LeafSeriesFractionField m CC) → (Fin q → LeafSeriesFractionField m CC) → Prop), w 0 = 1 → (∀ j : Fin m, w j.succ ≤ 0) →
    (∀ x y x' y', e x y → e x' y' → e (x + x') (y + y')) →
    (∀ x y, e x y → (∀ k, ∃ a, Ord (x k) a i ∧ Ord (y k) a i) ∧
      (∀ c : CC, e ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • x) ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • y)) ∧
      (∀ j, e ((ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • x) ((ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • y)) ∧
      e ((sK m CC)⁻¹ • x) ((sK m CC)⁻¹ • y) ∧
      e (fun k => (sK m CC)⁻¹ * EulerDerivationFractionField w (x k)) (fun k => (sK m CC)⁻¹ * EulerDerivationFractionField w (y k)) ∧
      ((∀ k, Van w (x k) 0 i) → ∀ k, Van w (y k) 0 i)) →
    (∀ (n : ℤ) (k : Fin q), ∃ x y, e x y ∧ ∀ l, Ord (x l - if l = k then 1 else 0) n i) →
    ∀ x y (a : ℤ), e x y → (∀ k, Ord (x k) a i) → ∀ k, Ord (y k) a i

def Cone_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (V : Type)
    [AddCommGroup V] [Module CC V] (B : V → ℝ → Prop) (A : Module.End CC V) (Γ : Finset CC) (μ : ℝ),
    ‖(p : CC)‖ = (p : ℝ)⁻¹ → 0 < μ → UltrametricBound CC B → Far Γ μ →
    (∃ K0 : ℝ, ∀ (P : Polynomial CC) (B0 : ℝ) (x : V) (K : ℝ), PLe Γ μ P B0 → B x K →
      B (Polynomial.aeval A P x) (K0 * B0 * K)) →
    (∃ C : ℝ, ∀ (x : V) (K : ℝ), 0 ≤ K → B x K → ∃ φ : CC → V, (∀ ε : ℝ, 0 < ε → B (x - ∑ γ ∈ Γ, φ γ) ε) ∧
      ∀ γ ∈ Γ, ∀ k : ℕ, B (Polynomial.aeval A ((Polynomial.X - Polynomial.C γ) ^ k) (φ γ)) (C * K * μ ^ k)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q q' : ℕ) (y : Fin q → CC) (z : Fin q → ℕ → V) (c : Fin q' → CC) (o : Fin q' → V),
      (∀ i i', i ≠ i' → μ < ‖y i - y i'‖) → (∀ i, ∃ K : ℝ, ∀ k : ℕ, B (z i k) (K * μ ^ k)) →
      (∀ i k (K : ℝ), 0 ≤ K → B (z i k) K → B (z i (k + 1) - (A (z i k) - y i • z i k)) (δ * K)) →
      (∀ j, ∃ K : ℝ, ∀ k : ℕ, B (Polynomial.aeval A ((Polynomial.X - Polynomial.C (c j)) ^ k) (o j)) (K * μ ^ k)) →
      (∀ i j, μ < ‖c j - y i‖) → (∀ ε : ℝ, 0 < ε → B (∑ i, z i 0 - ∑ j, o j) ε) →
      ∀ i (ε : ℝ), 0 < ε → B (z i 0) ε

def Base_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ)
    (hh : Fin R → PS m CC) (U : Fin f → Fin R → PS m CC), StD L r hh U →
    (∃ A : Module.End CC (Fin R → LeafSeriesFractionField m CC), (∀ ψ, A ψ = L.na ψ) ∧ (∀ P ψ, Polynomial.aeval A P ψ = L.pol P ψ) ∧
      ∀ (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC), c • ψ = (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ) ∧
    (∀ ψ, ψ ∈ L.W1 ↔ ∀ k, ∑ i, ψ i * ik (L.ρ k i) = 0) ∧ (∀ ψ, ψ ∈ L.W0 ↔ ∀ i j, mn L ψ i j = 0) ∧
    L.dK ≠ 0 ∧ L.W0 ≤ L.W1 ∧ Module.finrank (LeafSeriesFractionField m CC) L.W1 + f = R ∧ L.LeafThetaConnection L.dK = 0 ∧
    (∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1) ∧ (∀ ψ ∈ L.W0, L.LeafThetaConnection ψ ∈ L.W0) ∧
    (∀ ψ i j, mn L (L.LeafThetaConnection ψ) i j = EulerDerivationFractionField L.w (mn L ψ i j) -
      ∑ l, (ik (L.T l i) * mn L ψ l j + ik (L.T l j) * mn L ψ i l)) ∧
    (∀ ψ, (∀ ε : ℝ, 0 < ε → L.Bd r ψ ε) → ψ ∈ L.W0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ (∀ x K, NLe L.β r x K → NLe L.β r (EulerDerivationFractionField L.w x) (C * K)) ∧
      ∀ ψ K, (L.Bd r ψ K → L.Bd r (L.na ψ) (C * K) ∧ ∀ j, NLe L.β r (nr L hh ψ j) (C * K)) ∧
        ((∀ j, NLe L.β r (ψ j) K) → L.Bd r ψ (C * K) ∧ ∀ j, NLe L.β r (pj L U ψ j) (C * K))) ∧
    (∀ ψ, ψ - nr L hh ψ ∈ L.W0 ∧ pj L U ψ ∈ L.W1 ∧ (ψ ∈ L.W1 → pj L U ψ = ψ) ∧
      pj L U ψ = ∑ j, ψ j • pj L U (Pi.single j 1)) ∧
    (∀ ψ, (∃ K, L.Bd r ψ K) ↔ ∃ a, MinorsMemPowerMulHolomorphic L r ψ a) ∧
    (∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r), MinorsMemPowerMulHolomorphic L r ψ 0) ∧ ∀ ψ ∈ L.W1, MinorsMemPowerMulHolomorphic L r ψ 1 → ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)

def Mul_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (μ : ℝ),
    ExistsDiscData L r → Cond L μ r → ∀ (γ : CC) (v : Fin R → LeafSeriesFractionField m CC) (K : ℝ), 0 ≤ K → GrK L r μ γ v K →
    (∀ (a : Fin (m + 1) → Fin h → ℤ_[p]) (g : PS m CC) (K' : ℝ) (B : ℕ), HasGaussNormLe r g K' →
      GrK L r μ (γ + L.β 0 (a 0)) (((sK m CC)⁻¹ ^ B * ik (br L.β a * g)) • v) (K' / r 0 ^ B * K)) ∧
    (∀ γ', ‖γ' - γ‖ ≤ μ → GrK L r μ γ' v K) ∧
    (∀ v', GrK L r μ γ v' K → GrK L r μ γ (v + v') K) ∧
    ∀ (P : Polynomial CC) (B0 : ℝ), PLe {γ} μ P B0 → GrK L r μ γ (L.pol P v) (B0 * K)

def Th_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (μ : ℝ),
    ExistsDiscData L r → Cond L μ r →
    (Split L r μ → ∃ (q : ℕ) (v : Fin q → Fin R → LeafSeriesFractionField m CC) (γ : Fin q → CC), Gens L r μ v γ) ∧
    ∀ (q : ℕ) (v : Fin q → Fin R → LeafSeriesFractionField m CC) (γ : Fin q → CC), Gens L r μ v γ →
    (∃ Γ : Finset CC, Far Γ μ ∧ L.Acts r Γ μ ∧ ∃ C : ℝ, ∀ ψ ∈ L.W1, ∀ K : ℝ, 0 ≤ K → L.Bd r ψ K →
      ∃ φ : CC → Fin R → LeafSeriesFractionField m CC, ψ - ∑ γ' ∈ Γ, φ γ' ∈ L.W0 ∧ ∀ γ' ∈ Γ, GrK L r μ γ' (φ γ') (C * K)) ∧
    (∀ x, L.GrowthClassSpan r μ x = L.W0 ⊔ Submodule.span (LeafSeriesFractionField m CC) (v '' {k | Near (L.β 0) μ x (γ k)})) ∧
    L.W1 = L.W0 ⊔ Submodule.span (LeafSeriesFractionField m CC) (Set.range v) ∧
    (∀ x, ∀ ψ ∈ L.GrowthClassSpan r μ x, L.LeafThetaConnection ψ ∈ L.GrowthClassSpan r μ x) ∧
    ∀ XX : Finset CC, (∀ x ∈ XX, ∀ x' ∈ XX, Near (L.β 0) μ x x' → x = x') →
      (∀ φ : CC → Fin R → LeafSeriesFractionField m CC, (∀ x ∈ XX, φ x ∈ L.GrowthClassSpan r μ x) → ∑ x ∈ XX, φ x ∈ L.W0 → ∀ x ∈ XX, φ x ∈ L.W0) ∧
      Module.finrank (LeafSeriesFractionField m CC) (L.W0 ⊔ ⨆ x ∈ XX, L.GrowthClassSpan r μ x : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC)) =
        1 + ∑ x ∈ XX, (Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) - 1)

def Pole_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (μ : ℝ)
    (Γ : Finset CC), ExistsDiscData L r → 0 < μ → (∀ j : Fin m, L.w j.succ ≤ 0) → HasHorizontalCoordinates L r → L.Acts r Γ μ →
    ∃ l : ℕ, ∀ P : ℕ → Polynomial CC, CauchyCondition (fun ε N N' => PLe Γ μ (P N - P N') ε) →
      EventuallyForAllEpsilon (fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε) → ∀ ψ ∈ L.W1, ∀ a : ℤ, MinorsMemPowerMulHolomorphic L r ψ a →
      ∃ φ ∈ L.W1, MinorsMemPowerMulHolomorphic L r φ (a - l) ∧ EventuallyForAllEpsilon fun ε N => L.Bd r (L.pol (P N) ψ - φ) ε

def Spl_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (μ : ℝ)
    (Γ : Finset CC), ExistsDiscData L r → 0 < μ → (∀ j : Fin m, L.w j.succ ≤ 0) → HasHorizontalCoordinates L r → L.Acts r Γ μ → Split L r μ

def Res_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (h R f : ℕ) (L : LeafModule₂ p CC 0 h R f) (r r' : Fin 1 → ℝ) (μ : ℝ),
    ExistsDiscData L r' → HasHorizontalCoordinates L r' → Gen L.β r → r 0 ≤ r' 0 → Cond L μ r →
    ∀ (q : ℕ) (v : Fin q → Fin R → LeafSeriesFractionField 0 CC) (γ : Fin q → CC), Gens L r' μ v γ → ExistsDiscData L r ∧ Gens L r μ v γ

def Tr_Cut : Prop := ∀ (CC CC' : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] [NontriviallyNormedField CC'] [IsUltrametricDist CC'] [CompleteSpace CC']
    [IsAlgClosed CC'] [CharZero CC'] (m m' h R f : ℕ) (L : LeafModule₂ p CC m h R f) (L' : LeafModule₂ p CC' m' h R f)
    (r : Fin (m + 1) → ℝ) (r' : Fin (m' + 1) → ℝ) (μ : ℝ) (φ0 : CC →+* CC') (φ : PS m CC →+* PS m' CC'),
    ExistsDiscData L r → ExistsDiscData L' r' → Cond L μ r → Cond L' μ r' → r' 0 = r 0 → (∀ x, ‖φ0 x‖ = ‖x‖) →
    (∀ a, L'.β 0 a = φ0 (L.β 0 a)) → φ (MvPowerSeries.X 0) = MvPowerSeries.X 0 →
    (∀ c, φ (MvPowerSeries.C c) = MvPowerSeries.C (φ0 c)) → (∀ g, φ (WeightedEulerOperator L.w g) = WeightedEulerOperator L'.w (φ g)) →
    (∀ g K, HLe L.β r g K → HLe L'.β r' (φ g) K) → (∀ i j, L'.T i j = φ (L.T i j)) →
    (∀ i, L'.d i = φ (L.d i)) → (∀ k i, L'.ρ k i = φ (L.ρ k i)) →
    ∀ (q : ℕ) (v : Fin q → Fin R → LeafSeriesFractionField m CC) (γ : Fin q → CC), Gens L r μ v γ →
    (∃ v' : Fin q → Fin R → LeafSeriesFractionField m' CC', Gens L' r' μ v' fun k => φ0 (γ k)) ∧
    ∀ x, Module.finrank (LeafSeriesFractionField m' CC') (L'.GrowthClassSpan r' μ (φ0 x)) = Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x)

def Iso_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (μ : ℝ),
    ExistsDiscData L r → Cond L μ r → ∀ y : L.Iso, (∀ i : Fin m, ‖y.a i.succ‖ * r i.succ ≤ μ * r 0) → ∀ x,
    (∀ ψ, ism L y ψ ∈ L.GrowthClassSpan r μ (y.map x) ↔ ψ ∈ L.GrowthClassSpan r μ x) ∧
    Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ (y.map x)) = Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x)

def J_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (h R f : ℕ) (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (r : Fin 1 → ℝ) (K δ : ℝ),
    Rg β r → 0 < δ → ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ (L0 L1 : LeafModule₂ p CC 0 h R f) (hh0 hh1 : Fin R → PS 0 CC)
      (U0 U1 : Fin f → Fin R → PS 0 CC), L0.β = β → StD L0 r hh0 U0 → StD L1 r hh1 U1 →
      (∀ i a, ‖L1.β i a - β i a‖ ≤ η) → (∀ i j, HasNearComponents β L1.β r K ε (L0.T i j) (L1.T i j)) →
      (∀ i, HasNearComponents β L1.β r K ε (L0.d i) (L1.d i) ∧ HasNearComponents β L1.β r K ε (hh0 i) (hh1 i)) →
      (∀ k i, HasNearComponents β L1.β r K ε (L0.ρ k i) (L1.ρ k i) ∧ HasNearComponents β L1.β r K ε (U0 k i) (U1 k i)) →
      ∃ (j : (Fin R → LeafSeriesFractionField 0 CC) → Fin R → LeafSeriesFractionField 0 CC) (C : ℝ), ∀ ψ, IsCocycleWithLocalizedMinors L1 r ψ → IsCocycleWithLocalizedMinors L0 r (j ψ) ∧
        (∀ ψ', IsCocycleWithLocalizedMinors L1 r ψ' → j (ψ + ψ') = j ψ + j ψ') ∧
        (∀ g : PS 0 CC, MvPowerSeries.IsRestricted r g → j ((ik g : LeafSeriesFractionField 0 CC) • ψ) = (ik g : LeafSeriesFractionField 0 CC) • j ψ) ∧
        (j ψ ∈ L0.W0 ↔ ψ ∈ L1.W0) ∧ ∀ K' : ℝ, 0 ≤ K' → (L1.Bd r ψ K' → L0.Bd r (j ψ) (C * K')) ∧
          (L0.Bd r (j ψ) K' → L0.Bd r (j (L1.na ψ) - L0.na (j ψ)) (δ * K'))

def Dle_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (h R f : ℕ) (L0 : LeafModule₂ p CC 0 h R f) (r : Fin 1 → ℝ) (μ K : ℝ)
    (q : ℕ) (v : Fin q → Fin R → LeafSeriesFractionField 0 CC) (γ : Fin q → CC), ExistsDiscData L0 r → Cond L0 μ r → Gens L0 r μ v γ →
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ (L1 : LeafModule₂ p CC 0 h R f) (hh0 hh1 : Fin R → PS 0 CC)
      (U0 U1 : Fin f → Fin R → PS 0 CC), StD L0 r hh0 U0 → StD L1 r hh1 U1 →
      (∀ i a, ‖L1.β i a - L0.β i a‖ ≤ η) → (∀ i j, HasNearComponents L0.β L1.β r K ε (L0.T i j) (L1.T i j)) →
      (∀ i, HasNearComponents L0.β L1.β r K ε (L0.d i) (L1.d i) ∧ HasNearComponents L0.β L1.β r K ε (hh0 i) (hh1 i)) →
      (∀ k i, HasNearComponents L0.β L1.β r K ε (L0.ρ k i) (L1.ρ k i) ∧ HasNearComponents L0.β L1.β r K ε (U0 k i) (U1 k i)) →
      ∀ (q1 : ℕ) (v1 : Fin q1 → Fin R → LeafSeriesFractionField 0 CC) (γ1 : Fin q1 → CC), Gens L1 r μ v1 γ1 →
      ∀ x, Module.finrank (LeafSeriesFractionField 0 CC) (L1.GrowthClassSpan r μ x) = Module.finrank (LeafSeriesFractionField 0 CC) (L0.GrowthClassSpan r μ x)

def Tan_Cut : Prop := ∀ (M : Dat p) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ), M.IsPt c b w → M.Tan G.io (M.bt G c b) (Fin.cons 1 w)

def St_Cut : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] (io : ℂ_[p] →+* CC) (m : ℕ)
    (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ) (r : Fin (m + 1) → ℝ),
    M.Tan io β w → (∀ j : Fin m, w j.succ ≠ 1) → Gen β r → ExistsDiscData (M.lf io β w) r

def NearLinesDataNear : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] (io : ℂ_[p] →+* CC)
    (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ) (r : Fin 1 → ℝ), M.Tan io β w → Gen β r →
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ β1 : Fin 1 → (Fin M.h → ℤ_[p]) → CC, M.Tan io β1 w →
      (∀ i a, ‖β1 i a - β i a‖ ≤ η) → ∃ (hh0 hh1 : Fin M.R → PS 0 CC) (U0 U1 : Fin M.f → Fin M.R → PS 0 CC),
      StD (M.lf io β w) r hh0 U0 ∧ StD (M.lf io β1 w) r hh1 U1 ∧
      (∀ i j, HasNearComponents β β1 r K ε ((M.lf io β w).T i j) ((M.lf io β1 w).T i j)) ∧
      (∀ i, HasNearComponents β β1 r K ε ((M.lf io β w).d i) ((M.lf io β1 w).d i) ∧ HasNearComponents β β1 r K ε (hh0 i) (hh1 i)) ∧
      ∀ k i, HasNearComponents β β1 r K ε ((M.lf io β w).ρ k i) ((M.lf io β1 w).ρ k i) ∧ HasNearComponents β β1 r K ε (U0 k i) (U1 k i)

def Chart_Cut : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] (io : ℂ_[p] →+* CC) (m : ℕ)
    (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ) (r : Fin (m + 1) → ℝ),
    M.Tan io β w → ExistsDiscData (M.lf io β w) r →
    (∀ ζ : Fin M.h → ℂ_[p], (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) →
      ∃ wt : Fin M.n → ℤ, (M.lfF (shift p ζ) io β w).Loc wt) → HasHorizontalCoordinates (M.lf io β w) r

def NormOfUniqueness : Prop := Uniq_Cut p → Norm_Cut p
def TranslationOfUniqueness : Prop := Uniq_Cut p → Tau_Cut p
def PolydiscRestrictionOfUniqueness : Prop := Uniq_Cut p → PolydiscRestrictionProperties p
def LeafBasicFactsOfNorm : Prop := Norm_Cut p → Base_Cut p
def MultiplicationOfParts : Prop := Base_Cut p → Run_Cut p → Mul_Cut p
def BTh : Prop := Base_Cut p → Run_Cut p → Mul_Cut p → Th_Cut p
def PoleBoundOfParts : Prop := Norm_Cut p → Base_Cut p → Run_Cut p → Alg_Cut → Pole_Cut p
def SplittingOfParts : Prop := Base_Cut p → Run_Cut p → Pole_Cut p → Spl_Cut p
def BRes : Prop := Norm_Cut p → Base_Cut p → Mul_Cut p → Res_Cut p
def BTr : Prop := Base_Cut p → Th_Cut p → Tr_Cut p
def IsomorphismOfParts : Prop := Base_Cut p → Mul_Cut p → Iso_Cut p
def ConeOfIndicatorApprox : Prop := Run_Cut p → Cone_Cut p
def ComponentComparisonOfParts : Prop := Uniq_Cut p → Norm_Cut p → Base_Cut p → J_Cut p
def DeformationInequalityOfParts : Prop := Uniq_Cut p → Base_Cut p → Run_Cut p → Mul_Cut p → Th_Cut p → Cone_Cut p → J_Cut p → Dle_Cut p
def BSt : Prop := Uniq_Cut p → PolydiscRestrictionProperties p → St_Cut p
def BCd : Prop := Uniq_Cut p → PolydiscRestrictionProperties p → NearLinesDataNear p
def BChart : Prop := Uniq_Cut p → Tau_Cut p → PolydiscRestrictionProperties p → Base_Cut p → Chart_Cut p
def ClassesOnLineOfParts : Prop := Base_Cut p → St_Cut p → Chart_Cut p → Spl_Cut p → Th_Cut p → Res_Cut p → Iso_Cut p → ClassesStatement p
def BaseChangeOfParts : Prop := St_Cut p → Chart_Cut p → Spl_Cut p → Th_Cut p → Tr_Cut p → ClassesStatement p → BaseChangeStatement p
def BaseExtensionLemmaOfParts : Prop := Base_Cut p → St_Cut p → Chart_Cut p → Spl_Cut p → Th_Cut p → Tr_Cut p → Iso_Cut p →
  ClassesStatement p → ThickLeafAuxiliaryLemma p
def DiscDeformationStatementOfParts : Prop := Tan_Cut p → St_Cut p → Chart_Cut p → Spl_Cut p → Th_Cut p → NearLinesDataNear p → Dle_Cut p →
  ClassesStatement p → ThickLeafTheorem p → ThickLeafPointLemma p

end
end AbsoluteGrothendieck.DiscClassDeformation
