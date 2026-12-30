import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter PowerSeries
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver)
open scoped Pointwise
section
variable {p : ℕ} (X : S.CharPTower p) (V : Subgroup X.F) {I : Type} (S : I → ValuationSubring X.E)
def IsRegularFormAt (W : ValuationSubring X.E) (m : X.E) : Prop := ∀ s, X.IsParameterAtPlace W s → m / X.d s ∈ W
def LogFormsWithPolesInOrbits (U : Subgroup X.F) : Set X.E := {m | (∃ f, X.IsFixedBySubgroup₆ V f ∧ m = X.d f / f) ∧ ∀ W, PlaceCondition X U S W → IsRegularFormAt X W m}
def HasTwoPoleForms : Prop := PlacesInDistinctOrbits X ⊤ S ∧ ∀ (U : OpenSubgroup X.F) i j (γ δ : X.F), PlacesInDistinctOrbits X U ![γ • S i, δ • S j] → ∃ m ∈ LogFormsWithPolesInOrbits X U ![γ • S i, δ • S j] U, ¬ IsRegularFormAt X (γ • S i) m
def IsDualToPair (A B : ValuationSubring X.E) (m : X.E) : Prop := ∀ W s, X.IsParameterAtPlace W s → PlaceCondition X V ![A, B] W → ∃ f : PowerSeries X.k, (∀ N, (m / X.d s - Polynomial.aeval s (trunc N f)) / s ^ N ∈ W) ∧
  ∀ n φ c a b, X.HasPolarPartOnOrbit V W (s⁻¹ ^ (n + 1)) φ c → X.HasValueAtPlace₈ A φ a → X.HasValueAtPlace₈ B φ b → a - b = coeff n f
def GluingAutomorphismCondition (σ : X.k ≃+* X.k) : Prop := ∀ n (m : Fin n → X.E) (P : MvPolynomial (Fin n) X.k) e, (∀ i, m i ∈ LogFormsWithPolesInOrbits X V S ⊤) → P.IsHomogeneous e → MvPolynomial.aeval m P = 0 → MvPolynomial.aeval m (P.map σ.toRingHom) = 0
def AreGluedPlaces (σ : X.k ≃+* X.k) (W W' : ValuationSubring X.E) : Prop := PlaceCondition X ⊤ S W ∧ PlaceCondition X ⊤ S W' ∧ ∃ s s', ∃ c ≠ 0, X.IsParameterAtPlace W s ∧ X.IsParameterAtPlace W' s' ∧ ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ a, X.HasValueAtPlace₈ W (m / X.d s) a → X.HasValueAtPlace₈ W' (m / X.d s') (c * σ a)
def wr (m m' : X.E) : X.E := m * X.d m' - m' * X.d m
variable (o : I) (x : ℕ)
def PowersOfMeans : Set X.E := {y | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V ![S o] ⊤, ∃ b ≤ x, y = (m ^ (p ^ b - 1) * m') ^ p ^ (x - b)}
def GluedLevelSet (k : ℕ) : Set X.E := {y | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V ![S o] ⊤, ∃ m'' ∈ LogFormsWithPolesInOrbits X V ![S o] ⊤, ∃ b ≤ x, y = (m ^ ((p ^ b - 1) * p ^ k) * m' ^ (p ^ k - 3) * wr X m' m'') ^ p ^ (x - b)}
def Tr (G : Set X.E) (k c a : ℕ) (n : ℤ) : Prop := k + c ≤ a ∧ ∃ P ∈ AddSubgroup.closure {y | ∃ z ∈ G, ∃ u : Fin (p ^ a - p ^ (k + c)) → X.E, (∀ i, u i ∈ PowersOfMeans X V S o x) ∧ y = z ^ p ^ c * ∏ i, u i},
  ∀ s, X.IsParameterAtPlace (S o) s → HasOrderAt₂ X (S o) ((∑ᶠ q : X.F ⧸ V, q.out • P) / X.d s ^ p ^ (x + a)) n
end
def ForAllMarkedCharPTowers (T : ∀ (p : ℕ) (X : S.CharPTower p) (r : ℕ), OpenSubgroup X.F → (Fin (r + 1) → ValuationSubring X.E) → Prop) : Prop := S.ForAllCurvesWithLayer fun p X V => ∀ r S, p ≠ 2 → HasTwoPoleForms X S → T p X r V S
def X1 : Prop := S.ForAllCurvesWithLayer fun p X V => (∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n) ∧ (∀ n (S : Fin n → _) d, PlacesInDistinctOrbits X V S → (∀ a, HasDivisor₂ X V S d a → ∑ i, d i = 0) ∧ (∑ i, d i = 0 → ∃ M ≠ (0 : ℕ), ∃ a, HasDivisor₂ X V S (M • d) a)) ∧
  ∀ (g : ℕ) W s ω, Nat.card {l : X.F →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ g → X.IsParameterAtPlace W s → X.IsFixedBySubgroup₆ ⊤ ω → (∀ W' s', X.IsParameterAtPlace W' s' → PlaceCondition X ⊤ ![W] W' → W'.valuation (ω / X.d s') = 1) → HasOrderAt₂ X W (ω / X.d s) (2 * g - 2)
def X2 : Prop := ForAllMarkedCharPTowers fun _ X _ V S => (LogFormsWithPolesInOrbits X V S ⊤).Finite ∧ (∀ i j (γ δ : X.F), ∃ m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, δ • S j] V, IsDualToPair X V (γ • S i) (δ • S j) m) ∧
  LogFormsWithPolesInOrbits X V S ⊤ ⊆ AddSubgroup.closure {m | ∃ (i : _) (γ : X.F), IsDualToPair X V (γ • S i) (S 0) m ∧ m ∈ LogFormsWithPolesInOrbits X V S ⊤}
def X3 : Prop := ForAllMarkedCharPTowers fun _ X _ V S => V ≠ ⊤ → (∀ W W', AreGluedPlaces X V S (.refl _) W W' → ∃ γ ∈ V, W' = γ • W) ∧ (∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ S W → ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, W.valuation (m * wr X m m' / X.d s ^ 4) = 1) ∧
  ∀ a, X.IsFixedBySubgroup₆ V a → a ∈ adjoin X.k {z | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, z = m / m'}
def X5 : Prop := ForAllMarkedCharPTowers fun _ X _ V S => ∃ U ≤ V, ∀ σ W W', AreGluedPlaces X U.toSubgroup S σ W W' → GluingAutomorphismCondition X V S σ
def X6 : Prop := ForAllMarkedCharPTowers fun _ X _ V S => V ≠ ⊤ → V.toSubgroup.Normal → ∀ σ, GluingAutomorphismCondition X V S σ → ∃ β, IsLevelMapOver X V σ β ∧ (∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, β m * X.d (β X.x) = m) ∧ (∀ a, X.IsFixedBySubgroup₆ V a → X.d (β a) = β (X.d a) * X.d (β X.x) ∧ ∀ γ : X.F, β (γ • a) = γ • β a ∧
  ∀ i, β a ∈ γ • S i ↔ a ∈ γ • S i) ∧ ∀ W W', AreGluedPlaces X V S σ W W' → ∀ a, X.IsFixedBySubgroup₆ V a → (β a ∈ W' ↔ a ∈ W)
def X7 : Prop := ForAllMarkedCharPTowers fun _ X _ V S => V ≠ ⊤ → ∀ ω, X.IsFixedBySubgroup₆ V ω → (∀ W, IsRegularFormAt X W ω) → (∀ σ β, IsLevelMapOver X V σ β → (∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, β m * X.d (β X.x) = m) → ∃ c : X.k, β ω * X.d (β X.x) = c • ω) →
  ∃ c ≠ (0 : X.k), ∀ σ β, IsLevelMapOver X V σ β → (∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, β m * X.d (β X.x) = m) → β (c • ω) * X.d (β X.x) = c • ω
def IsGluedSection {p : ℕ} (X : S.CharPTower p) (G : Set X.E) (j : ℕ) (h : X.E) : Prop := ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ y ∈ G, y ≠ 0 → (∀ z ∈ G, z / y ∈ W) → h / y ^ p ^ j ∈ W ∧ ∀ W' (σ : X.k ≃+* X.k), IsPlaceTrivialOnConstants X.k W' →
  (∀ z ∈ G, ∀ a, X.HasValueAtPlace₈ W (z / y) a → X.HasValueAtPlace₈ W' (z / y) (σ a)) → ∀ a, X.HasValueAtPlace₈ W (h / y ^ p ^ j) a → X.HasValueAtPlace₈ W' (h / y ^ p ^ j) (σ a)
def X8 : Prop := S.ForAllCurvesWithLayer fun p X V => V.toSubgroup.Normal → ∀ (G G' : Set X.E) h j k, G.Finite → G'.Finite → (∀ y ∈ G, X.IsFixedBySubgroup₆ V y ∧ ∀ γ : X.F, γ • y ∈ G) → (∃ y ∈ G, ∃ z ∈ G, Transcendental X.k (y / z)) → X.IsFixedBySubgroup₆ ⊤ h → IsGluedSection X G j h → (∀ z ∈ G', IsGluedSection X G k z) →
  (∀ W, IsPlaceTrivialOnConstants X.k W → ∀ y ∈ G, y ≠ 0 → (∀ z ∈ G, z / y ∈ W) → W.valuation (h / y ^ p ^ j) = 1 → (∃ z ∈ G', W.valuation (z / y ^ p ^ k) = 1) ∧ ∀ γ : X.F, (∀ z ∈ G, W.valuation ((γ • z - z) / y) < 1) → γ ∈ V) →
  ∃ c, ∀ᶠ a in atTop, ∃ P ∈ AddSubgroup.closure {y | ∃ z ∈ G', ∃ u : Fin (p ^ (j + a) - p ^ (k + c)) → X.E, (∀ i, u i ∈ G) ∧ y = z ^ p ^ c * ∏ i, u i}, h ^ p ^ a = ∑ᶠ q : X.F ⧸ V.toSubgroup, q.out • P
def LeadingTermsCharP : Prop := ForAllMarkedCharPTowers fun p X r _ S => ∀ (g : ℕ) ω, Nat.card {l : X.F →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ g → X.IsFixedBySubgroup₆ ⊤ ω → (∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ ![S 0] W → W.valuation (ω / X.d s) = 1) →
  ∃ U : OpenNormalSubgroup X.F, ∀ e ≠ 0, ∃ᶠ x in atTop, p ^ x ≡ 1 [MOD e] ∧ ∀ k ≠ 0, ∃ c a, ∀ n : ℤ, n = p ^ a * (p ^ x * (2 * g - 2) + (p ^ x - 1) * r) →
    Tr X U.toSubgroup S 0 x (PowersOfMeans X U.toSubgroup S 0 x) 0 0 a n ∧ Tr X U.toSubgroup S 0 x (GluedLevelSet X U.toSubgroup S 0 x k) k c a n ∧ Tr X U.toSubgroup S 0 x (PowersOfMeans X U.toSubgroup S 0 x) 0 0 a (-p ^ (x + a))
def OfX : Prop := P1 → P2 → X1 ∧ X2 ∧ (X2 → (P3 → X5) ∧ (X1 → X3 ∧ (X3 → X6 ∧ X7))) ∧ (S1 → X8) ∧ (X1 → X2 → X3 → X5 → X6 → X7 → X8 → LeadingTermsCharP)
end ProPGrothendieck.CurveTowers.W.X
