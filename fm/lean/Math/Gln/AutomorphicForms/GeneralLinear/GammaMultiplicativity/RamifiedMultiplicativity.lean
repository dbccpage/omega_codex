import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries

structure RamifiedTwistFamily {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (v : Pl k) (c : k) (S : Finset (Pl k)) (e : ℕ → Pl k → ℂ) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (Wb : (Fin n → ℂ) → GL (Fin n) (v.adicCompletion k) → ℂ) (t₁ : v.adicCompletion k) : Prop where
  t1 : t₁ ≠ 0
  wh : ∀ β ∈ Tor n, IsLocalWhittakerType v c (Wb β) ∧ IsCongruenceRightInvariant v t₁ (Wb β)
  lp : ∀ g, LPf fun β => Wb β g
  ch : ∃ D ⊆ Tor n, IsZariskiDenseSet D ∧ ∀ β ∈ D, ∃ (z : Fin n → ℝ) (Φ : G k n → ℂ) (κ : G k n → ℂ), (∀ j, β j = (((q v) ^ (-z j) : ℝ) : ℂ)) ∧ AA c S (shiftedPowerSystem e 0 z) Φ ∧ WhittakerFactorsAtPlace₂ v c Φ (Wb β) κ
  fu : ∀ (n₀ A : ℕ) (a : Sys k) (β₀ : List ℂ) (Φ₀ : G k n₀ → ℂ) F₀, n₀ + A = n → β₀.length = n₀ → (0 : ℂ) ∉ β₀ → AA c S a Φ₀ → IsInducedModelOf v (chX v ξ β₀) Φ₀ F₀ →
    ∃ (z : Fin A → ℝ) (μd : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) (κ : G k n → ℂ), AA c S (a + shiftedPowerSystem e n₀ z) Φ ∧ WhittakerFactorsAtPlace₂ v c Φ (act μd (Wb (bj v β₀ z))) κ
def ExistsRamifiedModelFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (S : Finset (Pl k)) θ e (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (t : v.adicCompletion k), 0 < n → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → ThX v S θ e ξ →
  t ≠ 0 → IsTrivialOnOneUnits v t (fun i x => ξ i x) → ∃ (Wb : (Fin n → ℂ) → GL (Fin n) (v.adicCompletion k) → ℂ) (t₁ : v.adicCompletion k), RamifiedTwistFamily v c S e ξ Wb t₁
def ExistsFormOfPrincipalSeriesRelations : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (d : Form k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), IsUniformiserAndLevel v ϖ t → HasFullPrincipalSeriesRelations d L → ∃ S₀ : Finset (Pl k), ∀ (S : Finset (Pl k)) (c₀ : k) (ad : Sys k), S₀ ⊆ S → v ∈ S →
  IsUnramifiedCharacterOff c₀ (S : Set (Pl k)) → Par d S ad → ∃ (Φ₀ : G k d.n → ℂ) (F₀ : GL (Fin d.n) (v.adicCompletion k) → ℂ), AA c₀ S ad Φ₀ ∧ IsInducedModelOf v (chL L) Φ₀ F₀
def RankOneFormOfIdeleClassCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (x : CharactersOfLevelTrivialAt v ϖ t) (θ : (Ad k)ˣ →* ℂ), IsUniformiserAndLevel v ϖ t → IsChar θ → (∀ u, cu θ v u = ((x.1 u : ℂˣ) : ℂ)) →
  ∃ e1 : Form k, e1.n = 1 ∧ (∀ u e, IsUnramifiedWithValueAt θ u e → Sat u e1.φ {e}) ∧ HasFullPrincipalSeriesRelations e1 [(x, 1)]
def RamifiedIsobaricSumCharacters : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (af : Sys k) (e : ℕ → Pl k → ℂ) (A B : ℕ) (fj e1 : Fin A → Form k) (z : Fin A → ℝ) (z' : Fin B → ℝ) (o_f o_1 : Fin A → ℂ → ℤ),
  (∀ j, ∀ u ∉ S, Sat u (fj j).φ ((af u).map (· * e j.val u)) ∧ Sat u (e1 j).φ {e j.val u}) → (∀ j, HasRationalZetaIntegral v (fj j) (o_f j)) → (∀ j, HasRationalZetaIntegral v (e1 j) (o_1 j)) →
  ∃ (Y : RealIsobaricSum k) (o'' : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (shiftedPowerSystem e 0 z u) (af u + pw z' u))) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o'' i)) ∧
    ∀ t : ℂ, ∑ i, o'' i (t * (q v ^ Y.x i : ℝ)) = ∑ j, (o_f j (t * (q v ^ z j : ℝ)) + ∑ i, o_1 j (t * (q v ^ (z j + z' i) : ℝ)))
def RamifiedIsobaricSumPadded : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (f d : Form k) (W : RealIsobaricSum k) (af ad : Sys k) (e : ℕ → Pl k → ℂ) (n₀ A B : ℕ) (fj e1 : Fin A → Form k) (z : Fin A → ℝ) (z' : Fin B → ℝ) o_d (o_f o_1 : Fin A → ℂ → ℤ)
  (o' : Fin W.r → ℂ → ℤ), Par f S af → Par d S ad → (∀ u ∉ S, W.HasIsobaricSatakeParameters u (ten (af u) (ad u))) → (∀ j, ∀ u ∉ S, Sat u (fj j).φ ((af u).map (· * e (n₀ + j.val) u)) ∧ Sat u (e1 j).φ {e (n₀ + j.val) u}) →
  HasRationalZetaIntegral v d o_d → (∀ j, HasRationalZetaIntegral v (fj j) (o_f j)) → (∀ j, HasRationalZetaIntegral v (e1 j) (o_1 j)) → (∀ i, HasRationalZetaIntegral v (W.f i) (o' i)) →
  ∃ (Y : RealIsobaricSum k) (o'' : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (ad u + shiftedPowerSystem e n₀ z u) (af u + pw z' u))) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o'' i)) ∧
    ∀ t : ℂ, ∑ i, o'' i (t * (q v ^ Y.x i : ℝ)) = ∑ i, o' i (t * (q v ^ W.x i : ℝ)) + ∑ j, o_f j (t * (q v ^ z j : ℝ)) + ∑ i, o_d (t * (q v ^ z' i : ℝ)) + ∑ j, ∑ i, o_1 j (t * (q v ^ (z j + z' i) : ℝ))
def RamifiedIsobaricIdentityParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (f : Form k) (af : Sys k) (e : ℕ → Pl k → ℂ) (fj e1 : Fin (m + 1) → Form k) (B : ℕ) (z' : Fin B → ℝ)
  (Ξ : G k m → ℂ) w' κ' (o_f o_1 : Fin (m + 1) → ℂ → ℤ) (P Q : Fin (m + 1) → ℂ[X]) (t₀ : v.adicCompletion k) μd μv V (β : Fin (m + 1) → ℂ) (z : Fin (m + 1) → ℝ) (Φ : G k (m + 1) → ℂ) w κ, 0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → (∀ u, Unif u (ϖ u)) →
  IsFactoredInducedModel v (-c) S f af z' Ξ w' κ' → (∀ j, ∀ u ∉ S, Sat u (fj j).φ ((af u).map (· * e j.val u)) ∧ Sat u (e1 j).φ {e j.val u}) → (∀ j, HasRationalZetaIntegral v (fj j) (o_f j)) → (∀ j, HasRationalZetaIntegral v (e1 j) (o_1 j)) → (∀ j, HasQuotientOrderFormula v (o_f j) (o_1 j) z' (P j) (Q j)) →
  (t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) → LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → IsCongruenceRightInvariant v t₀ w' → (∀ j, β j = (((q v) ^ (-z j) : ℝ) : ℂ)) → AA c S (shiftedPowerSystem e 0 z) Φ → WhittakerFactorsAtPlace₂ v c Φ w κ → IsCongruenceRightInvariant v t₀ (act μd w) → act μd w 1 ≠ 0 →
  ∃ c₀, GammaPolynomialIdentity (√(q v) : ℂ)⁻¹ (LocalPairPowerSeries v (ϖ v) (act μv (act μd w) ∘ th) (w' ∘ th) fun _ => 1) P Q β c₀
def RamifiedIsobaricIdentityTwisted : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (f : Form k) (af : Sys k) (e : ℕ → Pl k → ℂ) ξ (fj e1 : Fin (m + 1) → Form k) (B : ℕ) (z' : Fin B → ℝ)
  (Ξ : G k m → ℂ) w' κ' (o_f o_1 : Fin (m + 1) → ℂ → ℤ) (P Q : Fin (m + 1) → ℂ[X]) (t₀ t₁ : v.adicCompletion k) μd μv V Wb (β₁ : Fin (m + 1) → ℂ), 0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → (∀ u, Unif u (ϖ u)) →
  IsFactoredInducedModel v (-c) S f af z' Ξ w' κ' → (∀ j, ∀ u ∉ S, Sat u (fj j).φ ((af u).map (· * e j.val u)) ∧ Sat u (e1 j).φ {e j.val u}) → (∀ j, HasRationalZetaIntegral v (fj j) (o_f j)) → (∀ j, HasRationalZetaIntegral v (e1 j) (o_1 j)) → (∀ j, HasQuotientOrderFormula v (o_f j) (o_1 j) z' (P j) (Q j)) →
  (t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) → LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V → IsCongruenceRightInvariant v t₀ w' → RamifiedTwistFamily v c S e ξ Wb t₁ → (∀ β ∈ Tor (m + 1), IsCongruenceRightInvariant v t₀ (act μd (Wb β))) → β₁ ∈ Tor (m + 1) → act μd (Wb β₁) 1 ≠ 0 →
  ∀ β ∈ Tor (m + 1), Mgl v (act μd (Wb β)) → ∃ c₀, GammaPolynomialIdentity (√(q v) : ℂ)⁻¹ (LocalPairPowerSeries v (ϖ v) (act μv (act μd (Wb β)) ∘ th) (w' ∘ th) fun _ => 1) P Q β c₀
def PairMultiplicityDifferenceSum : Prop := ∀ (A : Type) [Group A] (L : List (A × ℂ)) (t Q : ℂ), (∀ x ∈ L, x.2 ≠ 0) → Q ≠ 0 →
  (L.map fun x => (([(x.1, (1 : ℂ))] : List (A × ℂ)).count (1, t / x.2) : ℤ) - ([(x.1, (1 : ℂ))] : List (A × ℂ)).count (1, t / x.2 / Q)).sum = (L.count (1, t) : ℤ) - L.count (1, t / Q)

end GeneralLinearForms.GammaMultiplicativity
