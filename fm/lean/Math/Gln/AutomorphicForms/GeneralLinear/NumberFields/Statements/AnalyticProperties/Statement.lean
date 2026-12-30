import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Complex RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial ten qs loc Par IsEuler EntireOrd)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Analytic
variable {K : Type} [Field K] [NumberField K]

structure HasEquation {ι : Type} (Q : ι → ℝ) (β : ι → Multiset ℂ) (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) : Prop where
  roots : ∃ D, ∀ v, (β v).card ≤ D ∧ ∀ z ∈ β v, z ≠ 0 ∧ ‖z‖ ≤ 1
  shifts : ∀ m ∈ μ, 0 ≤ m.re
  pos : 0 < N
  norm : ‖ε‖ = 1
  entire : ∃ (T : Multiset ℝ) (Λ : ℂ → ℂ), Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ ∀ s : ℂ, 2 < s.re → HasProd (fun v => (eulerFactorPolynomial (β v) ((Q v : ℂ) ^ (-s)))⁻¹)
    (Λ s * (μ.map fun m => (Gammaℝ (s + m))⁻¹).prod / ((N : ℂ) ^ (s / 2) * (T.map fun u : ℝ => (s - u * I) * (s - 1 - u * I)).prod))
def IsCompletionOff (S : Finset (Pl K)) (a β : Pl K → Multiset ℂ) (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) (T : Multiset ℝ) (Λ : ℂ → ℂ) : Prop :=
  0 < N ∧ Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ ∃ L, IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧
    ∀ s : ℂ, 2 < s.re → Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * (T.map fun u : ℝ => (s - u * I) * (s - 1 - u * I)).prod * L s
def OnLine (a : Pl K → Multiset ℂ) (T : Multiset ℝ) : Prop := (∀ v, ∀ z ∈ a v, ‖z‖ ≤ 1) ∧
  ∃ μ N ε Λ, (∀ m ∈ μ, 0 ≤ m.re) ∧ IsCompletionOff ∅ a 0 μ N ε T Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
def Critical (S : Finset (Pl K)) (a : Pl K → Multiset ℂ) (T : Multiset ℝ) : Prop := ∃ H : ℂ → ℂ, Meromorphic H ∧ DifferentiableOn ℂ H {s | 0 < s.re} ∧
  (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) (H s / (T.map fun u : ℝ => s - 1 - u * I).prod)
structure HasPoles (a : Pl K → Multiset ℂ) (T : Multiset ℝ) : Prop where
  primes : PrimeSum (fun v => (a v).sum) fun x => (T.map fun u : ℝ => x * expImaginaryMul₂ u (Real.log x) / (1 + u * I)).sum
  bounded : ∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ = 1
  order (S : Finset (Pl K)) : (∀ v ∉ S, ∀ z ∈ a v, ‖z‖ ≤ 1) → ∃ L : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → MeromorphicAt L s ∧ (s.re ≠ 1 → AnalyticAt ℂ L s) ∧ (0 < meromorphicOrderAt L s → s.re = 1 / 2)) ∧
    ∀ u : ℝ, meromorphicOrderAt L (1 + u * I) = (-(T.count u : ℤ) : ℤ)
def DualTwist (a b : Pl K → Multiset ℂ) (u : ℝ) : Prop := ∀ᶠ v in cofinite, b v = (a v).map (conj · * expImaginaryMul₂ u (Real.log (q v)))
section
variable {s m : ℕ} {n : Fin s → ℕ}
def HasLaw (a : Fin s → Pl K → Multiset ℂ) (t : Fin s → ℝ) (Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))) : Prop := CompactSpace Γ ∧
  ∃ g : Pl K → Γ, (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = (a i v).map (expImaginaryMul₂ (-t i) (Real.log (q v)) * ·)) ∧ Equidistributed g
def Orders (t : Fin s → ℝ) (Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))) (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (n i)) m) (o : ℝ → ℕ) : Prop :=
  (∀ u, o u = Set.finrank ℂ {x : Fin m → ℂ | (∀ h ∈ Γ, (r h).val *ᵥ x = x) ∧ ∀ (y : ℝ) (z : ∀ i, ComplexUnitaryGroup₂ (n i)), (∀ i, (z i).val = expImaginaryMul₂ (t i) y • 1) → (r z).val *ᵥ x = expImaginaryMul₂ u y • x}) ∧
  (t = 0 ∨ Simple (fun h => (r h).val) → ∃ u₀, (t = 0 → u₀ = 0) ∧ ∀ u, o u = if u = u₀ then fixedDim fun h : Γ => (r h).val else 0)
end
def OnInvariants {d : ℕ} (r : GaloisGroup K → GL (Fin d) ℂ) (v : Pl K) (c : ℂ) : Prop := ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
  ∀ σ : GaloisGroup K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → ∃ w ≠ 0,
    (∀ τ : GaloisGroup K, (∀ x : 𝓞 (AlgebraicClosure K), τ • x - x ∈ 𝔓) → (r τ).val *ᵥ w = w) ∧ (r σ).val *ᵥ w = c • w
def IsAsai {E : Type} [Field E] [NumberField E] [Algebra K E] (s : ℂ) (π : CuspidalRep E) (Q : Isobaric K) : Prop := ∀ᶠ w : Pl E in cofinite,
  (∀ w' : Pl E, w' ≠ w → w'.under (𝓞 K) = w.under (𝓞 K) → Q.roots (w.under (𝓞 K)) = ten (π.roots w) (π.roots w')) ∧
  (w.asIdeal.inertiaDeg (𝓞 K) = 2 → Q.roots (w.under (𝓞 K)) = (π.roots w).map (s * ·) + (exterior 2 (π.roots w)).bind (Polynomial.nthRoots 2))
def below {E : Type} [Field E] [NumberField E] (c : E →+* K) (w : Pl K) : Pl E := letI := c.toAlgebra; w.under (𝓞 E)

def AllCompletions (S : Finset (Pl K)) (a : Pl K → Multiset ℂ) : Prop := ∀ β μ N ε Λ, IsCompletionOff S a β μ N ε 0 Λ → ∀ s, Λ s = 0 → s.re = 1 / 2
def Completes (d : ℕ) (S : Finset (Pl K)) (T : Multiset ℝ) (L : ℂ → ℂ) : Prop := ∃ (β : Pl K → Multiset ℂ) (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) (Λ : ℂ → ℂ),
  (∀ v ∈ S, (β v).card ≤ d ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) ∧ μ.card = Module.finrank ℚ K * d ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ 0 < N ∧ ‖ε‖ = 1 ∧ Differentiable ℂ Λ ∧
  (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 2 < s.re → Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * (T.map fun u : ℝ => (s - u * I) * (s - 1 - u * I)).prod * L s
variable (K)
def Standard : Prop := ∀ (f : Form K) (S : Finset (Pl K)) (a : Pl K → Multiset ℂ), Par f S a → AllCompletions S a ∧
  (∀ (g : Form K) b, Par g S b → (∃ T, Critical S (fun v => ten (a v) (b v)) T) ∧ AllCompletions S fun v => ten (a v) (b v)) ∧
  ∃ (T : Multiset ℝ) (L : ℂ → ℂ), IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧ Critical S a T ∧ (T = 0 ∨ ∃ u : ℝ, T = {u} ∧ f.n = 1 ∧ ∀ v ∉ S, a v = {qs v (-(u * I))}) ∧
    Completes f.n S T L ∧ ∀ S₀ : Finset (Pl ℚ), (∀ w, w ∈ S ↔ w.under (𝓞 ℚ) ∈ S₀) → (∀ w ∉ S, w.asIdeal.ramificationIdx (𝓞 ℚ) = 1) →
      Completes (Module.finrank ℚ K * f.n) S₀ T L
def Grand : Prop := ∀ (s : ℕ) (f : Fin s → Form K) (m : ℕ) (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (f i).n) m) (S : Finset (Pl K)) (U : Pl K → ∀ i, ComplexUnitaryGroup₂ (f i).n),
  (∀ v ∉ S, ∀ i, Sat v (f i).φ (unitaryMatrixEigenvalues (U v i))) → (∃ T, Critical S (fun v => unitaryMatrixEigenvalues (r (U v))) T) ∧ AllCompletions S (fun v => unitaryMatrixEigenvalues (r (U v))) ∧
    ∃ (S₀ : Finset (Pl ℚ)) (S' : Finset (Pl K)) (T : Multiset ℝ) (L : ℂ → ℂ), S ⊆ S' ∧ (∀ w, w ∈ S' ↔ w.under (𝓞 ℚ) ∈ S₀) ∧
      IsEuler S' (fun v => eulerFactorPolynomial (unitaryMatrixEigenvalues (r (U v)))) L ∧ Completes (Module.finrank ℚ K * m) S₀ T L
def PairPole : Prop := ∀ (f g : Form K) (S : Finset (Pl K)) (a b : Pl K → Multiset ℂ), Par f S a → Par g S b →
  ∃ L : ℂ → ℂ, MeromorphicOn L {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (a v) (b v)) (qs v.1 s))⁻¹) (L s)) ∧
    meromorphicOrderAt L 1 = if ∀ᶠ v in cofinite, b v = (a v).map conj then -1 else 0

structure Low : Prop where
  pairs (π π' : CuspidalRep K) : π.n ≤ 2 → π'.n ≤ 2 → ∃ T, HasPoles (fun v => ten (π.roots v) (π'.roots v)) T ∧ T.card ≤ 1 ∧ ∀ u, u ∈ T ↔ DualTwist π.roots π'.roots u
  squares (π η : CuspidalRep K) : π.n ≤ 2 → η.n = 1 → ∃ T T', HasPoles (fun v => ten (symmetric 2 (π.roots v)) (η.roots v)) T ∧ HasPoles (fun v => ten (exterior 2 (π.roots v)) (η.roots v)) T' ∧
    (T + T').card ≤ 1 ∧ ∀ u, u ∈ T + T' ↔ DualTwist π.roots (fun v => ten (π.roots v) (η.roots v)) u
  adjoint (π : CuspidalRep K) : π.n ≤ 2 → HasPoles (fun v => (ten (π.roots v) ((π.roots v).map conj)).erase 1) 0
  lifts (s : ℕ) (π : Fin s → CuspidalRep K) : (∀ i, (π i).n ≤ 2) → (∃ (t : Fin s → ℝ) (Γ : Subgroup (Compact π)), HasLaw (fun i => (π i).roots) t Γ) ∧
    ∀ (t : Fin s → ℝ) (Γ : Subgroup (Compact π)), HasLaw (fun i => (π i).roots) t Γ → ∀ (m : ℕ) (r : UnitaryRep (Compact π) m) (U : Pl K → Compact π),
      (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues (U v i) = (π i).roots v) → ∃ T, HasPoles (fun v => unitaryMatrixEigenvalues (r (U v))) T ∧ Orders t Γ r (T.count ·)

structure Free : Prop where
  unramified : Main.NoPremise
  unique (F : Type) [Field F] [NumberField F] (β β' : Pl F → Multiset ℂ) (μ μ' N N' ε ε') : HasEquation q β μ N ε → HasEquation q β' μ' N' ε' → β =ᶠ[cofinite] β' →
    μ = μ' ∧ N = N' ∧ ε = ε'
  factors (β β' : Nat.Primes → Multiset ℂ) (μ μ' N N' ε ε') : HasEquation (fun p : Nat.Primes => ((p : ℕ) : ℝ)) β μ N ε → HasEquation (fun p : Nat.Primes => ((p : ℕ) : ℝ)) β' μ' N' ε' → β =ᶠ[cofinite] β' →
    β = β' ∧ μ = μ' ∧ N = N' ∧ ε = ε'
  low (F : Type) [Field F] [NumberField F] : Low F
  poles (F : Type) [Field F] [NumberField F] (a : Pl F → Multiset ℂ) (T T') : HasPoles a T → HasPoles a T' → T = T'
  zeros (F : Type) [Field F] [NumberField F] (a : Pl F → Multiset ℂ) (T S β μ N ε T' Λ) : OnLine a T → IsCompletionOff S a β μ N ε T' Λ →
    T ≤ T' ∧ ∀ s, Λ s = 0 → s.re = 1 / 2 ∨ ∃ u ∈ T' - T, s = u * I ∨ s = 1 + u * I
  asai (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (c : Gal(E/F)) (π : CuspidalRep E) (Q Q' : Isobaric F) (T T' : Multiset ℝ) :
    Module.finrank F E = 2 → c ≠ 1 → IsAsai 1 π Q → IsAsai (-1) π Q' → OnLine Q.roots T → OnLine Q'.roots T' →
      (T + T' = 0 ∨ ∃ u, T + T' = {u} ∧ DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) u) ∧
      (DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) 0 → T + T' = {0})

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  everywhere : Main.Everywhere K ∧ Main.SelbergClass ℚ K
  transfers (E : Type) [Field E] [NumberField E] [Algebra K E] : 𝒢 E → C1 K E ∧ BaseChangeExists K E
  degree (P : Isobaric K) (v) : (P.roots v).card ≤ P.rank ∧ P.rank ≤ P.conductor v + (P.roots v).card ∧
    ((P.roots v).card = P.rank → (∀ z ∈ P.roots v, ‖z‖ = 1) → P.conductor v = 0) ∧ ‖P.rootNumber v‖ = 1
  level (P : Isobaric K) : ∃ m : ℕ, 0 < m ∧ P.level = m
  equation (P : Isobaric K) (μ T Λ) : IsCompletion P μ T Λ → ∃ ε, (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
    (∀ μ' N ε', HasEquation q P.roots μ' N ε' ↔ μ' = μ ∧ N = P.level ∧ ε' = ε) ∧ (dual P = P → μ.map conj = μ ∧ (ε = 1 ∨ ε = -1))
  completion (P : Isobaric K) (μ T Λ) : IsCompletion P μ T Λ → μ.card = Module.finrank ℚ K * P.rank ∧ ∃ ε, ∀ S, IsCompletionOff S P.roots P.roots μ P.level ε T Λ
  zeros (P : Isobaric K) (S β μ N ε T Λ) : IsCompletionOff S P.roots β μ N ε T Λ → (∀ u, P.isobaricPoleOrder u ≤ T.count u) ∧
    ∀ s, Λ s = 0 → s.re = 1 / 2 ∨ ∃ u : ℝ, P.isobaricPoleOrder u < T.count u ∧ (s = u * I ∨ s = 1 + u * I)
  growth (P : Isobaric K) (S β μ N ε T Λ) : IsCompletionOff S P.roots β μ N ε T Λ → (∀ v ∈ S, ∀ z ∈ β v, ‖z‖ ≤ 1) → (∀ m ∈ μ, 0 ≤ m.re) →
    EntireOrd Λ 1 ∧ ∀ x : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ x → ‖Λ s‖ ≤ C * (1 + ‖s‖) ^ (2 * T.card)
  incomplete (P : Isobaric K) (T : Multiset ℝ) : (∀ u, T.count u = P.isobaricPoleOrder u) → (∀ S, Critical S P.roots T) ∧ ∀ a, P.roots =ᶠ[cofinite] a → HasPoles a T
  forms : Standard K ∧ Grand K ∧ PairPole K
  pairs (π π' : CuspidalRep K) (u u' : ℝ) : DualTwist π.roots π'.roots u → DualTwist π.roots π'.roots u' → u = u'
  squares (π η : CuspidalRep K) (u : ℝ) : η.n = 1 → (tensor (symPow 2 π) {η}).isobaricPoleOrder u + (tensor (altPow 2 π) {η}).isobaricPoleOrder u = if DualTwist π.roots (tensor {π} {η}).roots u then 1 else 0
  adjoint (π : CuspidalRep K) : ∃ P : Isobaric K, tensorDual₂ π = one K + P ∧ ∀ u, P.isobaricPoleOrder u = 0
  lifts (s : ℕ) (P : Fin s → Isobaric K) (n : Fin s → ℕ) (t : Fin s → ℝ) (Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))) : HasLaw (fun i => (P i).roots) t Γ →
    ∀ (m : ℕ) (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (n i)) m) (U : Pl K → ∀ i, ComplexUnitaryGroup₂ (n i)), (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues (U v i) = (P i).roots v) →
      ∃ Q : Isobaric K, (∀ᶠ v in cofinite, Q.roots v = unitaryMatrixEigenvalues (r (U v))) ∧ Orders t Γ r Q.isobaricPoleOrder
  asai (E : Type) [Field E] [NumberField E] [Algebra K E] (c : Gal(E/K)) (π : CuspidalRep E) (Q Q' : Isobaric K) (T : Multiset ℝ) : Module.finrank K E = 2 → c ≠ 1 →
    IsAsai 1 π Q → IsAsai (-1) π Q' → (∀ u, T.count u = Q.isobaricPoleOrder u + Q'.isobaricPoleOrder u) →
      (T = 0 ∨ ∃ u, T = {u} ∧ DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) u) ∧ (DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) 0 → T = {0})
  artin (r : Artin K) (P) : r.Gives P → Simple (fun σ => (r.ρ σ).val) → r.ρ ≠ 1 → ∃ μ Λ, IsCompletion P μ 0 Λ
  roots (d : ℕ) (r : GaloisRep K ℂ d) (P : Isobaric K) : (Set.range r).Finite → (∀ᶠ v in cofinite, HasPolynomial r v (monic (P.roots v))) →
    ∀ v, ∀ c ∈ P.roots v, IsOfFinOrder c ∧ OnInvariants r v c

structure Group (_𝒢 : FieldClass) (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  swanExponentNatural (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (v) (P : Isobaric K) : L.IsPlace ε p v → ∃ s : ℕ,
    swanExponent (L.inertiaOf ε p) (fun τ => L.χ ε P (L.fin p (τ, 1))) = s ∧ P.conductor v + (P.roots v).card = P.rank + s

end GeneralLinearForms.MainStatements₂.Analytic
