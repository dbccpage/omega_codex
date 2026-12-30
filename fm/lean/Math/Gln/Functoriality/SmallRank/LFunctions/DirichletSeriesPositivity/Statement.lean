import Mathlib
open Filter Topology
namespace DirichletSeriesPositivity
universe u

def SymPower : Prop := ∀ (R : Type u) (ω : R ≃ R) (N : R → R →₀ ℕ) (d : R → ℕ) (o : R),
  (∀ ρ ρ', N ρ ρ' = N ρ' (ω ρ)) → (∀ ρ, 0 < d ρ) → (∀ ρ, d (ω ρ) = d ρ) →
  (∀ ρ, (N ρ).sum (fun ρ' n => n * d ρ') = 2 * d ρ) → d o = 1 →
  ∃ V : ℕ → R →₀ ℕ, V 0 = Finsupp.single o 1 ∧ V 1 = N o ∧
    (∀ k, (V (k + 1)).sum (fun ρ c => c • N ρ) = V (k + 2) + (V k).mapDomain ω) ∧
    ∀ k, (V k).sum (fun ρ c => c * d ρ) = k + 1

def SymPowerGraph : Prop := ∀ (X : Type u) (N : X → X →₀ ℕ) (d : X → ℕ) (o : X) (V : ℕ → X →₀ ℤ),
  (∀ i j, N i j = N j i) → (∀ i, 0 < d i) → (∀ i, (N i).sum (fun j n => n * d j) = 2 * d i) →
  d o = 1 → V 0 = Finsupp.single o 1 → (∀ j, V 1 j = (V 0).sum fun i c => c * N i j) →
  (∀ k j, V (k + 2) j = ((V (k + 1)).sum fun i c => c * N i j) - V k j) →
  ∀ k, (∀ j, 0 ≤ V k j) ∧ (V k).sum (fun i c => c * d i) = k + 1

def GraphBookkeeping : Prop := ∀ (R : Type u) (ω : Equiv.Perm R) (N : R → R →₀ ℕ) (d : R → ℕ),
  (∀ ρ ρ', N ρ ρ' = N ρ' (ω ρ)) → (∀ ρ, d (ω ρ) = d ρ) →
  (∀ ρ, (N ρ).sum (fun ρ' n => n * d ρ') = 2 * d ρ) →
  ∃ (X : Type u) (c : R × ℤ → X) (M : X → X →₀ ℕ) (rk : X → ℕ) (par : X → ZMod 2),
    Function.Surjective c ∧
    (∀ x y, c x = c y ↔ ∃ n : ℤ, y = ((ω ^ n) x.1, x.2 + 2 * n)) ∧
    (∀ ρ ρ' k, M (c (ρ, k)) (c (ρ', k + 1)) = N ρ ρ') ∧ (∀ x y, M x y = M y x) ∧
    (∀ ρ k, par (c (ρ, k)) = (k : ZMod 2) ∧ rk (c (ρ, k)) = d ρ) ∧
    (∀ x y, M x y ≠ 0 → par x ≠ par y) ∧ ∀ x, (M x).sum (fun y n => n * rk y) = 2 * rk x

def IsMaxMod (T : Multiset ℂ) (r : ℝ) : Prop := (∃ α ∈ T, ‖α‖ = r) ∧ ∀ α ∈ T, ‖α‖ ≤ r
def Stable (T : Multiset ℂ) : Prop := T.map (fun α => (starRingEnd ℂ α)⁻¹) = T
noncomputable def trPow (T : Multiset ℂ) (j : ℕ) : ℂ := (T.map (· ^ j)).sum

def PowerBounds : Prop := ∀ (a k : ℕ) (t : Fin a → ℂ) (q δ e : ℝ) (ι : Type) [Fintype ι]
    (z : ι → ℂ) (B : ι → Multiset ℂ), 1 < q → IsMaxMod (Finset.univ.val.map t) (q ^ δ) →
  (Finset.univ : Finset (Fin k → Fin a)).val.map (fun f => ∏ j, t (f j))
    = ∑ i, (B i).map (fun β => β * (q : ℂ) ^ (-z i)) →
  (∀ i, B i ≠ 0 ∧ 0 ∉ B i ∧ Stable (B i) ∧ ∀ β ∈ B i, ‖β‖ < q ^ (1 / 2 : ℝ)) →
  IsGreatest (Set.range fun i => -(z i).re) e → e ≤ k * δ ∧ k * δ < e + 1 / 2

def DeltaConst : Prop := ∀ (P : Type) (e : ℕ → ℝ) (δ : P → ℝ),
  (∀ v k, 1 ≤ k → e k ≤ k * δ v ∧ k * δ v < e k + 1 / 2) →
  (∀ v, Tendsto (fun k : ℕ => e k / k) atTop (𝓝 (δ v))) ∧ (∀ v w, δ v = δ w) ∧
  ((∀ k, 1 ≤ k → e k = 0) → ∀ v, δ v = 0)

def TraceLowerBoundRankLeThree : Prop := ∀ (T : Multiset ℂ) (r : ℝ), T.card ≤ 3 → Stable T → IsMaxMod T r →
  1 < r → r + r⁻¹ - 1 ≤ ‖trPow T 1‖

def TraceLowerBoundRankLeFive : Prop := ∀ (T : Multiset ℂ) (r : ℝ), T.card ≤ 5 → Stable T → IsMaxMod T r →
  21 ≤ r → r ^ 2 / 8 ≤ max (‖trPow T 1‖ ^ 2) ‖trPow T 2‖

noncomputable def logEulerSeriesTerm {P : Type} (q : P → ℝ) (c : P → ℕ → ℝ) (s : ℝ) (x : P × ℕ) : ℝ :=
  c x.1 (x.2 + 1) * q x.1 ^ (-((x.2 + 1 : ℝ) * s)) / (x.2 + 1)
noncomputable def logEulerSeriesTermComplex {P : Type} (q : P → ℝ) (c : P → ℕ → ℝ) (s : ℂ) (x : P × ℕ) : ℂ :=
  (c x.1 (x.2 + 1) : ℂ) * (q x.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)

def RS {ι : Type} (L : ι → ι → ℂ → ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (L i j) {s | 1 < s.re}) ∧
  (∀ i j w, 1 ≤ w.re → ∃ c > 0, ∀ᶠ s in 𝓝[≠] w, c ≤ ‖L i j s‖) ∧
  ∀ i, Tendsto (fun s => ‖L i i s‖) (𝓝[≠] 1) atTop

def Places {P : Type} (q : P → ℝ) : Prop :=
  (∀ v, 2 ≤ q v) ∧ (∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) ∧ ¬ Summable fun v => (q v)⁻¹

def NumberFieldPlacesAdmissible : Prop := ∀ (K : Type) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))), S.Finite →
  Places fun v : ↥Sᶜ => (Ideal.absNorm v.1.asIdeal : ℝ)
def RationalPlacesAdmissible : Prop := ∀ S : Set ℕ, S.Finite → Places fun p : {p : ℕ // p.Prime ∧ p ∉ S} => (p : ℝ)

def ExponentVanishingRankLeThree : Prop := ∀ (P : Type) (q : P → ℝ) (t : P → Multiset ℂ) (δ : ℝ), Places q →
  (∀ v, (t v).card ≤ 3 ∧ Stable (t v) ∧ IsMaxMod (t v) (q v ^ δ)) →
  (∀ s : ℝ, 1 < s → Summable fun v => ‖trPow (t v) 1‖ ^ 2 * q v ^ (-s)) → δ = 0

def ExponentVanishingRankLeFive : Prop := ∀ (P : Type) (q : P → ℝ) (t : P → Multiset ℂ) (δ : ℝ) (ι : Type)
    [Fintype ι] [Nonempty ι] (z : ι → ℂ) (L : ι → ι → ℂ → ℂ) (Sy D : ι → ℂ → ℂ) (x₀ : ℝ), Places q →
  (∀ v, (t v).card ≤ 5 ∧ Stable (t v) ∧ IsMaxMod (t v) (q v ^ δ)) →
  (∀ s : ℝ, 1 < s → Summable fun v => ‖trPow (t v) 1‖ ^ 2 * q v ^ (-s)) → RS L →
  (∀ s : ℂ, x₀ < s.re → Complex.exp (∑' x, logEulerSeriesTermComplex q (fun v j => ‖trPow (t v) j‖ ^ 4) s x)
    = ∏ i, ∏ j, L i j (s + z i + starRingEnd ℂ (z j))) →
  (∀ i, DifferentiableOn ℂ (Sy i) {s | 1 < s.re} ∧ DifferentiableOn ℂ (D i) {s | 1 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → D i s ≠ 0) →
  (∀ s : ℂ, x₀ < s.re → Complex.exp (∑' x, logEulerSeriesTermComplex q (fun v j => ‖trPow (t v) (2 * j)‖ ^ 2) s x)
    = ∏ i, Sy i (s + 2 * z i) ^ 2 / D i (s + 2 * z i)) → δ = 0

def RealPartZeroOfImaginaryTranslate : Prop := ∀ (M : Multiset ℂ) (z : ℂ), M ≠ 0 →
  M.map (fun p => -starRingEnd ℂ p) = M → (∀ p ∈ M, (p + z).re = 0) → z.re = 0
def ZeroOfMultiplesBounded : Prop := ∀ x : ℝ, (∀ k : ℕ, 1 ≤ k → |k * x| < 1 / 2) → x = 0
def MaximalMultipleBelowHalf : Prop := ∀ ν : ℝ, 0 < ν → ν < 1 / 2 →
  (∃ k : ℕ, 1 ≤ k ∧ k * ν < 1 / 2 ∧ ¬ ((k + 1) * ν < 1 / 2)) ∧
  ∀ k : ℕ, 1 ≤ k → k * ν < 1 / 2 → ¬ ((k + 1) * ν < 1 / 2) →
    1 / 2 ≤ 2 * (k * ν) ∧ 2 * (k * ν) < 1 ∧ (2 * (k * ν) = 1 / 2 → ν = 1 / 4)

def LandauExp : Prop := ∀ (P : Type) (q : P → ℝ) (c : P → ℕ → ℝ) (Z : ℂ → ℂ) (σ x₀ : ℝ),
  (∀ v, 1 ≤ q v) → (∀ v j, 0 ≤ c v j) → Summable (logEulerSeriesTerm q c x₀) →
  DifferentiableOn ℂ Z {s | σ < s.re} →
  (∀ s : ℂ, x₀ < s.re → Complex.exp (∑' x, logEulerSeriesTermComplex q c s x) = Z s) →
  ∀ s : ℝ, σ < s → Summable (logEulerSeriesTerm q c s)

def RankinSelbergConvergenceCriterion : Prop := ∀ (P : Type) (q : P → ℝ) (c : P → ℕ → ℝ) (ι : Type) [Fintype ι]
    (z : ι → ℂ) (L : ι → ι → ℂ → ℂ) (e x₀ : ℝ), (∀ v, 1 ≤ q v) → (∀ v j, 0 ≤ c v j) → RS L →
  IsGreatest (Set.range fun i => -(z i).re) e → Summable (logEulerSeriesTerm q c x₀) →
  (∀ s : ℂ, x₀ < s.re → Complex.exp (∑' x, logEulerSeriesTermComplex q c s x)
    = ∏ i, ∏ j, L i j (s + z i + starRingEnd ℂ (z j))) →
  (∀ s : ℝ, Summable (logEulerSeriesTerm q c s) ↔ 1 + 2 * e < s) ∧
  ∀ n : ι → ℕ, (∀ i, 0 < n i) → ∑ i, n i * (z i).re = 0 →
    (∀ s : ℝ, 1 < s → Summable (logEulerSeriesTerm q c s)) → ∀ i, (z i).re = 0

abbrev RealWeilSemisimpleRep : Type := Multiset (Bool × ℂ) × Multiset (ℕ+ × ℂ)
noncomputable def gam (φ : RealWeilSemisimpleRep) (j : Bool) (s : ℂ) : ℂ :=
  (φ.1.map fun c => Complex.Gammaℝ (1 - s - c.2 + (xor c.1 j).toNat)
      / Complex.Gammaℝ (s + c.2 + (xor c.1 j).toNat)).prod *
  (φ.2.map fun c => Complex.Gammaℂ (1 - s - c.2 + ((c.1 : ℕ) : ℂ) / 2)
      / Complex.Gammaℂ (s + c.2 + ((c.1 : ℕ) : ℂ) / 2)).prod
noncomputable def holomorphicExponents (φ : RealWeilSemisimpleRep) : Multiset ℂ :=
  φ.1.map Prod.snd + φ.2.map (fun c => c.2 + ((c.1 : ℕ) : ℂ) / 2)
    + φ.2.map (fun c => c.2 - ((c.1 : ℕ) : ℂ) / 2)
def SmallExp (φ : RealWeilSemisimpleRep) : Prop := (∀ c ∈ φ.1, |c.2.re| < 1 / 2) ∧ ∀ c ∈ φ.2, |c.2.re| < 1 / 2

def RealGammaDivisorRigidity : Prop := ∀ φ φ' : RealWeilSemisimpleRep,
  (∀ j x, meromorphicOrderAt (gam φ j) x = meromorphicOrderAt (gam φ' j) x) →
  holomorphicExponents φ = holomorphicExponents φ' ∧ (SmallExp φ → SmallExp φ' → φ = φ')

def res (t q c j : ℕ) : ℕ := c * q ^ j % t
def expansionDigit (t q c j : ℕ) : ℕ := q * res t q c j / t

def Digits : Prop := ∀ m t q c : ℕ, 2 ≤ m → t.Prime → orderOf (q : ZMod t) = m → 0 < c → c < t →
  t ∣ q ^ m - 1 ∧
  (∀ j, 1 ≤ res t q c j ∧ res t q c j ≤ t - 1 ∧ res t q c (j + m) = res t q c j ∧
    t * expansionDigit t q c j + res t q c (j + 1) = q * res t q c j ∧ expansionDigit t q c j ≤ q - 1 ∧
    c * ((q ^ m - 1) / t) * q ^ j % (q ^ m - 1) = res t q c j * ((q ^ m - 1) / t) ∧
    res t q c j * ((q ^ m - 1) / t) = ∑ i ∈ Finset.range m, expansionDigit t q c (j + (m - 1 - i)) * q ^ i ∧
    ((∑ i ∈ Finset.range m, expansionDigit t q c (j + (m - 1 - i)) * q ^ i : ℕ) : ℚ) / (1 - (q : ℚ) ^ m)
      = -(res t q c j : ℚ) / t) ∧
  ∀ j j', ¬ j ≡ j' [MOD m] → res t q c j ≠ res t q c j' ∧
    (q : ℚ) / t - 1 < |(expansionDigit t q c j : ℚ) - expansionDigit t q c j'| ∧
    |(expansionDigit t q c j : ℚ) - expansionDigit t q c j'| < q - 2 * q / t + 1 ∧
    (q : ℚ) / t - 2 < |(expansionDigit t q c j : ℚ) - expansionDigit t q c j'| ∧
    |(expansionDigit t q c j : ℚ) - expansionDigit t q c j'| < q - (q / t - 2)

def wt {m : ℕ} (w : Equiv.Perm (Fin m)) (ν : Fin m → ℤ) (i j : Fin m) (k : ℤ) : ℤ :=
  m * (ν j - (if j < i then 1 else 0) - k) + i - w j

def Weights : Prop := ∀ (m : ℕ) (w : Equiv.Perm (Fin m)) (ν : Fin m → ℤ) (i j : Fin m) (k : ℤ),
  k ≤ ν j - (if j < i then 1 else 0) - (if i < w j then 1 else 0) →
  (¬ (i = w j ∧ k = ν j - (if j < w j then 1 else 0)) → 1 ≤ wt w ν i j k) ∧
  (i = w j ∧ k = ν j - (if j < w j then 1 else 0) → wt w ν i j k = 0)

def WeightSubst : Prop := ∀ (K : Type) [Field K] (m : ℕ) (w : Equiv.Perm (Fin m)) (ν : Fin m → ℤ)
    (i j : Fin m) (k : ℤ) (r v T c : K), r ≠ 0 →
  r ^ (-((m : ℤ) - 1 - i)) * (((r ^ m)⁻¹ * v) ^ (if j < i then 1 else 0) * c
      * ((r ^ m)⁻¹ * v - T) ^ k) * ((r ^ m) ^ ν j * r ^ ((m : ℤ) - 1 - w j))
    = v ^ (if j < i then 1 else 0) * (r ^ wt w ν i j k * c) * (v - r ^ m * T) ^ k

end DirichletSeriesPositivity
