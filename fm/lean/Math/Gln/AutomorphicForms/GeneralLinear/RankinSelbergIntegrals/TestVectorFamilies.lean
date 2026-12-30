import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃
section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {m n : ℕ}
def Kf (X : Dat k k') (h : m ≤ n) (S : Finset (Pl k)) (M : (Ad k)ˣ) (e l : ℕ) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n) : Prop :=
  Mean X.toExt S (M ^ e) T ∧ ∀ φ : AdelicBoundedContinuous k' n, IsInvariantRationalUnipotentFromRow n φ →
    Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu M) φ → Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu (M ^ e)) (T φ) ∧ (∀ x, Off (S : Set (Pl k)) x → co X.c 0 (T φ) x = co X.c 0 φ x) ∧
    ∀ g : G k m, glInfiniteComponent g = 1 → IsTrivialOff S g → IsUnipotentFromRow l g → (∀ x, Off (S : Set (Pl k)) x → co X.c 0 (T φ) (X.j h g * x) = 0) ∨
      ∃ u σ, Uni u ∧ Near S 0 M σ ∧ g = u * σ ∧ ∀ x, Off (S : Set (Pl k)) x → co X.c 0 (T φ) (X.j h σ * x) = co X.c 0 φ x
def tau (m : ℕ) (t' : Fin n → (Ad k')ˣ) : G k' n := dg fun i => if i.val < m then 1 else t' i
def cutoffFirstFactor (X : Dat k k') (h : m ≤ n) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n) (v : (Fin m → EE k) → AdelicBoundedContinuous k' n) (τ : G k' n)
    (P : (Fin m → Ad k) → Prop) (p : ℕ) (g : G k m) : ℂ :=
  if P (lastRow₄ g) then co X.c p (T (v (pinf ∘ lastRow₄ g))) (X.j h g * τ) else 0
structure TestVectorBaseData (X : Dat k k') (h : m ≤ n) (η : (Ad k')ˣ →* ℂ) (S₁ : Finset (Pl k)) (A : Sys k') (M₁ : (Ad k)ˣ) (φ : AdelicBoundedContinuous k' n)
    (V : Submodule ℂ (AdelicBoundedContinuous k' n)) (ε : ℝ) (v : (Fin m → EE k) → AdelicBoundedContinuous k' n) (t : Fin m → (Ad k)ˣ) (t' : Fin n → (Ad k')ˣ) : Prop where
  pos : 0 < m
  eps : 0 < ε
  isPreparedCuspForm₂ : IsPreparedCuspForm X η S₁ A M₁ φ
  cl : IsClosed (V : Set (AdelicBoundedContinuous k' n))
  mem : ∀ w, w ∈ V ↔ In η (placesOver₉ k' (S₁ : Set (Pl k))) A w ∧ Lev Set.univ (X.ιu M₁) w
  ki : IsSmoothTestVectorFamily X h V φ ε v
  ht : ∀ i, t' (Fin.castLE h i) = X.ιu (t i)
def RankCaseCondition (m n l : ℕ) (M' : (Ad k)ˣ) (t : Fin m → (Ad k)ˣ) (P : (Fin m → Ad k) → Prop) : Prop :=
  (m = n ∧ l + 1 = m ∧ P = cut M' ∧ ∀ i : Fin m, i.val + 1 = m → t i = 1) ∨ (m < n ∧ l = m ∧ P = fun _ => True)
structure PlaceSetDependentData (X : Dat k k') (h : m ≤ n) (D : (Ad k)ˣ) (D' : (Ad k')ˣ) (M₁ : (Ad k)ˣ) (S₁ : Finset (Pl k)) (t : Fin m → (Ad k)ˣ)
    (t' : Fin n → (Ad k')ˣ) (S : Finset (Pl k)) (r : ℕ) (M : (Ad k)ˣ) (e l : ℕ) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n)
    (P : (Fin m → Ad k) → Prop) : Prop where
  sub : S₁ ⊆ S
  compatibleData : Fit X D M₁ r S M
  pos : 0 < e
  kf : Kf X h S M e l T
  base : Base X.c D' (placesOver₉ k' (S : Set (Pl k))) t'
  cs : RankCaseCondition m n l (M ^ e) t P
end

def DatumConstantsNeZero : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Dat k k'), X.c ≠ 0 ∧ X.θ ≠ 0
def TranslateMeanProperties : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (n : ℕ) (X : Ext k k') (S : Finset (Pl k)) (M : (Ad k)ˣ)
  (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n), Mean X S M T → ‖T‖ ≤ 1 ∧ (∀ y, T * RightTranslationOperator₂ (jE y) = RightTranslationOperator₂ (jE y) * T) ∧ (∀ x, Off (S : Set (Pl k)) x → T * RightTranslationOperator₂ x = RightTranslationOperator₂ x * T) ∧
  (∀ w, IsSmoothVector₃ w → IsSmoothVector₃ (T w) ∧ ∀ N, pN N (T w) ≤ pN N w) ∧
  (∀ η A (w : AdelicBoundedContinuous k' n), (∀ u ∉ placesOver₉ k' (S : Set (Pl k)), (A u).card = n) → In η (placesOver₉ k' (S : Set (Pl k))) A w → In η (placesOver₉ k' (S : Set (Pl k))) A (T w)) ∧
  ∀ (c : k') p (w w' : AdelicBoundedContinuous k' n) (z z' : G k' n) (r : ℂ), (∀ y, glInfiniteComponent y = 1 → co c p w (z * y) = r * co c p w' (z' * y)) →
    ∀ y, glInfiniteComponent y = 1 → co c p (T w) (z * y) = r * co c p (T w') (z' * y)
def WhittakerSupportOfMean : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) (V : Submodule ℂ (AdelicBoundedContinuous k' n)) (φ : AdelicBoundedContinuous k' n)
  (ε : ℝ) v (S : Finset (Pl k)) (M : (Ad k)ˣ) (e l : ℕ) T, 0 < ε → IsSmoothTestVectorFamily X h V φ ε v → Kf X h S M e l T →
  (∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu M) w) → ∀ g : G k m, IsTrivialOff S g → IsUnipotentFromRow l ((jE (glInfiniteComponent g))⁻¹ * g) →
    (∀ x, Off (S : Set (Pl k)) x → glInfiniteComponent x = 1 → co X.c 0 (T (v (lastRow₄ (glInfiniteComponent g)))) (X.j h g * x) = 0) ∨
    ∃ u σ, ∃ r : ℝ, Uni u ∧ Near S ε M σ ∧ g = u * σ ∧ 0 ≤ r ∧ ∀ x, Off (S : Set (Pl k)) x → glInfiniteComponent x = 1 →
      co X.c 0 (T (v (lastRow₄ (glInfiniteComponent σ)))) (X.j h σ * x) = r * co X.c 0 φ x
def FourierCoefficientGaugeBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (D : (Ad k)ˣ) (C : ℝ) (N : ℕ), c ≠ 0 → IsDif D → ∃ (N' : ℕ) (B : ℝ) (M₀ : (Ad k)ˣ), 0 ≤ B ∧
  ∀ (w : AdelicBoundedContinuous k n) (M₂ : (Ad k)ˣ) (p : ℕ) (y o : G k n) (t : Fin n → (Ad k)ˣ), IsInvariantRationalUnipotentFromRow n w → IsSmoothVector₃ w → IsIntegralAdele₂ M₂.val → Lev Set.univ M₂ w → Uni y →
    o ∈ BoundedEntriesSet₂ C → ‖co c p w (y * dg t * o)‖ ≤ B * (‖w‖ + pN N' w) * ∏ i : Fin n with p ≤ i.val ∧ i.val + 1 < n, gz N (M₀ * M₂) (rt t i).val
def St_fUnit : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) η S₁ A M₁ φ V ε v t t' D D' S r M e l T P,
  TestVectorBaseData X h η S₁ A M₁ φ V ε v t t' → PlaceSetDependentData X h D D' M₁ S₁ t t' S r M e l T P → ∀ g, cutoffFirstFactor X h T v (tau m t') P 0 g ≠ 0 → ∀ u ∈ S, NK u g
def St_fSupp : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) η S₁ A M₁ φ V ε v t t' D D' S r M e l T P,
  TestVectorBaseData X h η S₁ A M₁ φ V ε v t t' → PlaceSetDependentData X h D D' M₁ S₁ t t' S r M e l T P → ∀ g, IsTrivialOff S g → cutoffFirstFactor X h T v (tau m t') P 0 (dg t * g) = 0 ∨
    ∃ u σ, ∃ r : ℝ, Uni u ∧ Near S ε M σ ∧ g = u * σ ∧ 0 ≤ r ∧ cutoffFirstFactor X h T v (tau m t') P 0 (dg t * σ) = r * co X.c 0 φ (dg t')
def St_fLow : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) η S₁ A M₁ φ V ε v t t',
  TestVectorBaseData X h η S₁ A M₁ φ V ε v t t' → ∃ ε' : ℝ, 0 < ε' ∧ ∀ D D' S r M e l T P, PlaceSetDependentData X h D D' M₁ S₁ t t' S r M e l T P →
    ∀ σ, Near S ε' (M ^ e) σ → ‖co X.c 0 φ (dg t')‖ / 2 ≤ ‖cutoffFirstFactor X h T v (tau m t') P 0 (dg t * σ)‖
def St_fGa : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) η S₁ A M₁ φ V ε v t t' D',
  TestVectorBaseData X h η S₁ A M₁ φ V ε v t t' → IsDif D' → ∃ (M₀ : (Ad k)ˣ) (K : ℕ → ℝ), ∀ D S r M e l T P, PlaceSetDependentData X h D D' M₁ S₁ t t' S r M e l T P →
    HasAllGauges (cutoffFirstFactor X h T v (tau m t') P) ∧ ∀ N, Ga 0 N M₀ (K N) (cutoffFirstFactor X h T v (tau m t') P 0)
def FirstFactorWhittakerProperty : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) η S₁ A M₁ φ V ε v t t' D D' S r M e l T P,
  TestVectorBaseData X h η S₁ A M₁ φ V ε v t t' → PlaceSetDependentData X h D D' M₁ S₁ t t' S r M e l T P →
    (∀ y g, Near (S : Set (Pl k))ᶜ 0 1 y → cutoffFirstFactor X h T v (tau m t') P 0 (g * y) = cutoffFirstFactor X h T v (tau m t') P 0 g) ∧
    Whi X h η S A t t' (cutoffFirstFactor X h T v (tau m t') P 0)
def St_fDec : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m < n) (X : Dat k k) η (w₀ : AdelicBoundedContinuous k n) M₁ (t' : Fin n → (Ad k)ˣ) (e : ℕ), 0 < m →
  X.ι = RingHom.id _ → IsChar η → IsCuspidalFunction₂ w₀ → (∀ z g, w₀ (blockScalarDiagonal n z * g) = η z * w₀ g) → IsSmoothVector₃ w₀ → Lev Set.univ M₁ w₀ → ∃ C : ℝ, ∀ (S : Finset (Pl k)) M T,
  IsModulus₂ S M → Mean X.toExt S (M ^ e) T → (∀ i, pinf (t' i).val = 1) →
    ∀ g : G k m, ‖co X.c m (RightTranslationOperator₂ (tau m t') (T w₀)) (up h.le g)‖ ≤ C * Real.exp (n * lnd g - C * ln M)

def UnipotentCompactSetClopen : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)), IsClopen {g : G k m | ∀ v ∉ S, NK v g}
def LogDetSmallNearIdentity : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (S : Set (Pl k)) M (σ : G k m), Near S ε M σ → |lnd σ| ≤ δ
def FirstFactorTorusTranslate : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) t ε₁ ε' M M' M₀ K W₀ (a : ℕ → G k m → ℂ) (b : G k m → ℂ), Fam S t ε₁ ε' M M' M₀ K W₀ a →
  (∀ y g, Near (S : Set (Pl k))ᶜ 0 1 y → b (g * y) = b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => a 0 g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => ‖a 0 g‖) →
  ∀ g, (∀ v ∉ S, NK v g) → a 0 (dg t * g) = 0 ∨ ∃ σ, ∃ r : ℝ, Near S ε₁ M σ ∧ lnd g = lnd σ ∧ 0 ≤ r ∧ a 0 (dg t * σ) = r * W₀ ∧
    ‖a 0 (dg t * g)‖ = ‖a 0 (dg t * σ)‖ ∧ a 0 (dg t * g) * b (dg t * g) = a 0 (dg t * σ) * b (dg t * σ)
def TorusTranslationIntegrability : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (H : G k m → ℂ) (t : Fin m → (Ad k)ˣ) (w : ℂ), Measurable H → IsInvariantUnipotentTrivialColumns 0 H →
  (Integrable (fun g => H g * exp (w * lnd g)) (qm k m 0) ↔ Integrable (fun g => H (dg t * g) * exp (w * lnd g)) (qm k m 0)) ∧
  ∫ g, H (dg t * g) * exp (w * lnd g) ∂qm k m 0 =
    (Real.exp (∑ i, ((m : ℝ) - 1 - 2 * i.val) * ln (t i)) : ℝ) * exp (-(w * lnd (dg t : G k m))) * ∫ g, H g * exp (w * lnd g) ∂qm k m 0
def GaugeBoundedProductIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (κ R : ℝ) (M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (Kb : ℝ), 0 < m → 0 ≤ κ → ∃ C : ℝ, ∀ a b : G k m → ℂ, (∀ N, Ga 0 N M₀ (K N) a) →
  (∀ g, ‖b g‖ ≤ Kb) → Measurable (fun g => a g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => ‖a g‖) →
  (∀ s : ℂ, κ + m < s.re → Integrable (fun g => a g * b g * exp ((s - κ) * lnd g)) (qm k m 0)) ∧
  DifferentiableOn ℂ (fun s => ∫ g in {g | 0 ≤ lnd g}, a g * b g * exp ((s - κ) * lnd g) ∂qm k m 0) {s | ‖s‖ < R} ∧
  ∀ s : ℂ, ‖s‖ < R → ‖∫ g in {g | 0 ≤ lnd g}, a g * b g * exp ((s - κ) * lnd g) ∂qm k m 0‖ ≤ C
def RamifiedIntegralOfTestFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (κ R : ℝ), 0 < m → 0 ≤ κ → 1 < R → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
  ∀ (t : Fin m → (Ad k)ˣ) (ε' Kb : ℝ) M₀ K (W₀ : ℂ) (β : ℝ), 0 < ε' → W₀ ≠ 0 → 0 < β → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ (S : Finset (Pl k)) ε₁ M M' (a : ℕ → G k m → ℂ) (b : G k m → ℂ) b₀, ε₁ ≤ ε → IsModulus₂ S M' → Fam S t ε₁ ε' M M' M₀ K W₀ a →
  (∀ g, ‖b g‖ ≤ Kb) → β ≤ ‖b₀‖ → (∀ σ, Near S ε₁ M σ → ‖b (dg t * σ) - b₀‖ ≤ ‖b₀‖ / 4) →
  (∀ y g, Near (S : Set (Pl k))ᶜ 0 1 y → b (g * y) = b g) → Measurable (fun g => a 0 g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => a 0 g * b g) →
  IsInvariantUnipotentTrivialColumns 0 (fun g => ‖a 0 g‖) →
  DifferentiableOn ℂ (fun s => ∫ g in {g | ∀ v ∉ S, NK v g}, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0)
    {s | ‖s‖ < R} ∧
  ∀ s : ℂ, ‖s‖ < R → c * Real.exp (C * ln M') ≤ ‖∫ g in {g | ∀ v ∉ S, NK v g}, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0‖
def EulerProductFromLocalFactors : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (t : Fin m → (Ad k)ˣ) (κ : ℝ)
  (H : G k m → ℂ) (E : Pl k → ℂ → ℂ) (s : ℂ), Measurable H → IsInvariantUnipotentTrivialColumns 0 H → Loc S t κ H E →
  Integrable (fun g => H (dg t * g) * exp ((s - κ) * lnd g)) (qm k m 0) →
  ∫ g in {g | ∀ v ∉ S, NK v g}, H (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0 ≠ 0 →
  HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹)
    ((∫ g, H (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0) / ∫ g in {g | ∀ v ∉ S, NK v g}, H (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0)

end GeneralLinearForms.RankinSelbergIntegrals
