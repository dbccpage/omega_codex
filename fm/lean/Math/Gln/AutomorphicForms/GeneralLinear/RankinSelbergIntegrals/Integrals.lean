import Gln.AutomorphicForms.GeneralLinear.SmoothVectors.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃
section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}
def cut (M : (Ad k)ˣ) (x : Fin m → Ad k) : Prop := ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - lastRow₄ 1 i))
def HasAllGauges (A : ℕ → G k m → ℂ) : Prop := ∀ p < m, ∀ N, ∃ M K, Ga p N M K (A p)
def Good (S : Finset (Pl k)) (E : Pl k → ℂ → ℂ) (s₀ : ℂ) (σ₀ R B : ℝ) (P : Prop) : Prop := ∃ H : ℂ → ℂ,
  DifferentiableOn ℂ H {s | 0 < s.re ∧ ‖s‖ < R} ∧ (∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖H s‖ ≤ B) ∧
  (∀ s : ℂ, σ₀ < s.re → ‖s‖ < R → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (H s / (s - s₀))) ∧ (‖s₀‖ < R → H s₀ ≠ 0 → P)
def Loc (S : Finset (Pl k)) (t : Fin m → (Ad k)ˣ) (κ : ℝ) (H : G k m → ℂ) (E : Pl k → ℂ → ℂ) : Prop := ∀ v ∉ S,
  ∃ (ϖ : (v.adicCompletion k)ˣ) (c : (Fin m → ℤ) → ℂ), Unif v ϖ ∧
    (∀ g (l : Fin m → ℤ), gv v g ∈ KO v m → H (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = c l * H (dg t * g)) ∧ ∀ X L : ℂ, X ≠ 0 →
      HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l * (((q v ^ κ : ℝ) : ℂ) * X) ^ ∑ j, l j) L → L * E v X = 1
structure Fit (X : Dat k k') (D M₁ : (Ad k)ˣ) (r : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ) : Prop where
  md : IsModulus₂ S M
  le : IsIntegralAdele₂ (M * M₁⁻¹).val
  lt : ∀ v ∈ S, ‖pv v M.val‖ < ‖(r : v.adicCompletion k)‖ ^ 2
  th : ∀ w ∈ placesOver₉ k' (S : Set (Pl k)), ‖pv w (algebraMap k' _ X.θ * X.ι (M * D).val)‖ ≤ 1
variable [AdeleTopologyProperties k]
def Cont (H : G k m → ℂ) (κ : ℝ) (s₀ P : ℂ) (K : ℝ) : Prop := ∃ J : ℂ → ℂ, DifferentiableOn ℂ J {s | 0 < s.re} ∧
  (∀ s : ℂ, 0 < s.re → ‖J s‖ ≤ K * (1 + 1 / s.re)) ∧ ‖P‖ ≤ K ∧
  ∀ s : ℂ, κ + m < s.re → ∫ g in {g | lnd g < 0}, H g * exp ((s - κ) * lnd g) ∂qm k m 0 = J s + P / (s - s₀)
structure Fam (S : Finset (Pl k)) (t : Fin m → (Ad k)ˣ) (ε ε' : ℝ) (M M' M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (W₀ : ℂ)
    (a : ℕ → G k m → ℂ) : Prop where
  gall : HasAllGauges a
  ga : ∀ N, Ga 0 N M₀ (K N) (a 0)
  kin : ∀ y g, Near (S : Set (Pl k))ᶜ 0 1 y → a 0 (g * y) = a 0 g
  supp : ∀ g, IsTrivialOff S g → a 0 (dg t * g) = 0 ∨ ∃ u σ, ∃ r : ℝ, Uni u ∧ Near S ε M σ ∧ g = u * σ ∧ 0 ≤ r ∧ a 0 (dg t * σ) = r * W₀
  low : ∀ σ, Near S ε' M' σ → ‖W₀‖ / 2 ≤ ‖a 0 (dg t * σ)‖
variable [AdeleTopologyProperties k']
def Whi (X : Dat k k') (h : m ≤ n) (η : (Ad k')ˣ →* ℂ) (S : Finset (Pl k)) (A : Sys k') (t : Fin m → (Ad k)ˣ)
    (t' : Fin n → (Ad k')ˣ) (a : G k m → ℂ) : Prop := ∀ v ∉ S, ∀ g, gv v g ∈ KO v m → ∃ φ : AdelicBoundedContinuous k' n, In η (placesOver₉ k' (S : Set (Pl k))) A φ ∧
  ∀ ϖ (l : Fin m → ℤ), Unif v ϖ → a (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) =
    if 0 ≤ lastEntry l ∨ m < n then co X.c 0 φ (dg t' * X.j h (finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) * X.j h g) else 0
structure IsPreparedCuspForm (X : Dat k k') (η : (Ad k')ˣ →* ℂ) (S : Finset (Pl k)) (A : Sys k') (M : (Ad k)ˣ) (φ : AdelicBoundedContinuous k' n) : Prop where
  ch : IsChar η
  mem : In η (placesOver₉ k' (S : Set (Pl k))) A φ
  sm : IsSmoothVector₃ φ
  md : IsModulus₂ S M
  lev : Lev Set.univ (X.ιu M) φ
end

structure ExtensionEmbeddingProperties {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Ext k k') {m n : ℕ}
    (h : m ≤ n) : Prop where
  cont : Continuous (X.j h)
  itg : ∀ x, IsIntegralAdele₂ (X.ι x) ↔ IsIntegralAdele₂ x
  le : ∀ (w : Pl k') x y, ‖pv w (X.ι x)‖ ≤ ‖pv w (X.ι y)‖ ↔ ‖pv (w.under (𝓞 k)) x‖ ≤ ‖pv (w.under (𝓞 k)) y‖
  om : ∀ C, 1 ≤ C → ∀ o ∈ BoundedEntriesSet₂ C, X.j h o ∈ BoundedEntriesSet₂ C
  rat : ∀ γ, X.j h (rat γ) = rat (up h (GeneralLinearGroup.map (algebraMap k k') γ))
  inf : ∀ g, glInfiniteComponent (X.j h g) = up h (GeneralLinearGroup.map X.ιE.toRingHom (glInfiniteComponent g))
  fin : ∀ w v e g, gv w (X.j h g) = up h (GeneralLinearGroup.map (X.loc w v e) (gv v g))
  ko : ∀ w v e, ∀ y ∈ KO v m, up h (GeneralLinearGroup.map (X.loc w v e) y) ∈ KO w n
  near : ∀ S ε M y, Near S ε M y → Near (placesOver₉ k' (S : Set (Pl k))) ε (X.ιu M) (X.j h y)
  char : ∀ η, IsChar η → IsChar (η.comp X.ιu)
def ExtensionEmbeddingPropertiesHold : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Ext k k') (m n : ℕ) (h : m ≤ n), ExtensionEmbeddingProperties X h
def ExistsPreparedData : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (X : Dat k k') (f : Form k') (S : Finset (Pl k)) (A : Sys k') (c : k') D t, c ≠ 0 → IsDif D →
  ParUp f S A → Base c D (placesOver₉ k' (S : Set (Pl k))) t → ∃ η M, ∃ φ : AdelicBoundedContinuous k' f.n, IsPreparedCuspForm X η S A M φ ∧ co c 0 φ (dg t) ≠ 0 ∧
    ∀ w ∉ placesOver₉ k' (S : Set (Pl k)), (A w).prod ≠ 0
def RankinSelbergAuxiliaryStatement : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Dat k k') (D M₁ : (Ad k)ˣ) (r : ℕ) (S₁ : Finset (Pl k)), 0 < r → IsModulus₂ S₁ M₁ →
  ∃ C : ℝ, ∀ S ⊇ S₁, ∃ M, Fit X D M₁ r S M ∧ -ln M ≤ C * lg S
def TestVectorFamilyEqualRank : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (n : ℕ) (X : Dat k k') η (S₁ : Finset (Pl k)) A M₁ (φ : AdelicBoundedContinuous k' n) (t : Fin n → (Ad k)ˣ) D D' (ε : ℝ),
  0 < n → 0 < ε → IsDif D → IsDif D' → IsPreparedCuspForm X η S₁ A M₁ φ → (∀ i, i.val + 1 = n → t i = 1) →
  ∃ (v : (Fin n → EE k) → AdelicBoundedContinuous k' n) (ε' : ℝ) (M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (e : ℕ), ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ v 0 = 0 ∧
    0 < ε' ∧ ∀ S ⊇ S₁, ∀ r M, Fit X D M₁ r S M → Base X.c D' (placesOver₉ k' (S : Set (Pl k))) (X.ιu ∘ t) → ∃ T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n, ‖T‖ ≤ 1 ∧
      (∀ x, In η (placesOver₉ k' (S : Set (Pl k))) A (T (v x))) ∧ In η (placesOver₉ k' (S : Set (Pl k))) A (T (∫ x, v x)) ∧ ∀ Φ : (Fin n → Ad k) → AdelicBoundedContinuous k' n,
      (∀ x, Φ x = if cut (M ^ e) x then T (v (pinf ∘ x)) else 0) → Continuous Φ ∧ (∀ x, IsCuspidalFunction₂ (Φ x)) ∧
        Fam S t ε ε' M (M ^ e) M₀ K (co X.c 0 φ (dg (X.ιu ∘ t))) (fun p g => co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)) ∧
        Whi X le_rfl η S A t (X.ιu ∘ t) fun g => co X.c 0 (Φ (lastRow₄ g)) (X.j le_rfl g)
def TestVectorFamilyLowerRank : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m < n) (X : Dat k k) η (S₁ : Finset (Pl k)) A M₁ (φ : AdelicBoundedContinuous k n) (t' : Fin n → (Ad k)ˣ) D
  (ε : ℝ), 0 < m → 0 < ε → X.ι = RingHom.id _ → IsDif D → IsPreparedCuspForm X η S₁ A M₁ φ →
  ∃ (ε' C : ℝ) (M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (e : ℕ), 0 < ε' ∧ ∀ S ⊇ S₁, ∀ r M, Fit X D M₁ r S M → Base X.c D S t' → ∃ w : AdelicBoundedContinuous k n, IsCuspidalFunction₂ w ∧
    (∀ g : G k m, ‖co X.c m w (up h.le g)‖ ≤ C * Real.exp (n * lnd g - C * ln M)) ∧
    Fam S (t' ∘ Fin.castLE h.le) ε ε' M (M ^ e) M₀ K (co X.c 0 φ (dg t')) (fun p g => co X.c p w (up h.le g)) ∧
    Whi X h.le η S A (t' ∘ Fin.castLE h.le) t' fun g => co X.c 0 w (up h.le g)
def UnfoldingAlongTower : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (A : ℕ → G k m → ℂ) (Θ : G k m → ℂ) (s : ℂ), 0 < m → Tow A → HasAllGauges A → Rel m le_rfl Θ (A (m - 1)) →
  m < s.re → ∫ g in {g | lnd g < 0}, A 0 g * exp (s * lnd g) ∂qm k m 0 = ∫ g in {g | lnd g < 0}, Θ g * exp (s * lnd g) ∂qm k m m
def MellinIntegralSlabBound : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (K : ℝ), AEStronglyMeasurable F μ →
  Measurable l → 0 ≤ K → (∀ x : ℝ, x + 1 ≤ 0 → ∫⁻ g in {g | l g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂μ ≤ ENNReal.ofReal K) →
  DifferentiableOn ℂ (fun s => ∫ g in {g | l g < 0}, F g * exp (s * l g) ∂μ) {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re →
    IntegrableOn (fun g => F g * exp (s * l g)) {g | l g < 0} μ ∧ ‖∫ g in {g | l g < 0}, F g * exp (s * l g) ∂μ‖ ≤ K * (1 + 1 / s.re)
def St_dual : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ), 0 < m → ∃ (N : ℕ) (C : ℝ), ∀ (M : (Ad k)ˣ) (x : ℝ), IsModulus₂ Set.univ M → x ≤ 0 →
  ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ∑' ξ : NonzeroVector k m, ENNReal.ofReal (∏ i, gz N M ((g.inv *ᵥ ra ξ.1) i)) ∂qm k m m ≤
    ENNReal.ofReal (C * Real.exp (x - C * ln M))
def St_con1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (v : (Fin m → EE k) → V), 0 < m → ContDiff ℝ ∞ v → HasCompactSupport v → v 0 = 0 → ∃ C : ℝ, ∀ M (L : V →L[ℂ] AdelicBoundedContinuous k m) (u : ℝ)
  (A : ℕ → G k m → ℂ), IsModulus₂ Set.univ M →
  (∀ x, IsInvariantRationalUnipotentFromRow m (L (v x)) ∧ ∀ y g, L (v x) (blockScalarDiagonal m (zr k y) * g) = exp (-(m * u * y) * I) * L (v x) g) → Tow A → HasAllGauges A →
  (∀ g, A (m - 1) g = if cut M (lastRow₄ g) then L (v (pinf ∘ lastRow₄ g)) g else 0) →
  ∃ P, Cont (A 0) 0 (1 + u * I) P (C * ‖L‖ * Real.exp (-C * ln M)) ∧ (P ≠ 0 → per u (L (∫ x, v x)) ≠ 0)
def St_con3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ), 0 < m → ∃ C : ℝ, ∀ (A : ℕ → G k m → ℂ) (Θ : G k m → ℂ) (κ K : ℝ) s₀, Tow A → HasAllGauges A →
  Rel m le_rfl Θ (A (m - 1)) → Measurable Θ → IsInvariantRationalUnipotentFromRow m Θ → 0 ≤ K → (∀ g, lnd g ≤ 0 → ‖Θ g‖ ≤ K * Real.exp (κ * lnd g)) →
  Cont (A 0) κ s₀ 0 (C * K)
def St_end : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (κ R : ℝ), 0 < m → 0 ≤ κ → 1 < R → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ (t : Fin m → (Ad k)ˣ) (ε' Kb : ℝ) M₀ K
  (W₀ s₀ : ℂ) (β : ℝ), 0 < ε' → W₀ ≠ 0 → 0 < β → s₀.re = 1 → ∃ C : ℝ, ∀ (S : Finset (Pl k)) ε₁ M M' (a : ℕ → G k m → ℂ) (b : G k m → ℂ) b₀ E P K',
  ε₁ ≤ ε → IsModulus₂ S M' → Fam S t ε₁ ε' M M' M₀ K W₀ a → (∀ g, ‖b g‖ ≤ Kb) → β ≤ ‖b₀‖ →
  (∀ σ, Near S ε₁ M σ → ‖b (dg t * σ) - b₀‖ ≤ ‖b₀‖ / 4) → (∀ y g, Near (S : Set (Pl k))ᶜ 0 1 y → b (g * y) = b g) →
  Measurable (fun g => a 0 g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => a 0 g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => ‖a 0 g‖) →
  Loc S t κ (fun g => a 0 g * b g) E → Cont (fun g => a 0 g * b g) κ s₀ P K' →
  Good S E s₀ (κ + m) R (C * (1 + K') * Real.exp (-C * ln M')) (P ≠ 0)
def padWithZeros (n : ℕ) {m : ℕ} (l : Fin m → ℤ) : Fin n → ℤ := fun i => if h : i.val < m then l ⟨i, h⟩ else 0
def PairLocalPieriSeries : Prop := ∀ (m n : ℕ) (a b : Multiset ℂ) s t (Q : ℝ) (e X L : ℂ), 0 < m → m ≤ n → 0 < Q → Pieri (n := n) a s → Pieri (n := m) b t →
  s 0 = 1 → t 0 = 1 → HasSum (fun l : Fin m → ℤ => (if 0 ≤ lastEntry l ∨ m < n then s (padWithZeros n l) / (√Q : ℂ) ^ twoRhoPairing (padWithZeros n l) *
    (t l / (√Q : ℂ) ^ twoRhoPairing l) * e ^ ∑ j, l j else 0) * (Q : ℂ) ^ twoRhoPairing l * (((Q ^ (((n : ℝ) - m) / 2) : ℝ) : ℂ) * X) ^ ∑ j, l j) L →
  L * eulerFactorPolynomial (ten a b) (e * X) = 1
def AsaiLocalPieriSeries : Prop := ∀ (n : ℕ) (a : Multiset ℂ) s (X L : ℂ), 0 < n → Pieri (n := n) a s → s 0 = 1 →
  HasSum (fun l : Fin n → ℤ => (if 0 ≤ lastEntry l then s l else 0) * X ^ ∑ j, l j) L → L * (eulerFactorPolynomial a X * eulerFactorPolynomial (exteriorSquareParameters a) (X ^ 2)) = 1
def PairIntegrandLocalFactors : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m ≤ n) (X : Dat k k) η η' χ (S : Finset (Pl k)) A B t t' D (e : Pl k → ℂ) (a : G k m → ℂ)
  (φ' : AdelicBoundedContinuous k m), 0 < m → X.ι = RingHom.id _ → IsDif D → Whi X h η S A t t' a → In η' S B φ' → Base X.c D S t' → Base (-1) D S t →
  (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v) ∧ (A v).prod ≠ 0 ∧ (B v).prod ≠ 0) → a (dg t) ≠ 0 → co (-1) 0 φ' (dg t) ≠ 0 →
  Loc S t (((n : ℝ) - m) / 2) (fun g => a g * (co (-1) 0 φ' g * χ (GeneralLinearGroup.det g))) fun v Y => eulerFactorPolynomial (ten (A v) (B v)) (e v * Y)
def AsaiIntegrandLocalFactors : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (n : ℕ) (X : Dat k k') η χ (S : Finset (Pl k)) A D (e : Pl k → ℂ) (a : G k n → ℂ) E, 0 < n → IsDif D →
  Whi X le_rfl η S A 1 1 a → Base X.c D (placesOver₉ k' (S : Set (Pl k))) (1 : Fin n → _) → (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v) ∧ (Split k' v ∨ Inert k' v) ∧
    AsaiAt 1 A (e v) v (E v)) → (∀ w ∉ placesOver₉ k' (S : Set (Pl k)), (A w).prod ≠ 0 ∧ w.asIdeal.ramificationIdx (𝓞 k) = 1) → a 1 ≠ 0 →
  Loc S 1 0 (fun g => a g * χ (GeneralLinearGroup.det g)) E
def PairPeriodUnramifiedCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (φ φ' : AdelicBoundedContinuous k n) χ (u : ℝ) v a b e, 0 < n → IsInvariantRationalUnipotentFromRow n φ → IsInvariantRationalUnipotentFromRow n φ' → IsChar χ → IsUnramifiedWithValueAt χ v e →
  Sat v φ a → Sat v φ' b → (∀ y g g', φ (blockScalarDiagonal n (zr k y) * g) * φ' (blockScalarDiagonal n (zr k y) * g') * χ (zr k y ^ n) =
    exp (-(n * u * y) * I) * (φ g * φ' g')) → per u (fun g => φ g * (φ' g * χ (GeneralLinearGroup.det g))) ≠ 0 →
  a = b.map fun z => (qs v (u * I))⁻¹ / e / z
def AsaiPeriodUnramifiedCharacter : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (n : ℕ) (X : Ext k k') (φ : AdelicBoundedContinuous k' n) χ (u : ℝ) v (w w' : Pl k') a b e, 0 < n → IsInvariantRationalUnipotentFromRow n φ → IsChar χ →
  IsUnramifiedWithValueAt χ v e → Split k' v → w ≠ w' → w.under (𝓞 k) = v → w'.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 →
  w'.asIdeal.ramificationIdx (𝓞 k) = 1 → Sat w φ a → Sat w' φ b →
  (∀ y g, φ (blockScalarDiagonal n (X.ιu (zr k y)) * g) * χ (zr k y ^ n) = exp (-(n * u * y) * I) * φ g) →
  per u (fun g => φ (X.j le_rfl g) * χ (GeneralLinearGroup.det g)) ≠ 0 → a = b.map fun z => (qs v (u * I))⁻¹ / e / z
def St_tri : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ), ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℕ) (χ : (Ad k)ˣ →* ℂ), 0 < r → χ ^ r = 1 → (∀ x, χ (zr k x) = 1) ∧
  ∀ (S : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k m), (∀ v ∈ S, ‖pv v M.val‖ < ‖(r : v.adicCompletion k)‖ ^ 2) → Near S ε M y →
    χ (GeneralLinearGroup.det y) = 1
def IntegralPropertyForPairs (k : Type) [Field k] [NumberField k] (c : ℕ → ℕ → Prop) : Prop := ∃ S₀ : Finset (Pl k), ∀ (f g : Form k) (S₁ : Finset (Pl k)) a b, c g.n f.n → Par f S₁ a →
  Par g S₁ b → ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ (r : ℕ) (R : ℝ), 0 < r → 1 < R → ∃ C : ℝ, ∀ S ⊇ S₁, S ∩ S₀ ⊆ S₁ → ∀ χ (e : Pl k → ℂ), IsChar χ →
    χ ^ r = 1 → (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)) → Good S (fun v Y => eulerFactorPolynomial (ten (a v) (b v)) (e v * Y)) (1 + u * I) σ₀ R
      (Real.exp (C * lg S)) (∀ v ∉ S, a v = (b v).map fun z => (qs v (u * I))⁻¹ / e v / z)
def St_I1 : Prop := ∀ (k : Type) [Field k] [NumberField k], IntegralPropertyForPairs k (· = ·)
def St_I3 : Prop := ∀ (k : Type) [Field k] [NumberField k], IntegralPropertyForPairs k (· < ·)
def St_I2 : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 → ∃ S₀ : Finset (Pl k), ∀ (f : Form k') χ₀, ∀ S₁ ⊇ S₀, ∀ A (l : Pl k → ℂ),
  ParUp f S₁ A → IsChar χ₀ → (∀ v ∉ S₁, IsUnramifiedWithValueAt χ₀ v (l v)) → ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ (r : ℕ) (R : ℝ), 0 < r → 1 < R → ∃ C : ℝ, ∀ S ⊇ S₁,
    ∀ χ (e : Pl k → ℂ) E, IsChar χ → χ ^ r = 1 → (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v) ∧ AsaiAt 1 A (l v * e v) v (E v)) →
    Good S E (1 + u * I) σ₀ R (Real.exp (C * lg S)) (∀ v ∉ S, ∀ w w' : Pl k', w ≠ w' → w.under (𝓞 k) = v → w'.under (𝓞 k) = v →
      A w = (A w').map fun z => (qs v (u * I))⁻¹ / (l v * e v) / z)

end GeneralLinearForms.RankinSelbergIntegrals
