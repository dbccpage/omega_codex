import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.ReductionTheory
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis
structure MatApi (R : Type) [CommRing R] (n : ℕ) : Prop where
  qs : ∀ p, IsUnipotentFromRow p (1 : GL (Fin n) R) ∧ (∀ g h : GL (Fin n) R, IsUnipotentFromRow p g → IsUnipotentFromRow p h → IsUnipotentFromRow p (g * h)) ∧ ∀ g : GL (Fin n) R, IsUnipotentFromRow p g → IsUnipotentFromRow p g⁻¹
  zs : ∀ l, IsUnipotentTrivialColumns₂ l (1 : GL (Fin n) R) ∧ (∀ g h : GL (Fin n) R, IsUnipotentTrivialColumns₂ l g → IsUnipotentTrivialColumns₂ l h → IsUnipotentTrivialColumns₂ l (g * h)) ∧ ∀ g : GL (Fin n) R, IsUnipotentTrivialColumns₂ l g → IsUnipotentTrivialColumns₂ l g⁻¹
  z0 : ∀ g : GL (Fin n) R, (Uni g ↔ IsUnipotentFromRow 0 g) ∧ (Uni g ↔ IsUnipotentTrivialColumns₂ 0 g) ∧ (Uni g ↔ IsUnipotentTrivialColumns₂ 1 g) ∧ (IsUnipotentTrivialColumns₂ n g ↔ g = 1) ∧ IsUnipotentFromRow n g ∧
    (0 < n → (IsUnipotentFromRow (n - 1) g ↔ lastRow₄ g = lastRow₄ 1)) ∧ (Uni g → GeneralLinearGroup.det g = 1)
  nor : ∀ p l (γ y : GL (Fin n) R), p ≤ l → IsUnipotentFromRow p γ → IsUnipotentTrivialColumns₂ l y → IsUnipotentTrivialColumns₂ l (γ⁻¹ * y * γ) ∧ (p < l → sup p (γ⁻¹ * y * γ) = sup p y)
  sup : ∀ p (y y' : GL (Fin n) R), Uni y → Uni y' → sup p (y * y') = sup p y + sup p y'
  col : ∀ l (x x' : Fin l → R), IsUnipotentTrivialColumns₂ l (col l x : GL (Fin n) R) ∧ (col l (x + x') : GL (Fin n) R) = col l x * col l x' ∧
    ∀ p, SymmetricFunctions.sup p (col l x : GL (Fin n) R) = if p < l ∧ l < n then lastEntry x else 0
  zc : ∀ l (y : GL (Fin n) R), IsUnipotentTrivialColumns₂ l y → ∃ x y', IsUnipotentTrivialColumns₂ (l + 1) y' ∧ y = y' * RankinSelbergDefinitions.col l x
  qz : ∀ p (h : p ≤ n) (g : GL (Fin n) R), IsUnipotentFromRow p g ↔ ∃ y a, IsUnipotentTrivialColumns₂ p y ∧ g = y * up h a
  cj : ∀ l (h : l ≤ n) (a : GL (Fin l) R) x, up h a * RankinSelbergDefinitions.col l x = RankinSelbergDefinitions.col l (a.val *ᵥ x) * up h a ∧ lastEntry (a.val *ᵥ x) = lastRow₄ a ⬝ᵥ x
  up : ∀ m (h : m ≤ n) (a : GL (Fin m) R), GeneralLinearGroup.det (up h a) = GeneralLinearGroup.det a ∧
    (∀ p ≤ m, IsUnipotentFromRow p (up h a) ↔ IsUnipotentFromRow p a) ∧ (∀ l, IsUnipotentTrivialColumns₂ l a → IsUnipotentTrivialColumns₂ l (up h a)) ∧ (∀ p, SymmetricFunctions.sup p (up h a) = SymmetricFunctions.sup p a) ∧
    (∀ i j : Fin n, (up h a).val i j = if e : i.val < m ∧ j.val < m then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0)
  reductionTheoryField1 : (∀ g : GL (Fin n) R, RankinSelbergDefinitions.up le_rfl g = g) ∧ ∀ l m (h : l ≤ m) (h' : m ≤ n), (∀ a : GL (Fin l) R, RankinSelbergDefinitions.up h' (RankinSelbergDefinitions.up h a) =
    RankinSelbergDefinitions.up (h.trans h') a) ∧ (l < m → ∀ x : Fin l → R, RankinSelbergDefinitions.up h' (RankinSelbergDefinitions.col l x) = RankinSelbergDefinitions.col l x)
  dg : (∀ t t' : Fin n → Rˣ, dg (t * t') = dg t * dg t') ∧ (∀ t : Fin n → Rˣ, GeneralLinearGroup.det (dg t) = ∏ i, t i) ∧
    (∀ i (z : Rˣ), (blockScalarDiagonal i z : GL (Fin n) R) = dg fun j => if j.val < i then z else 1) ∧
    ∀ l t (y : GL (Fin n) R), IsUnipotentTrivialColumns₂ l y → IsUnipotentTrivialColumns₂ l ((dg t)⁻¹ * y * dg t)
  lrow : ∀ g h : GL (Fin n) R, lastRow₄ (g * h) = lastRow₄ g ᵥ* h.val
  map : ∀ (R' : Type) [CommRing R'] (f : R →+* R'), (∀ l x, GeneralLinearGroup.map f (RankinSelbergDefinitions.col l x : GL (Fin n) R) = RankinSelbergDefinitions.col l (f ∘ x)) ∧
    (∀ m (h : m ≤ n) a, GeneralLinearGroup.map f (RankinSelbergDefinitions.up h a) = RankinSelbergDefinitions.up h (GeneralLinearGroup.map f a)) ∧
    (∀ t : Fin n → Rˣ, GeneralLinearGroup.map f (SymmetricFunctions.dg t) = SymmetricFunctions.dg fun i => Units.map f.toMonoidHom (t i)) ∧
    ∀ g : GL (Fin n) R, RankinSelbergDefinitions.lastRow₄ (GeneralLinearGroup.map f g) = f ∘ RankinSelbergDefinitions.lastRow₄ g ∧ (∀ p, SymmetricFunctions.sup p (GeneralLinearGroup.map f g) =
      f (SymmetricFunctions.sup p g)) ∧ (∀ p, IsUnipotentFromRow p g → IsUnipotentFromRow p (GeneralLinearGroup.map f g)) ∧ ∀ p, IsUnipotentTrivialColumns₂ p g → IsUnipotentTrivialColumns₂ p (GeneralLinearGroup.map f g)
def St_mat : Prop := ∀ (R : Type) [CommRing R] (n : ℕ), MatApi R n
def St_rep : Prop := ∀ (k : Type) [Field k] (n p : ℕ) (h : p ≤ n), 0 < p → (∀ ξ : Fin p → k, ξ ≠ 0 → lastRow₄ (rep ξ) = ξ) ∧
  ∀ γ : GL (Fin n) k, IsUnipotentFromRow p γ → ∃! ξ : {ξ : Fin p → k // ξ ≠ 0}, IsUnipotentFromRow (p - 1) (γ * (up h (rep ξ.1))⁻¹)
def St_fd : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] (Γ : Subgroup H), (∃ U ∈ 𝓝 (1 : H), ∀ γ ∈ Γ, γ ∈ U → γ = 1) → MeasurableSet (fd Γ) ∧ ∀ g, ∃! γ : Γ, γ.1 * g ∈ fd Γ
def ReductionTheoryDef4 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ), Countable {γ : GL (Fin n) k // IsUnipotentFromRow p γ} ∧ SigmaFinite (qm k n p) ∧
  (∀ f : G k n → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂Measure.haar = ∫⁻ g, ∑' γ : {γ // IsUnipotentFromRow p γ}, f (rat γ.1 * g) ∂qm k n p) ∧
  ∃ D : Set (G k n), MeasurableSet D ∧ qm k n p = Measure.haar.restrict D ∧ ∀ g, ∃! γ : {γ // IsUnipotentFromRow p γ}, rat γ.1 * g ∈ D
def St_trans : Prop := ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (F : X → ℂ) (F' : Y → ℂ)
  (c : ℝ), 0 < c → Measurable F → Measurable F' →
  (∀ h : ℂ → ℝ≥0∞, Measurable h → h 0 = 0 → ∫⁻ x, h (F x) ∂μ = ENNReal.ofReal c * ∫⁻ y, h (F' y) ∂ν) →
  (Integrable F μ ↔ Integrable F' ν) ∧ ∫ x, F x ∂μ = c * ∫ y, F' y ∂ν
def St_unf : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ) (h : p ≤ n), 0 < p → (∀ f : G k n → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow (p - 1) f →
    ∫⁻ g, f g ∂qm k n (p - 1) = ∫⁻ g, ∑' ξ : NonzeroVector k p, f (rat (up h (rep ξ.1)) * g) ∂qm k n p) ∧
  ∀ A B : G k n → ℂ, Measurable B → IsInvariantRationalUnipotentFromRow (p - 1) B → Integrable B (qm k n (p - 1)) → Rel p h A B →
    Integrable A (qm k n p) ∧ ∫ g, A g ∂qm k n p = ∫ g, B g ∂qm k n (p - 1)
structure OmApi (k : Type) [Field k] [NumberField k] (n : ℕ) : Prop where
  cpt : ∀ C, IsCompact (BoundedEntriesSet₂ C : Set (G k n))
  mul : ∀ C C', ∀ a ∈ (BoundedEntriesSet₂ C : Set (G k n)), a⁻¹ ∈ BoundedEntriesSet₂ C ∧ ∀ b ∈ BoundedEntriesSet₂ C', a * b ∈ BoundedEntriesSet₂ (n * C * C')
  nhd : (BoundedEntriesSet₂ 2 : Set (G k n)) ∈ 𝓝 1
  ko : ∀ C, ∀ a ∈ (BoundedEntriesSet₂ C : Set (G k n)), ∀ v, gv v a ∈ KO v n
  lnd : Continuous (lnd : G k n → ℝ) ∧ (∀ g h : G k n, lnd (g * h) = lnd g + lnd h) ∧ ∀ γ, lnd (rat γ : G k n) = 0
  piv : ∀ g : G k n, ∃ (a : (Ad k)ˣ) (o : G k n), o ∈ BoundedEntriesSet₂ 1 ∧ lastRow₄ g = a.val • lastRow₄ o ∧
    ∀ (z : Ad k) C, 0 ≤ C → (∀ i, z * lastRow₄ g i ∈ box C) → 0 < n → z * a.val ∈ box C
def ReductionTheoryDef3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), OmApi k n
def St_iw : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), (∃ C, ∀ g : G k n, ∃ (y o : G k n) (t : Fin n → (Ad k)ˣ), Uni y ∧ o ∈ BoundedEntriesSet₂ C ∧ g = y * dg t * o) ∧
  ∀ f : G k n → ℝ, (∀ g h, f (g * h) = f g + f h) → (∀ C, ∃ B, ∀ o ∈ BoundedEntriesSet₂ C, |f o| ≤ B) → (∀ t, f (dg t) = 0) → f = 0
def St_lin : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (g : G k n), (muP k (Fin n)).map (· ᵥ* g.val) = ENNReal.ofReal (Real.exp (-lnd g)) • muP k (Fin n)
def St_mk : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ C, 1 ≤ C ∧ ∀ (n : ℕ) (h : G k n), 0 < n →
  ∃ ξ : NonzeroVector k n, ∀ i, (zr k (-(lnd h / n))).val * (ra ξ.1 ᵥ* h.val) i ∈ box C
def St_poi : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : (Fin m → Ad k) → ℂ) (g : G k m), Continuous F → HasCompactSupport F →
  Summable (fun ξ : Fin m → k => ‖ft F (g.inv *ᵥ ra ξ)‖) → Summable (fun ξ : Fin m → k => ‖F (ra ξ ᵥ* g.val)‖) ∧
    ∑' ξ : Fin m → k, F (ra ξ ᵥ* g.val) = Real.exp (-lnd g) * ∑' ξ : Fin m → k, ft F (g.inv *ᵥ ra ξ)
def ReductionTheoryDef5 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), (Measure.haar : Measure (G k n)).IsMulRightInvariant ∧ Continuous (transposeInverse₃ : G k n → G k n) ∧
  MeasurePreserving (transposeInverse₃ : G k n → G k n) Measure.haar Measure.haar
def St_right : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ) (f : G k n → ℝ≥0∞), Measurable f → IsInvariantRationalUnipotentFromRow p f →
  (∀ y, ∫⁻ g, f (g * y) ∂qm k n p = ∫⁻ g, f g ∂qm k n p) ∧ (n ≤ p → ∫⁻ g, f (transposeInverse₃ g) ∂qm k n p = ∫⁻ g, f g ∂qm k n p)
def St_uni : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ), ∃ (ν : Measure (G k n)) (B : Set (G k n)), SigmaFinite ν ∧ (∀ᵐ y ∂ν, IsUnipotentTrivialColumns₂ l y) ∧
  (∀ z, IsUnipotentTrivialColumns₂ l z → ν.map (z * ·) = ν ∧ ν.map (· * z) = ν) ∧ ν.map (·⁻¹) = ν ∧ (∀ γ, IsUnipotentFromRow l γ → ν.map (fun y => (rat γ)⁻¹ * y * rat γ) = ν) ∧
  (l = 0 → ∀ t, ν.map (fun y => (dg t)⁻¹ * y * dg t) = ENNReal.ofReal (Real.exp (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) • ν) ∧
  MeasurableSet B ∧ ν B = 1 ∧ (∃ C, B ⊆ BoundedEntriesSet₂ C) ∧ (∀ y : G k n, IsUnipotentTrivialColumns₂ l y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ l γ}, rat γ.1 * y ∈ B) ∧
  (l < n → ∀ f : G k n → ℝ≥0∞, Measurable f → IsInvariantUnipotentTrivialColumns (l + 1) f →
    ∫⁻ y in B, f y ∂ν = ∫⁻ x in Set.univ.pi fun _ => D0 k, f (col l x) ∂muP k (Fin l))
def ReductionTheoryDef1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ) (F : G k n → ℂ), p < n → Measurable F → IsInvariantRationalUnipotentFromRow p F → IsInvariantUnipotentTrivialColumns (p + 1) F → Integrable F (qm k n p) →
  ∫ g, F g ∂qm k n p = ∫ g, avg (fun x : Fin p → Ad k => F (col p x * g)) ∂qm k n p
def St_mod : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), (∀ (f : G k n → ℝ≥0∞) t, Measurable f → IsInvariantUnipotentTrivialColumns 0 f → ∫⁻ g, f (dg t * g) ∂qm k n 0 =
    ENNReal.ofReal (Real.exp (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) * ∫⁻ g, f g ∂qm k n 0) ∧
  ∀ C, MeasurableSet {g : G k n | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ C} ∧ qm k n 0 {g | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ C} < ⊤
section
variable (k : Type) [Field k] [NumberField k] (n : ℕ)
def Rd (C : ℝ) (p : ℕ) (t : Fin n → (Ad k)ˣ) : Prop :=
  ∀ j : Fin n, j.val < p → (t j * zr k (-((∑ i with i ≤ j, ln (t i)) / (j.val + 1)))).val ∈ box C
def Red (C : ℝ) : Prop := 1 ≤ C ∧ ∀ p (g : G k n), ∃ γ y t o, IsUnipotentFromRow p γ ∧ Uni y ∧ o ∈ BoundedEntriesSet₂ C ∧ rat γ * g = y * dg t * o ∧ Rd k n C p t
def cR : ℝ := if h : ∃ C, Red k n C then h.choose else 0
variable {k n}
def Ga (p N : ℕ) (M : (Ad k)ˣ) (K : ℝ) (A : G k n → ℂ) : Prop := Gauge p n (cR k n) N M K A
end
def St_red : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), Red k n (cR k n)
def St_tor : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ) (C : ℝ), 0 < p → p ≤ n → ∃ N : ℕ, ∀ M, ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ ρ : ℝ → ℝ≥0∞, Measurable ρ →
  ∫⁻ t in {t : Fin n → (Ad k)ˣ | Rd k n C p t}, ENNReal.ofReal ((∏ i : Fin n with p ≤ i.val, gz N M (rt t i).val) *
    Real.exp (-∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) * ρ (∑ i, ln (t i)) ∂(Measure.pi fun _ => Measure.haar) ≤
  B * ∫⁻ x, ρ x * ENNReal.ofReal (Real.exp (-((n : ℝ) - p) * x))
def St_tor0 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (σ : ℝ), n < σ → ∃ N : ℕ, ∀ M, ∫⁻ t : Fin n → (Ad k)ˣ, ENNReal.ofReal ((∏ i, gz N M (rt t i).val) *
    Real.exp (∑ i, (σ - ((n : ℝ) - 1 - 2 * i.val)) * ln (t i))) ∂(Measure.pi fun _ => Measure.haar) < ⊤
def ReductionTheoryDef2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ) (C : ℝ), ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (A : G k n → ℝ≥0∞) (F : (Fin n → (Ad k)ˣ) → ℝ≥0∞), Measurable F →
  (∀ g, ∃ (γ : GL (Fin n) k) (y o : G k n) (t : Fin n → (Ad k)ˣ), IsUnipotentFromRow p γ ∧ Uni y ∧ o ∈ BoundedEntriesSet₂ C ∧ rat γ * g = y * dg t * o ∧ ∀ c, dg c ∈ BoundedEntriesSet₂ 2 → A g ≤ F (t * c)) →
  ∫⁻ g, A g ∂qm k n p ≤ B * ∫⁻ t, F t * ENNReal.ofReal (Real.exp (-∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i)))
    ∂(Measure.pi fun _ => Measure.haar)
def St_int : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ), 0 < p → p ≤ n → ∃ N : ℕ, ∀ M, ∃ B : ℝ, 0 ≤ B ∧ ∀ (K x : ℝ) (A : G k n → ℂ), IsInvariantRationalUnipotentFromRow p A →
  Ga p N M K A → ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖A g‖ₑ ∂qm k n p ≤ ENNReal.ofReal (B * K * Real.exp (-((n : ℝ) - p) * x))
def St_int0 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (σ : ℝ), n < σ → ∃ N : ℕ, ∀ M, ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : ℝ) (A : G k n → ℂ), Ga 0 N M K A → IsInvariantRationalUnipotentFromRow 0 (fun g => ‖A g‖) →
  ∫⁻ g, ‖A g‖ₑ * ENNReal.ofReal (Real.exp (σ * lnd g)) ∂qm k n 0 ≤ ENNReal.ofReal (B * K)
def St_sl : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), 0 < n → ∃ B : ℝ, ∀ (u C : ℝ) (F : G k n → ℂ), Measurable F → IsInvariantRationalUnipotentFromRow n F → (∀ g, ‖F g‖ ≤ C) →
  (∀ x g, F (blockScalarDiagonal n (zr k x) * g) = exp (-(n * u * x) * I) * F g) → ‖per u F‖ ≤ B * C ∧
  IntegrableOn F {g | lnd g ∈ Set.Icc (0 : ℝ) 1} (qm k n n) ∧ (∀ y : G k n, per u (fun g : G k n => F (g * y)) = exp (-(u * lnd y) * I) * per u F) ∧
  (∀ s : ℂ, 0 < s.re → IntegrableOn (fun g => F g * exp (s * lnd g)) {g | lnd g < 0} (qm k n n) ∧
    ∫ g in {g | lnd g < 0}, F g * exp (s * lnd g) ∂qm k n n = per u F / (s - u * I)) ∧
  (Continuous F → F ≠ 0 → 0 < (per 0 fun g => F g * conj (F g)).re)
def St_vol : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), ∃ (c : ℝ) (A : ℕ), 0 < c ∧ ∀ (ε : ℝ) M, 0 < ε → ε ≤ 1 / 2 → IsModulus₂ Set.univ M →
  MeasurableSet {y : G k n | Near Set.univ ε M y} ∧
  ENNReal.ofReal (c * ε ^ A * Real.exp (A * ln M)) ≤ Measure.haar {y : G k n | Near Set.univ ε M y} ∧
  ∀ f : G k n → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow 0 f → (∀ y, Near Set.univ ε M y → 1 ≤ f y) →
    ENNReal.ofReal (c * ε ^ A * Real.exp (A * ln M)) ≤ ∫⁻ g, f g ∂qm k n 0
def NK {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k) (g : G k n) : Prop := ∃ y, Uni y ∧ y * gv v g ∈ KO v n
def St_eu1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (H : G k n → ℂ) (c : (Fin n → ℤ) → ℂ), Unif v ϖ →
  Measurable H → IsInvariantUnipotentTrivialColumns 0 H → (∀ g l, NK v g → H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = c l * H g) → IsClopen {g : G k n | NK v g} ∧
  (∫⁻ g, ‖H g‖ₑ ∂qm k n 0 = (∑' l, ‖c l * (q v : ℂ) ^ twoRhoPairing l‖ₑ) * ∫⁻ g in {g | NK v g}, ‖H g‖ₑ ∂qm k n 0) ∧
  (Integrable H (qm k n 0) → HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l * ∫ g in {g | NK v g}, H g ∂qm k n 0) (∫ g, H g ∂qm k n 0))
def St_eu : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (S : Finset (Pl k)) (H : G k n → ℂ) (E : Pl k → ℂ), Measurable H → IsInvariantUnipotentTrivialColumns 0 H →
  Integrable H (qm k n 0) → (∀ v ∉ S, ∃ (ϖ : (v.adicCompletion k)ˣ) (c : (Fin n → ℤ) → ℂ), Unif v ϖ ∧ (∀ g (l : Fin n → ℤ), NK v g → H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = c l * H g) ∧
    ∀ L, HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l) L → L * E v = 1) → ∫ g in {g | ∀ v ∉ S, NK v g}, H g ∂qm k n 0 ≠ 0 →
  HasProd (fun v : {v // v ∉ S} => (E v)⁻¹) ((∫ g, H g ∂qm k n 0) / ∫ g in {g | ∀ v ∉ S, NK v g}, H g ∂qm k n 0)

end GeneralLinearForms.ReductionTheory
