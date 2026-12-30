import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.LocalSphericalIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

def LocalHaarMeasureProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), ProperSpace (kv v) ∧ (normalizedLocalHaarMeasure v).IsAddHaarMeasure ∧ normalizedLocalHaarMeasure v {x | ‖x‖ ≤ 1} = 1 ∧
  (∀ c : (kv v)ˣ, (normalizedLocalHaarMeasure v).map (c.val * ·) = ENNReal.ofReal ‖c.val‖⁻¹ • normalizedLocalHaarMeasure v ∧ ‖c.val‖ = q v ^ (-od c.val) ∧
    Valued.v c.val = WithZero.exp (-od c.val) ∧ (Unif v c → od c.val = 1) ∧ ∀ c' : (kv v)ˣ, od (c * c').val = od c.val + od c'.val) ∧
  ∀ (ι : Type) [Fintype ι] (L : (ι → kv v) ≃+ (ι → kv v)), Continuous L → Continuous L.symm → (∀ x, ‖L x‖ ≤ 1 ↔ ‖x‖ ≤ 1) →
    MeasurePreserving L (localProductMeasure v ι) (localProductMeasure v ι)
def St_geo : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (f : kv v → ℂ) (Y : ℂ), ‖q v * Y‖ < 1 →
  (∀ (A B : ℂ) (m : ℤ), (∀ y, ‖y‖ ≤ q v ^ m → f y = A) → (∀ (y : (kv v)ˣ) (j : ℕ), od y.val = -(m + j + 1) → f y.val = B * Y ^ (j + 1)) →
    ∫ y, f y ∂normalizedLocalHaarMeasure v = (q v : ℂ) ^ m * (A + B * (1 - (q v : ℂ)⁻¹) * (q v * Y / (1 - q v * Y)))) ∧
  (Continuous f → (∃ (C : ℝ) (m : ℕ), ∀ (y : (kv v)ˣ) (j : ℕ), m ≤ j → od y.val = -j → ‖f y.val‖ ≤ C * ‖Y‖ ^ j) → Integrable f (normalizedLocalHaarMeasure v))
structure KvApi {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ) : Prop where
  one : Kv θ 0 (1 : SpinorGL (kv v) n)
  mul : ∀ r r' (g g' : SpinorGL (kv v) n), Kv θ r g → (Kv θ r' g' → Kv θ (r + r') (g * g')) ∧ Kv θ (-r) g⁻¹ ∧ (Kv θ r' g → r = r')
  dia : ∀ z : (kv v)ˣ, Kv θ (2 * od z.val) (blockScalarDiagonal (2 ^ n) z : SpinorGL (kv v) n)
  lv : ∀ h ∈ KO v n, Kv θ 0 (lv h)
  w : ∀ (t : (kv v)ˣ) (I : Finset (Fin n)), od t.val = θ → Kv θ (θ * I.card) (SpinorDefinitions.lv (dg fun i => if i ∈ I then t else 1) * wI _ I)
  nn : ∀ x : RadicalRoot d n → kv v, ((∀ α, ‖x α‖ ^ 2 ≤ q v ^ (-θ * ({α.1.1, α.1.2} : Finset _).card)) → Kv θ 0 (nn x)) ∧
    ((∀ α, ‖x α‖ ^ 2 ≤ q v ^ (θ * ({α.1.1, α.1.2} : Finset _).card)) → Kv θ 0 (nb x))
  m1 : ∀ (t : (kv v)ˣ) (α : RadicalRoot d n), od t.val = θ → α.1.1 = α.1.2 → Kv θ θ (SpinorDefinitions.lv (dg fun i => if i = α.1.1 then t else 1) * mm α 1)
  par : ∀ (a : ParabolicCoordinates d n (kv v)) r, Kv θ r (pp a) → r = 2 * od a.2.1.val ∧ a.2.2 ∈ KO v n ∧ Kv θ 0 (SpinorDefinitions.nn a.1) ∧
    (0 ≤ θ → ∀ α, ‖a.1 α‖ ≤ 1)
  ko : ∀ g : SpinorGL (kv v) n, (Kv 0 0 g ↔ g ∈ KO v _) ∧ ∀ r, Kv 0 r g → Even r
  top : ∀ r, IsOpen {g : SpinorGL (kv v) n | Kv θ r g} ∧ IsCompact {g : SpinorGL (kv v) n | Kv θ r g}
def LocalSphericalDataStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ), KvApi v n d θ
def IwasawaDecompositionLocal : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ), ∀ g ∈ SpinorNormaliser (kv v) n d, ∃ (a : ParabolicCoordinates d n (kv v)) (κ : SpinorGL (kv v) n) (r : ℤ),
  κ ∈ SpinorNormaliser _ n d ∧ Kv θ r κ ∧ g = pp a * κ
def CartanDecompositionLocal : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (kv v)ˣ), Unif v ϖ → ∀ g : GL (Fin n) (kv v), ∃ l : Fin n → ℤ, Antitone l ∧
  ∃ x ∈ KO v n, ∃ x' ∈ KO v n, g = x * dg (fun i => ϖ ^ l i) * x'
def SphericalFunctionUniqueness : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (kv v)ˣ) (a : Multiset ℂ) (ω : GL (Fin n) (kv v) → ℂ), Unif v ϖ → a.card = n → a.prod ≠ 0 →
  Sph ϖ a ω → (∀ x ∈ KO v n, ∀ g, ω (x * g) = ω g) → ω 1 = 0 → ω = 0
def BorelVectorSpherical : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (kv v)ˣ) (z : Fin n → ℂ), Unif v ϖ → (∀ i, z i ≠ 0) →
  ∃ ω, IsBorelSphericalVector z ω ∧ Sph ϖ (Finset.univ.val.map z) ω
def ZonalFunctionIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (kv v)ˣ), Unif v ϖ → ∃ (_ : MeasurableSpace (KO v n)) (_ : BorelSpace (KO v n))
  (ν : Measure (KO v n)), IsProbabilityMeasure ν ∧ CompactSpace (KO v n) ∧ SecondCountableTopology (KO v n) ∧
    ∀ a ω, Sph ϖ a ω → ω 1 = 1 → Continuous ω ∧ Zon ϖ a fun g => ∫ x, ω (x.1 * g) ∂ν
def St_sec : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ) (ε Y : ℂ), ε ≠ 0 → Y ≠ 0 →
  (∀ ω, (∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) → ∃ F, IsSec d θ ε Y ω F) ∧ ∀ F : SpinorGL (kv v) n → ℂ,
    (∀ g ∈ SpinorNormaliser _ n d, ∀ κ ∈ SpinorNormaliser _ n d, Kv θ 0 κ → F (g * κ) = F g) → ContinuousOn F (SpinorNormaliser (kv v) n d)
def St_ch0 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ) (ε Y : ℂ) (z : Fin n → ℂ) (ω : GL (Fin n) (kv v) → ℂ) F, ε ≠ 0 → Y ≠ 0 → (∀ i, z i ≠ 0) →
  IsBorelSphericalVector z ω → IsSec d θ ε Y ω F → F 1 = 1 ∧ ChamberTransformationLaws d θ ε (fun i => z i * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n) * Y) 0 F
def St_step : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ) (ε : ℂ) (χ b : Fin n → ℂ) (α : RadicalRoot d n) (F : SpinorGL (kv v) n → ℂ), θ = 0 ∨ θ = 1 → ε ≠ 0 →
  (∀ i, χ i ≠ 0) → ChamberTransformationLaws d θ ε χ (wall α - 1) F → q v * χ α.1.1 * χ α.1.2 = ε ^ 2 * (b α.1.1 * b α.1.2) →
  (α.1.1 = α.1.2 → √(q v) * χ α.1.1 = ε * b α.1.1) → ‖b α.1.1 * b α.1.2‖ < 1 →
  (∀ g ∈ SpinorNormaliser _ n d, Integrable (fun y => F (nb (Pi.single α y) * g)) (normalizedLocalHaarMeasure v)) ∧
  ChamberTransformationLaws d θ ε (fun i => χ i * if i = α.1.1 ∨ i = α.1.2 then (q v : ℂ) else 1) (wall α + 1) (fun g => ∫ y, F (nb (Pi.single α y) * g) ∂normalizedLocalHaarMeasure v) ∧
  ∫ y, F (nb (Pi.single α y)) ∂normalizedLocalHaarMeasure v = fac θ (q v) b α * F 1
def cχ (d : Bool) {n : ℕ} (q : ℝ) (ε : ℂ) (b : Fin n → ℂ) (τ : ℤ) (i : Fin n) : ℂ :=
  b i * ε * (√q : ℂ) ^ (2 * (cN d τ i : ℤ) + 2 * i.val + 2 - 2 * n - d.toNat)
def St_chain : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (θ : ℤ) (m : ℕ) (L : Fin m → RadicalRoot d n) (τ : ℤ) (ε : ℂ) (b : Fin n → ℂ) (F : SpinorGL (kv v) n → ℂ),
  θ = 0 ∨ θ = 1 → StrictMono (fun j => wall (L j)) → (∀ α : RadicalRoot d n, τ ≤ wall α ↔ α ∈ Set.range L) → (∀ α : RadicalRoot d n, wall α ≠ τ) →
  τ ≤ 2 * 3 ^ n + 1 → ε ≠ 0 → (∀ i, b i ≠ 0 ∧ ‖b i‖ < 1) → ChamberTransformationLaws d θ ε (cχ d (q v) ε b τ) τ F →
  (∀ g ∈ SpinorNormaliser _ n d, Integrable (fun x : Fin m → kv v => F ((List.ofFn fun j => nb (Pi.single (L j) (x j))).prod * g)) (localProductMeasure v _)) ∧
  ChamberTransformationLaws d θ ε (cχ d (q v) ε b (2 * 3 ^ n + 1)) (2 * 3 ^ n + 1)
    (fun g => ∫ x : Fin m → kv v, F ((List.ofFn fun j => nb (Pi.single (L j) (x j))).prod * g) ∂localProductMeasure v _) ∧
  ∫ x : Fin m → kv v, F (List.ofFn fun j => nb (Pi.single (L j) (x j))).prod ∂localProductMeasure v _ = (∏ j, fac θ (q v) b (L j)) * F 1
def St_shear : Prop := ∀ (A ι : Type) [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] [Fintype ι] (μ : Measure A) [SigmaFinite μ]
  [μ.IsAddLeftInvariant] (p : ι → Prop) (c : (ι → A) → ι → A), Measurable c → (∀ x i, p i → c x i = 0) →
  (∀ x y, (∀ i, p i → x i = y i) → c x = c y) → MeasurePreserving (fun x => x + c x) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)
def RootFactorProduct : Prop := ∀ (n : ℕ) (d : Bool) (q : ℝ) (b : Fin n → ℂ), 1 < q → (∀ i, b i ≠ 0 ∧ ‖b i‖ < 1) →
  ∏ α : RadicalRoot d n, fac 0 q b α = eulerPolynomialQuotient d q (Finset.univ.val.map b) 1 ∧ (∏ α : RadicalRoot d n, fac 1 q b α) * ∏ i, (b i)⁻¹ =
    (q : ℂ) ^ n.choose 2 * (eulerPolynomialQuotient d q (Finset.univ.val.map b) 1 * invProdWithSqrtFactor d q (Finset.univ.val.map b)) ∧
  ∀ (a : Multiset ℂ) (c : ℂ), eulerPolynomialQuotient d q (a.map (· * c)) 1 = eulerPolynomialQuotient d q a (c ^ 2)
def HasGindikinKarpelevichIntegral {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} (d : Bool) (κ : ℝ) (θ : ℤ) (b : Multiset ℂ) (F : SpinorGL (kv v) n → ℂ) : Prop :=
  Integrable (fun x : RadicalRoot d n → kv v => F (ww _ n * nn x)) (localProductMeasure v _) ∧
    ∫ x : RadicalRoot d n → kv v, F (ww _ n * nn x) ∂localProductMeasure v _ = eulerPolynomialQuotient d (q v) b 1 * if θ = 0 then 1 else κ * invProdWithSqrtFactor d (q v) b
def GindikinKarpelevichBorel : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool), ∃ κ : ℝ, 0 < κ ∧ ∀ (θ : ℤ) (ε c : ℂ) (z : Fin n → ℂ) (ω : GL (Fin n) (kv v) → ℂ) F, θ = 0 ∨ θ = 1 →
  ε ≠ 0 → (∀ i, z i * c ≠ 0 ∧ ‖z i * c‖ < 1) → IsBorelSphericalVector z ω → IsSec d θ ε (c * ε * (√(q v) : ℂ) ^ (1 - (n : ℤ) - d.toNat)) ω F →
  HasGindikinKarpelevichIntegral d κ θ (Finset.univ.val.map fun i => z i * c) F
def GindikinKarpelevichZonal : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (d : Bool) (ϖ : (kv v)ˣ), Unif v ϖ → ∃ κ : ℝ, 0 < κ ∧ ∀ a : Multiset ℂ, a.card = n → a.prod ≠ 0 →
  ∃ ω : GL (Fin n) (kv v) → ℂ, Zon ϖ a ω ∧ ∀ (θ : ℤ) (ε s : ℂ), θ = 0 ∨ θ = 1 → ‖ε‖ = 1 → (∀ z ∈ a, ‖z * qs v s‖ < 1) →
    ∃ F, IsSec d θ ε (qs v (s + rh d n)) ω F ∧ HasGindikinKarpelevichIntegral d κ θ (a.map (· * (qs v s / ε))) F

end GeneralLinearForms.LocalSphericalIntegrals
