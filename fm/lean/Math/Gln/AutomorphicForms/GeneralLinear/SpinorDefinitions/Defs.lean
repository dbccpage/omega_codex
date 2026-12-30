import Gln.AutomorphicForms.GeneralLinear.SmoothVectors.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.SpinorDefinitions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

section algebra
variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}
abbrev SpinorMatrix (R : Type) (n : ℕ) : Type := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R
abbrev SpinorGL (R : Type) [CommRing R] (n : ℕ) : Type := GL (Fin (2 ^ n)) R
def ix (n : ℕ) : Finset (Fin n) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
abbrev oo (n : ℕ) : Fin (2 ^ n) := ix n ∅
variable (R) in
def fM (i : Fin n) : SpinorMatrix R n := of fun A B => if i ∉ (ix n).symm A ∧ (ix n).symm B = insert i ((ix n).symm A) then
  (-1) ^ (((ix n).symm A).filter (i < ·)).card else 0
variable (R) in
def eM (i : Fin n) : SpinorMatrix R n := (fM R i)ᵀ
variable (R n) in
def pM : SpinorMatrix R n := diagonal fun A => (-1) ^ ((ix n).symm A).card
def lc (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) : SpinorMatrix R n := ∑ i, x i • γ i
def pr (γ : Fin n → SpinorMatrix R n) (I : Finset (Fin n)) : SpinorMatrix R n := ((I.sort (· ≤ ·)).map γ).prod
def InV (d : Bool) (A : SpinorMatrix R n) : Prop := ∃ x y, ∃ t : R, A = lc (eM R) x + lc (fM R) y + t • pM R n ∧ (d = false → t = 0)
variable (d n R) in
def SpinorNormaliser : Subgroup (SpinorGL R n) where
  carrier := {g | ∀ A, InV d A ↔ InV d ((g⁻¹).val * A * g.val)}
  one_mem' A := by simp
  mul_mem' {a b} ha hb A := by rw [ha, hb]; simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]
  inv_mem' {a} ha A := by rw [ha (_ * _ * _)]; simp only [inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
def un (A : SpinorMatrix R n) : SpinorGL R n := if h : IsUnit A then h.unit else 1
def cliffordProductRowMatrix (γ : Fin n → SpinorMatrix R n) : SpinorMatrix R n := of fun A => pr γ ((ix n).symm A) (oo n)
def lv (h : GL (Fin n) R) : SpinorGL R n := un (cliffordProductRowMatrix fun i => lc (fM R) (h.val i))
abbrev RadicalRoot (d : Bool) (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2 ∨ (p.1 = p.2 ∧ d = true)}
def sh (x : RadicalRoot d n → R) (i : Fin n) : R := if h : d = true then x ⟨(i, i), .inr ⟨rfl, h⟩⟩ else 0
def sk (x : RadicalRoot d n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => if h : i < j then x ⟨(i, j), .inl h⟩ else if h : j < i then -x ⟨(j, i), .inl h⟩ else 0
def br (x y : RadicalRoot d n → R) (α : RadicalRoot d n) : R := sh x α.1.2 * sh y α.1.1 - sh x α.1.1 * sh y α.1.2
def act (h : GL (Fin n) R) (x : RadicalRoot d n → R) (α : RadicalRoot d n) : R :=
  if α.1.1 = α.1.2 then (h.val *ᵥ sh x) α.1.1 else (h.val * sk x * h.valᵀ) α.1.1 α.1.2
def nM (x : RadicalRoot d n → R) : SpinorMatrix R n :=
  (1 + lc (eM R) (sh x) * pM R n) * (Finset.univ.toList.map fun α => 1 + x α • (eM R α.1.1 * eM R α.1.2)).prod
def nn (x : RadicalRoot d n → R) : SpinorGL R n := un (nM x)
variable (R) in
def wI (I : Finset (Fin n)) : SpinorGL R n := un (pr (eM R + fM R) I)
variable (R n) in
abbrev ww : SpinorGL R n := wI R Finset.univ
variable (R n) in
abbrev wr (i : ℕ) : SpinorGL R n := wI R (Finset.univ.filter fun b => i ≤ b.val)
def nb (x : RadicalRoot d n → R) : SpinorGL R n := ww R n * nn x * (ww R n)⁻¹
abbrev ParabolicCoordinates (d : Bool) (n : ℕ) (R : Type) [CommRing R] : Type := (RadicalRoot d n → R) × Rˣ × GL (Fin n) R
def pp (a : ParabolicCoordinates d n R) : SpinorGL R n := nn a.1 * blockScalarDiagonal (2 ^ n) a.2.1 * lv a.2.2
def parabolicCoordinatesMul (a b : ParabolicCoordinates d n R) : ParabolicCoordinates d n R := (a.1 + act a.2.2 b.1 + br a.1 (act a.2.2 b.1), a.2.1 * b.2.1, a.2.2 * b.2.2)
def bx {i : ℕ} (x : Blk n i → R) (α : RadicalRoot d n) : R := if h : α.1.1.val < i ∧ i ≤ α.1.2.val then -x ⟨α.1, h⟩ else 0
variable (R) in
def ga (a : Fin n × Bool) : SpinorMatrix R n := if a.2 then fM R a.1 else eM R a.1
variable (R) in
def gb (b : Option (Fin n × Bool)) : SpinorMatrix R n := b.elim (pM R n) (ga R)
def ro (a : Fin n × Bool) (b : Option (Fin n × Bool)) (y : R) : SpinorGL R n := un (1 + y • (ga R a * gb R b))
def IsRoot₂ (d : Bool) (a : Fin n × Bool) (b : Option (Fin n × Bool)) : Prop := b.elim (d = true) fun c => c.1 ≠ a.1
def wt (τ : ℤ) (a : Fin n × Bool) : ℤ := (if a.2 then -1 else 1) * (2 * 3 ^ (n - a.1.val) - τ)
def IsPositiveRoot (d : Bool) (τ : ℤ) (a : Fin n × Bool) (b : Option (Fin n × Bool)) : Prop := IsRoot₂ d a b ∧ 0 < wt τ a + b.elim 0 (wt τ)
def wall (α : RadicalRoot d n) : ℤ := 3 ^ (n - α.1.1.val) + 3 ^ (n - α.1.2.val)
def cN (d : Bool) (τ : ℤ) (i : Fin n) : ℕ := (Finset.univ.filter fun β : RadicalRoot d n => wall β < τ ∧ (i = β.1.1 ∨ i = β.1.2)).card
def tor (α : RadicalRoot d n) (c : Rˣ) : SpinorGL R n :=
  blockScalarDiagonal (2 ^ n) c * lv (dg fun i => (if i = α.1.1 then c⁻¹ else 1) * if i = α.1.2 then c⁻¹ else 1)
def sg (α : RadicalRoot d n) (y : R) : R := if α.1.1 = α.1.2 then -y else y
def mm (α : RadicalRoot d n) (y : Rˣ) : SpinorGL R n :=
  nn (Pi.single α (sg α (y⁻¹).val)) * nb (Pi.single α y.val) * nn (Pi.single α (sg α (y⁻¹).val))
end algebra
def rh (d : Bool) (n : ℕ) : ℝ := ((n : ℝ) - 1 + d.toNat) / 2
def rr (d : Bool) (a : Multiset ℂ) : Multiset ℂ := if d then sym2 a else exteriorSquareParameters a
def eulerPolynomialQuotient (d : Bool) (q : ℝ) (a : Multiset ℂ) (X : ℂ) : ℂ := eulerFactorPolynomial (rr d a) (X / q) / eulerFactorPolynomial (rr d a) X
def invProdWithSqrtFactor (d : Bool) (q : ℝ) (b : Multiset ℂ) : ℂ := (b.map fun z : ℂ => z⁻¹ * if d then (1 + √q * z) / (1 + z / √q) else 1).prod

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {d : Bool}
section loc
abbrev kv (v : Pl k) : Type := v.adicCompletion k
variable {v : Pl k}
instance : MeasurableSpace (kv v) := borel _
instance : BorelSpace (kv v) := ⟨rfl⟩
def od (x : kv v) : ℤ := -WithZero.log (Valued.v x)
variable (v) in
def normalizedLocalHaarMeasure : Measure (kv v) := Classical.epsilon fun μ => μ.IsAddHaarMeasure ∧ μ {x | ‖x‖ ≤ 1} = 1
variable (v) in
def localProductMeasure (ι : Type) [Fintype ι] : Measure (ι → kv v) := Measure.pi fun _ => normalizedLocalHaarMeasure v
def bd (θ r : ℤ) (A : SpinorMatrix (kv v) n) : Prop :=
  ∀ I J, ‖A (ix n I) (ix n J)‖ ^ 2 ≤ q v ^ (θ * ((J.card : ℤ) - I.card) - r)
def Kv (θ r : ℤ) (g : SpinorGL (kv v) n) : Prop := bd θ r g.val ∧ bd θ (-r) (g⁻¹).val
def Sph (ϖ : (kv v)ˣ) (a : Multiset ℂ) (ω : GL (Fin n) (kv v) → ℂ) : Prop := (∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) ∧
  ∀ i ≤ n, ∀ g, ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), ω (g * h.out) =
    √(q v) ^ (i * (n - i)) * a.esymm i * ω g
def Zon (ϖ : (kv v)ˣ) (a : Multiset ℂ) (ω : GL (Fin n) (kv v) → ℂ) : Prop :=
  Sph ϖ a ω ∧ (∀ x ∈ KO v n, ∀ g, ω (x * g) = ω g) ∧ ω 1 = 1
def IsBorelSphericalVector (z : Fin n → ℂ) (ω : GL (Fin n) (kv v) → ℂ) : Prop := ∀ y (t : Fin n → (kv v)ˣ) x, Uni y → x ∈ KO v n →
  ω (y * dg t * x) = ∏ i, (z i * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n)) ^ od (t i).val
def IsSec (d : Bool) (θ : ℤ) (ε Y : ℂ) (ω : GL (Fin n) (kv v) → ℂ) (F : SpinorGL (kv v) n → ℂ) : Prop :=
  ∀ (a : ParabolicCoordinates d n (kv v)) κ r, κ ∈ SpinorNormaliser _ n d → Kv θ r κ →
    F (pp a * κ) = ε ^ (2 * od a.2.1.val + r) * Y ^ od (GeneralLinearGroup.det a.2.2).val * ω a.2.2
structure ChamberTransformationLaws (d : Bool) (θ : ℤ) (ε : ℂ) (χ : Fin n → ℂ) (τ : ℤ) (F : SpinorGL (kv v) n → ℂ) : Prop where
  rt : ∀ g ∈ SpinorNormaliser _ n d, ∀ κ ∈ SpinorNormaliser _ n d, ∀ r, Kv θ r κ → F (g * κ) = ε ^ r * F g
  tor : ∀ g ∈ SpinorNormaliser _ n d, ∀ z t, F (blockScalarDiagonal (2 ^ n) z * lv (dg t) * g) = ε ^ (2 * od z.val) * (∏ i, χ i ^ od (t i).val) * F g
  inv : ∀ g ∈ SpinorNormaliser _ n d, ∀ a b y, IsPositiveRoot d τ a b → F (ro a b y * g) = F g
end loc
def fac (θ : ℤ) (q : ℝ) (b : Fin n → ℂ) (α : RadicalRoot d n) : ℂ :=
  if α.1.1 = α.1.2 ∧ θ = 1 then (1 + √q * b α.1.1) * (1 - b α.1.1 / √q) / (1 - b α.1.1 ^ 2)
  else q ^ θ * ((1 - b α.1.1 * b α.1.2 / q) / (1 - b α.1.1 * b α.1.2))

variable [AdeleTopologyProperties k]
def TranslatedInnerProduct (φ φ' : G k n → ℂ) (y : G k n) : ℂ := per 0 fun h => φ (h * y) * conj (φ' h)
def Bc (P : G k n → ℂ) : Prop := Continuous P ∧ ∃ C, ∀ g, ‖P g‖ ≤ C

end GeneralLinearForms.SpinorDefinitions
