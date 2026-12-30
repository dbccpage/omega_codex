import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n m m₁ m₂ : ℕ}
def toGL (x : Matrix (Fin n) (Fin n) (kv v)) : GLv v n := if h : IsUnit x then h.unit else 1
def put (n i k : ℕ) (x : Fin m₁ → Fin m₂ → kv v) : GLv v n := toGL <| of fun a b =>
  if h : (i ≤ a.val ∧ k ≤ b.val) ∧ a.val - i < m₁ ∧ b.val - k < m₂ then x ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else if a = b then 1 else 0
def spot (n i : ℕ) (h : GLv v m) : GLv v n := put n i i (of.symm h.val)
def signedCycle (n : ℕ) : GLv v n := toGL <| of fun a b => if b.val = a.val + 1 then 1 else if a.val + 1 = n ∧ b.val = 0 then (-1) ^ (n - 1) else 0
def absDet (h : GLv v m) (x : ℝ) : ℂ := (‖h.val.det‖ ^ x : ℝ)
def degree (h : GLv v m) : ℤ := -WithZero.log (Valued.v h.val.det)
def modulus (a : GLv v m₁) (b : GLv v m₂) : ℂ := absDet a (-m₂ / 2) * absDet b (m₁ / 2)
def lower (x : Fin m₂ → Fin m₁ → kv v) : GLv v (m₁ + m₂) := put _ m₁ 0 x
def Small (g : GLv v (m₁ + m₂)) : Prop := (g.val.submatrix (Fin.natAdd m₁) (Fin.natAdd m₁)).det = 0

def IsJacquet (τ : Irr v (m₁ + m₂)) (τ₁ : Irr v m₁) (τ₂ : Irr v m₂) : Prop := ∃ J : τ.V →ₗ[ℂ] τ₁.V ⊗[ℂ] τ₂.V, Function.Surjective J ∧ (∀ x, J ∘ₗ τ.ρ (lower x) = J) ∧
  ∀ a b y, J (τ.ρ (bl a b) y) = modulus a b • TensorProduct.map (τ₁.ρ a) (τ₂.ρ b) (J y)
def IsShift (g : Form K) (x : ℝ) (τ : Irr v g.n) : Prop := ∃ (π : Representation ℂ (GLv v g.n) τ.V) (i : _), IsComponent g π i ∧ ∀ h, τ.ρ h = absDet h x • π h
inductive HasSupport : ∀ {m : ℕ}, Irr v m → Multiset (Form K × ℝ) → Prop
  | cusp (g : Form K) x (τ : Irr v g.n) : τ.Supercuspidal → IsShift g x τ → HasSupport τ {(g, x)}
  | step {m₁ m₂ : ℕ} (τ : Irr v (m₁ + m₂)) τ₁ τ₂ S₁ S₂ : IsJacquet τ τ₁ τ₂ → HasSupport τ₁ S₁ → HasSupport τ₂ S₂ → HasSupport τ (S₁ + S₂)
variable (K) in
structure Inputs (R : Family) : Prop where
  jacquet (v : Pl K) m (τ : Irr v m) : τ.Supercuspidal ∨ ∃ (m₁ m₂ : ℕ) (h : m = m₁ + m₂) (τ₁ : Irr v m₁) (τ₂ : Irr v m₂), IsJacquet (h ▸ τ) τ₁ τ₂
  globalise (v : Pl K) m (τ : Irr v m) : τ.Supercuspidal → ∃ φ hφ x, IsShift ⟨m, τ.pos, φ, hφ⟩ x τ
  irreducible (p : Nat.Primes) (t : K →+* PadicAlgCl p) v (g : Form K) x (τ : Irr v g.n) : PlaceOf t v → τ.Supercuspidal → IsShift g x τ →
    Cuspidal.Irred (onWeil t (R t (FunctorialLifts₂.sat g))) ∧ ∀ h ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat g) h = R t (FunctorialLifts₂.sat g) (h.1, 1)
  pairs : Pairs.Factors K ∧ Pairs.Injectivity K R

variable (v) in
def Expands (P : ℂ → ℂ) (c : ℤ →₀ ℂ) : Prop := ∀ s, P s = c.sum fun k z => z * qs v s ^ k
variable (v) in
def coeff (P : ℂ → ℂ) : ℤ →₀ ℂ := Classical.epsilon (Expands v P)
variable (v) in
def times {V : Type} [AddCommGroup V] [Module ℂ V] (P : ℂ → ℂ) (a : ℤ → V) (k : ℤ) : V := (coeff v P).sum fun i z => z • a (k - i)

section
variable (L : Place v)
def compacts (m : ℕ) : Set (GLv v m → ℂ) := {φ | IsWhittaker L.ψ φ ∧ ∃ C, IsCompact C ∧ ∀ g, φ g ≠ 0 → ∃ u, Uni u ∧ u * g ∈ C}
def tensors (m₁ m₂ : ℕ) : Submodule ℂ (GLv v m₁ → GLv v m₂ → ℂ) := .span ℂ (Set.image2 (fun φ φ' a b => φ a * φ' b) (compacts L m₁) (compacts L m₂))
def HasShells (F : GLv v m₁ → GLv v m₂ → ℂ) : Prop := ∀ i j, (fun a b => if degree a = i ∧ degree b = j then F a b else 0) ∈ tensors L m₁ m₂
def near (m i : ℕ) (W : GLv v n → ℂ) (a : GLv v m) : ℂ := absDet a (-((n : ℝ) - m) / 2) * ∫ x, W (spot n 0 a * put n m 0 x) ∂muM L.μ (i - m) m
def far (m i : ℕ) (W : GLv v n → ℂ) (a : GLv v m) : ℂ :=
  absDet a (((n : ℝ) - m) / 2 - 1) * ∫ y, W (signedCycle n ^ m * spot n 0 a * put n 0 (i + 1) y) ∂muM L.μ m (n - 1 - i)
def IsPair (W : GLv v n → ℂ) (A B : GLv v m → ℂ) : Prop := ∃ W₁ ∈ translates W, A = near L m m W₁ ∧ B = far L m m W₁
def overBall (r : ℝ) (φ : GLv v (m₁ + m₂) → ℂ) (g : GLv v (m₁ + m₂)) : ℂ := ∫ x in {x | ‖x‖ ≤ r}, φ (g * lower x) ∂muM L.μ m₂ m₁
def constant (φ : GLv v (m₁ + m₂) → ℂ) (a : GLv v m₁) (b : GLv v m₂) : ℂ := modulus a b * ∫ x, φ (bl a b * lower x) ∂muM L.μ m₂ m₁
def Obeys (τ : Irr v m) (𝒲 : Set (GLv v n → ℂ)) (P Q : ℂ → ℂ) : Prop := P ∈ laurent v ∧ Q ∈ laurent v ∧ ∀ ℓ : (GLv v m → ℂ) →ₗ[ℂ] τ.V,
  (∀ φ ∈ compacts L m, ∀ h, ℓ (fun g => φ (g * h)) = τ.ρ h (ℓ φ)) →
  ∀ W ∈ 𝒲, ∀ k, ℓ (fun h => coeff v P (k - degree h) * near L m m W h - coeff v Q (k - degree h) * far L m m W h) = 0
def Inverts (τ : Irr v m) (P Q : ℂ → ℂ) : Prop := P ∈ laurent v ∧ Q ∈ laurent v ∧ ∃ l : Module.Dual ℂ τ.V, l ≠ 0 ∧ ∀ y : τ.V, ∀ᶠ r : ℝ in atTop, ∀ k,
  times v P (fun e => ∫ x in {x : Mx m (kv v) | ‖x‖ ≤ r},
    ex0 (fun h : GLv v m => if degree h = e then L.ψ (-h.val.trace) * l (τ.ρ h y) * absDet h (-((m : ℝ) + 1) / 2) else 0) x ∂muM L.μ m m) k = coeff v Q k * l y

def St_series (v : Pl K) : Prop := ∀ P ∈ laurent v, (∀ c, Expands v P c ↔ c = coeff v P) ∧ ∀ Q ∈ laurent v,
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (a : ℤ → V), times v (P * Q) a = times v P (times v Q a)) ∧
  ∀ (a : ℤ → ℂ) (σ : ℝ), (∀ s : ℂ, s.re = σ → ∃ z, HasSum (fun k => a k * qs v s ^ k) z ∧ P s * z = Q s) → times v P a = coeff v Q
def St_exchange : Prop := ∀ n m i, 0 < m → m ≤ i → i < n → (∀ t ≠ (0 : kv v), ∃ r : ℝ, ∀ (W : GLv v n → ℂ) (a : GLv v m), Left L.ψ W → IsCongruenceRightInvariant v t W →
    (∀ x : Fin (i - m) → Fin m → kv v, W (spot n 0 a * put n m 0 x) ≠ 0 → ‖x‖ ≤ r) ∧
    ∀ (b : GLv v (i - m)) (y : Fin m → Fin (n - 1 - i) → kv v), W (signedCycle n ^ m * spot n 0 a * spot n m b * put n 0 (i + 1) y) ≠ 0 → ‖y‖ ≤ r) ∧
  ∀ W : GLv v n → ℂ, IsWhittaker L.ψ W → IsPair L W (near L m i W) (far L m i W)
def St_shells : Prop := ∀ n (W : GLv v n → ℂ), IsWhittaker L.ψ W → (∀ m₁ m₂, m₁ + m₂ < n → HasShells L fun (a : GLv v m₁) (b : GLv v m₂) => W (spot n 0 b * spot n (n - m₁) a)) ∧
  ∀ m ∈ Set.Ioo 0 n, ∀ A ∈ [near (n := n) L m m, far L m m], (∀ k, {h | degree h = k}.indicator (A W) ∈ compacts L m) ∧
    ∀ a h, A (fun g => W (g * spot n 0 h)) a = absDet h (((n : ℝ) - m) / 2) * A W (a * h)
def St_stabiliser (v : Pl K) : Prop := ∀ m₁ m₂ (g : GLv v (m₁ + m₂)) t, Small g → ∃ u x, Uni u ∧ g * lower x = u * g ∧ sup 0 u = t
def St_baire : Prop := ∀ m₁ m₂, ∀ φ ∈ compacts L (m₁ + m₂), ∀ᶠ r in atTop, ∀ g, Small g → overBall L r φ g = 0
def St_constant : Prop := ∀ m₁ m₂, constant L '' compacts L (m₁ + m₂) = tensors L m₁ m₂ ∧ ∀ φ ∈ compacts L (m₁ + m₂), (constant L φ = 0 → ∀ᶠ r in atTop, overBall L r φ = 0) ∧
  ∀ a b, Integrable (fun x => φ (bl a b * lower x)) (muM L.μ m₂ m₁) ∧ ∀ a' b', constant L (fun g => φ (g * bl a' b')) a b = modulus a' b' * constant L φ (a * a') (b * b')
def St_middle : Prop := ∀ n m₁ m₂ (W : GLv v n → ℂ), 0 < m₁ → 0 < m₂ → m₁ + m₂ < n → IsWhittaker L.ψ W → ∃ F : GLv v m₁ → GLv v m₂ → ℂ, HasShells L F ∧
  (∀ b, IsPair L W (constant L (near L (m₁ + m₂) (m₁ + m₂) W) · b) (F · b)) ∧ ∀ a, IsPair L W (F a) (constant L (far L (m₁ + m₂) (m₁ + m₂) W) a)
def St_pairsStep : Prop := ∀ n m₁ m₂ (τ : Irr v (m₁ + m₂)) τ₁ τ₂ (𝒲 : Set (GLv v n → ℂ)) P₁ Q₁ P₂ Q₂, m₁ + m₂ < n → IsJacquet τ τ₁ τ₂ →
  (∀ W ∈ 𝒲, IsWhittaker L.ψ W ∧ translates W ⊆ 𝒲) → Obeys L τ₁ 𝒲 P₁ Q₁ → Obeys L τ₂ 𝒲 P₂ Q₂ → Obeys L τ 𝒲 (P₁ * P₂) (Q₁ * Q₂)
def St_standardStep : Prop := ∀ m₁ m₂ (τ : Irr v (m₁ + m₂)) τ₁ τ₂ P₁ Q₁ P₂ Q₂, IsJacquet τ τ₁ τ₂ → Inverts L τ₁ P₁ Q₁ → Inverts L τ₂ P₂ Q₂ → Inverts L τ (P₁ * P₂) (Q₁ * Q₂)
end

def single (f : Form K) : RealIsobaricSum K := ⟨1, fun _ => f, 0⟩
def systemOf (Y : RealIsobaricSum K) : Sys K := ∑ i, FunctorialLifts₂.sat (Y.f i)
def IsSum (Y : RealIsobaricSum K) : Prop := Has Y (systemOf Y)
def IsProduct (h f : Form K) (Y : RealIsobaricSum K) : Prop := Has Y fun u => ten (FunctorialLifts₂.sat h u) (cj (FunctorialLifts₂.sat f) u)
variable (v)
def numer (D : (Ad K)ˣ) (Y : RealIsobaricSum K) (x : ℝ) (s : ℂ) : ℂ := Pairs.epsilon Y D v (s + x) * eulerFactorPolynomial (lr (systemOf Y) v) (qs v (s + x))
def denom (Y : RealIsobaricSum K) (x : ℝ) (s : ℂ) : ℂ := EpsilonFactors₂.eul' v (lr (systemOf Y) v) (qs v (s + x))
def Multiplies (Y : RealIsobaricSum K) (S : Multiset (RealIsobaricSum K × ℝ)) : Prop := ∀ D, IsDif D →
  numer v D Y 0 * (S.map fun y => denom v y.1 y.2).prod = denom v Y 0 * (S.map fun y => numer v D y.1 y.2).prod
def plain (Y : RealIsobaricSum K) : ℂ := EpsilonFactors₂.root Y v / monodromy (q v) (lr (systemOf Y) v)
def cosetMean {p : Nat.Primes} (t : K →+* PadicAlgCl p) (F : LG p → ℂ) (g : LG p) : ℂ := ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, F (g * (τ.1, 1)) ∂Measure.haar

variable (K)
def Supports (R : Family) : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v (f : Form K) (τ : Irr v f.n) S, PlaceOf t v → IsShift f 0 τ → HasSupport τ S →
  plain v (single f) = (S.map fun g => plain v (single g.1)).prod ∧
  ∀ h ∈ CompletionLanglandsSubgroup t, ∀ θ : ℝ, h.2.1.re = Real.cos θ → R t (FunctorialLifts₂.sat f) h = (S.map fun g => exp (2 * θ * g.2 * I) * R t (FunctorialLifts₂.sat g.1) (h.1, 1)).sum
def Depends (R : Family) : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v Y γ Y' γ', PlaceOf t v → Has Y γ → Has Y' γ' →
  onWeil t (R t γ) = onWeil t (R t γ') → plain v Y = plain v Y'
def St_inputs : Prop := LocalBijection.Result → GoodField K → Pairs.Factors K → ∀ R : Family, Laws R → Inputs K R
def St_ends : Prop := GoodField K → Pairs.Factors K → ∀ (v : Pl K) (L : Place v) D (f : Form K) x (τ : Irr v f.n), IsStandard L.μ L.ψ → IsDif D → IsShift f x τ →
  Inverts L τ (numer v D (single f) x) (denom v (single f) x) ∧ (∀ P Q, x = 0 → Inverts L τ P Q → numer v D (single f) 0 * Q = denom v (single f) 0 * P) ∧
  ∀ h Y, Eigen h → f.n < h.n → IsProduct h f Y → Obeys L τ (model h L.ψ) (numer v D Y (-x)) (denom v Y (-x)) ∧
    ∀ P Q, x = 0 → Obeys L τ (model h L.ψ) P Q → numer v D Y 0 * Q = denom v Y 0 * P
def St_gamma : Prop := GoodField K → ∀ R : Family, Inputs K R → ∀ v : Pl K, (∀ m (τ : Irr v m), ∃ S, HasSupport τ S) ∧ ∀ (f : Form K) (τ : Irr v f.n) S, IsShift f 0 τ → HasSupport τ S →
  (S.map (·.1.n)).sum = f.n ∧ Multiplies v (single f) (S.map fun g => (single g.1, g.2)) ∧
  ∀ h (Y : Form K → RealIsobaricSum K), Eigen h → f.n < h.n → (∀ g, Eigen g → IsProduct h g (Y g)) → Multiplies v (Y f) (S.map fun g => (Y g.1, -g.2))
def St_divisors : Prop := GoodField K → Always K fun R _ t v => ∀ Y S, IsSum Y → (∀ y ∈ S, IsSum y.1) → Multiplies v Y S → plain v Y = (S.map fun y => plain v y.1).prod ∧
  ∀ g ∈ CompletionLanglandsSubgroup t, ∀ θ : ℝ, 0 < WeilGroup.deg g.1 → g.2.1.re = Real.cos θ →
    cosetMean t (R t (systemOf Y)) g = (S.map fun y => exp (2 * θ * y.2 * I) * cosetMean t (R t (systemOf y.1)) g).sum
def St_support : Prop := GoodField K → ∀ R : Family, Laws R → Inputs K R → Supports K R ∧ Depends K R

end GeneralLinearForms.Deligne
