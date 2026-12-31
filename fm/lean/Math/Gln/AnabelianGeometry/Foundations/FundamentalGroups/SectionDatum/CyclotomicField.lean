import Mathlib
noncomputable section
open Classical Finset
namespace PadicSections.G.CyclotomicNodeFunctions
structure Cy (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] where
  ε : ℕ → C
  um : IsUltrametricDist C
  nl : ‖(l : C)‖ = (l : ℝ)⁻¹
  prim : ∀ m, IsPrimitiveRoot (ε m) (l ^ m)
  pow : ∀ m, ε (m + 1) ^ l = ε m
def lp (l : ℕ) (t : ℝ) : ℝ := (l : ℝ) ^ (-t)
def pp (l a : ℕ) : ℝ := (l : ℝ) / (((l : ℝ) - 1) * (l : ℝ) ^ a)
def kc (l m x i : ℕ) : ℝ := ∑ c ∈ range m, if x % l ^ c < i % l ^ c then (l : ℝ) ^ c / (l : ℝ) ^ m else 0
section B
variable {C : Type} [NormedField C]
def IsBoundedPolynomialOnRoots {ι : Type} (n : ℕ) (f : (ι → C) → C) (A : ℝ) : Prop :=
  ∃ P : MvPolynomial ι C, (∀ k, ‖P.coeff k‖ ≤ A) ∧ ∀ T : ι → C, (∀ j, T j ^ n = 1) → f T = MvPolynomial.eval T P
def Ord (l : ℕ) {ι : Type} (h : ℕ) (f : (ι → C) → C) : Prop := ∃ A : ℝ, ∀ m, IsBoundedPolynomialOnRoots (l ^ m) f (A * (l : ℝ) ^ (h * m))
def IsPrimePowerTorsionFamily (l : ℕ) {ι : Type} (T : ι → C) : Prop := ∃ m, ∀ j, T j ^ l ^ m = 1
def cq (q : C) (i : ℕ) : C := ∏ s ∈ range i, (q ^ i - q ^ s)
def nb (q : C) (i : ℕ) (T : C) : C := (∏ s ∈ range i, (T - q ^ s)) / cq q i
def nw (q : C) (i x : ℕ) : C := cq q i / ∏ s ∈ (range (i + 1)).erase x, (q ^ x - q ^ s)
def nc (q q' : C) (f : (Fin 2 → C) → C) (i j : ℕ) : C :=
  ∑ x ∈ range (i + 1), ∑ y ∈ range (j + 1), nw q i x * nw q' j y * f ![q ^ x, q' ^ y]
end B
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
def Cy.nd (E : Cy l C) (m x y : ℕ) : Fin 2 → C := ![E.ε m ^ x, E.ε m ^ y]
def Cy.qb (E : Cy l C) (m x i : ℕ) : C := nb (E.ε m) i (E.ε m ^ x)
def Cy.be (E : Cy l C) (V : (Fin 2 → C) → C) (m i j : ℕ) : C := nc (E.ε m) (E.ε m) V i j
def IsOrderOneVanishingBelowLine (E : Cy l C) (V : (Fin 2 → C) → C) : Prop :=
  Ord l 1 V ∧ ∀ m x y, x < l ^ m → y < l ^ m → x + y ≤ l ^ m → V (E.nd m x y) = 0
def IsIndexNearAntidiagonal (l m a b x y : ℕ) : Prop := a ≤ b ∧ b ≤ m ∧ x < l ^ m ∧ y < l ^ m ∧
  x / l ^ (m - a) + y / l ^ (m - a) = l ^ a ∧ x + y < l ^ m + l ^ (m - b)
def CyclotomicDatumNonempty : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (Cy l ℂ_[l])
def RootOfUnityNorms (E : Cy l C) : Prop := (∀ (a : ℕ) (z : C), 1 ≤ a → IsPrimitiveRoot z (l ^ a) → ‖z - 1‖ = lp l (pp l a)) ∧
  (∀ (a : ℕ) (z : C), z ^ l ^ a = 1 → ‖z‖ = 1 ∧ ‖z - 1‖ ≤ lp l (pp l a)) ∧
  (∀ m b s, b ≤ m → ¬ l ^ (m - b) ∣ s → lp l (pp l (b + 1)) ≤ ‖E.ε m ^ s - 1‖) ∧
  (∀ m k, E.ε (m + k) ^ l ^ k = E.ε m) ∧ ∀ n : ℤ, ‖(n : C)‖ ≤ 1
def Cv (E : Cy l C) : Prop := ∀ m i, i < l ^ m →
  ‖cq (E.ε m) i‖ = lp l ((∑ c ∈ range m, ((i / l ^ c : ℕ) : ℝ) * (l : ℝ) ^ c / (l : ℝ) ^ m) + i * pp l (m + 1)) ∧
  ‖cq (E.ε m) i‖ ≤ lp l ((m : ℝ) * i / (l : ℝ) ^ m - 1)
def GaussBinomialNorms (E : Cy l C) : Prop := ∀ m x i, x < l ^ m → i < l ^ m →
  (x < i → E.qb m x i = 0) ∧ E.qb m x x = 1 ∧ nw (E.ε m) x x = 1 ∧
  (i ≤ x → ‖E.qb m x i‖ = lp l (kc l m x i) ∧ ‖nw (E.ε m) x i‖ = lp l (kc l m x i))
def NewtonInterpolation (E : Cy l C) : Prop := ∀ (m m' : ℕ) (f : (Fin 2 → C) → C),
  (∀ x < l ^ m, ∀ y < l ^ m', f ![E.ε m ^ x, E.ε m' ^ y] =
    ∑ i ∈ range (l ^ m), ∑ j ∈ range (l ^ m'), nc (E.ε m) (E.ε m') f i j * E.qb m x i * E.qb m' y j) ∧
  ∀ b : ℕ → ℕ → C, (∀ x < l ^ m, ∀ y < l ^ m', f ![E.ε m ^ x, E.ε m' ^ y] =
    ∑ i ∈ range (l ^ m), ∑ j ∈ range (l ^ m'), b i j * E.qb m x i * E.qb m' y j) →
    ∀ i < l ^ m, ∀ j < l ^ m', b i j = nc (E.ε m) (E.ε m') f i j
def LaR (_E : Cy l C) : Prop := ∀ (ι : Type) (n : ℕ) (f g : (ι → C) → C) (A A' : ℝ), 0 < n → IsBoundedPolynomialOnRoots n f A →
  0 ≤ A ∧ (A ≤ A' → IsBoundedPolynomialOnRoots n f A') ∧ (∀ d, d ∣ n → IsBoundedPolynomialOnRoots d f A) ∧ (∀ T, (∀ j, T j ^ n = 1) → ‖f T‖ ≤ A) ∧
  (IsBoundedPolynomialOnRoots n g A' → IsBoundedPolynomialOnRoots n (f + g) (max A A') ∧ IsBoundedPolynomialOnRoots n (f - g) (max A A') ∧ IsBoundedPolynomialOnRoots n (f * g) (A * A')) ∧
  (∀ c : C, IsBoundedPolynomialOnRoots n (fun _ : ι → C => c) ‖c‖) ∧ (∀ j, IsBoundedPolynomialOnRoots n (fun T : ι → C => T j) 1 ∧ IsBoundedPolynomialOnRoots n (fun T : ι → C => (T j)⁻¹) 1) ∧
  (∀ (κ : Type) (φ : (κ → C) → ι → C), (∀ j, IsBoundedPolynomialOnRoots n (fun T => φ T j) 1) →
    (∀ T, (∀ j, T j ^ n = 1) → ∀ j, φ T j ^ n = 1) → IsBoundedPolynomialOnRoots n (f ∘ φ) A) ∧
  ∀ (T z : ι → C) (r : ℝ), (∀ j, T j ^ n = 1) → (∀ j, z j ^ n = 1) → 0 ≤ r → (∀ j, ‖z j - 1‖ ≤ r) →
    ‖f (T * z) - f T‖ ≤ A * r
def BoundedPolynomialClosure (_E : Cy l C) : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ) (f : (ι → C) → C) (A : ℝ),
  ((∀ A', A < A' → IsBoundedPolynomialOnRoots (l ^ m) f A') → IsBoundedPolynomialOnRoots (l ^ m) f A) ∧
  ∀ σ : C →+* C, (∀ x, ‖σ x‖ = ‖x‖) → IsBoundedPolynomialOnRoots (l ^ m) f A → IsBoundedPolynomialOnRoots (l ^ m) (fun T => σ (f T)) A
def NewtonCoefficientBound (E : Cy l C) : Prop := ∀ (m : ℕ) (f : (Fin 2 → C) → C) (A : ℝ), IsBoundedPolynomialOnRoots (l ^ m) f A →
  ∀ i < l ^ m, ∀ j < l ^ m, ‖E.be f m i j‖ ≤ A * ‖cq (E.ε m) i‖ * ‖cq (E.ε m) j‖
def Tm (E : Cy l C) : Prop := ∀ V, IsOrderOneVanishingBelowLine E V → (∃ B, ∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ B) ∧
  (∀ m i j, i < l ^ m → j < l ^ m → i + j ≤ l ^ m → E.be V m i j = 0) ∧
  (∀ (b : ℕ) (η : ℝ), 0 < η → ∃ m₁, ∀ m ≥ m₁, ∀ i < l ^ m, ∀ j < l ^ m,
    l ^ m + l ^ (m - b) ≤ i + j → ‖E.be V m i j‖ ≤ η) ∧
  ∀ m x y b, x < l ^ m → y < l ^ m → V (E.nd m x y) ≠ 0 → ∃ k x' y', b ≤ m + k ∧ x' ≤ l ^ k * x ∧ y' ≤ l ^ k * y ∧
    l ^ (m + k) < x' + y' ∧ x' + y' < l ^ (m + k) + l ^ (m + k - b) ∧ ‖V (E.nd m x y)‖ ≤ ‖V (E.nd (m + k) x' y')‖
def ScaledPowerBound (E : Cy l C) : Prop := (∀ (m k : ℕ) (π : C), lp l (pp l m) ≤ ‖π‖ → ‖π‖ ≤ 1 →
    IsBoundedPolynomialOnRoots (l ^ m) (fun T : Unit → C => ((T () - 1) / π) ^ k) (‖π‖⁻¹ ^ l ^ m)) ∧
  ∀ m₀ B m r, m₀ ≤ B → 1 ≤ B → B ≤ m → r ≤ l ^ (m - B) →
    IsBoundedPolynomialOnRoots (l ^ m₀) (fun T : Unit → C => nb (E.ε m) r (T ())) (lp l (-(l ^ m₀ * pp l B)))
def UnN (E : Cy l C) : Prop := ∀ (m₀ b : ℕ) (η η' : ℝ), 0 < η → η < η' → ∃ m₁, ∀ m ≥ m₁,
  ∀ (g : (Fin 2 → C) → C) (A : ℝ), IsBoundedPolynomialOnRoots (l ^ m) g A →
    (∀ u u', u + u' < l ^ (m - b) → ‖g (E.nd m u u')‖ ≤ A * η) → IsBoundedPolynomialOnRoots (l ^ m₀) g (A * η')
def BoundedFunctionUnitEstimate (E : Cy l C) : Prop := ∀ (β : (Fin 2 → C) → C) (T₀ : Fin 2 → C) (b : ℕ) (t : ℝ), Ord l 0 β → IsPrimePowerTorsionFamily l T₀ →
  (∀ m u u', u + u' < l ^ (m - b) → ‖β (T₀ * E.nd m u u')‖ ≤ t) → ∀ m, IsBoundedPolynomialOnRoots (l ^ m) β t
def GaussBinomialVandermondeEstimate (E : Cy l C) : Prop := ∀ m a b D u, 1 ≤ a → a ≤ b → b ≤ m → D < l ^ a →
  (∀ r, u < l ^ (m - b) → r < l ^ (m - a) →
    ‖E.qb m (D * l ^ (m - a) + u) (D * l ^ (m - a) + r) - E.qb m u r‖ ≤ lp l (pp l a - pp l (b + 1))) ∧
  ∀ i w, 0 < w → i + w = D * l ^ (m - a) → u + w < l ^ (m - b) →
    pp l a - pp l (b + 1) ≤ kc l m (D * l ^ (m - a) + u) i
def QBinomialDigitSplittingBound (E : Cy l C) : Prop := ∀ a k D I y i, 1 ≤ a → D < l ^ a → I < l ^ a → y < l ^ k → i < l ^ k →
  ‖E.qb (a + k) (D * l ^ k + y) (I * l ^ k + i) - E.qb a D I * E.qb (a + k) y i‖ ≤ lp l (1 / (l : ℝ) ^ a)
def ExtensionApproximation (E : Cy l C) : Prop := ∀ V B, IsOrderOneVanishingBelowLine E V → (∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ B) → ∀ a b D, a ≤ b → 0 < D → D < l ^ a →
  ∀ (m : ℕ) (ρ : ℝ), 1 < ρ → ∃ g : (Fin 2 → C) → C, IsBoundedPolynomialOnRoots (l ^ m) g (B * ρ) ∧ ∀ u u', u + u' < l ^ (m - b) →
    ‖V (E.nd a D (l ^ a - D) * E.nd m u u') - g (E.nd m u u')‖ ≤ B * lp l (pp l a - pp l (b + 1))
def ExtensionLimit (E : Cy l C) : Prop := ∀ (W : (Fin 2 → C) → C) (B η η' : ℝ) (b : ℕ), 0 < η → η < η' → η' ≤ 1 →
  (∀ (m : ℕ) (ρ : ℝ), 1 < ρ → ∃ g : (Fin 2 → C) → C, IsBoundedPolynomialOnRoots (l ^ m) g (B * ρ) ∧ ∀ u u', u + u' < l ^ (m - b) →
    ‖W (E.nd m u u') - g (E.nd m u u')‖ ≤ B * η) →
  ∃ β : (Fin 2 → C) → C, (∀ m, IsBoundedPolynomialOnRoots (l ^ m) β B) ∧ ∀ m u u', u + u' < l ^ (m - b) →
    ‖W (E.nd m u u') - β (E.nd m u u')‖ ≤ B * η'
def ExtensionLemma (E : Cy l C) : Prop := ∀ V B, IsOrderOneVanishingBelowLine E V → (∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ B) → ∀ a b D, a ≤ b → 0 < D → D < l ^ a →
  ∀ t : ℝ, t < pp l a - pp l (b + 1) → ∃ β : (Fin 2 → C) → C, (∀ m, IsBoundedPolynomialOnRoots (l ^ m) β B) ∧ ∀ m u u', u + u' < l ^ (m - b) →
    ‖V (E.nd a D (l ^ a - D) * E.nd m u u') - β (E.nd a D (l ^ a - D) * E.nd m u u')‖ ≤ B * lp l t
def Fr (E : Cy l C) : Prop := ∀ (m : ℕ) (φ : (Unit → C) → C), (∀ x < l ^ m, φ (fun _ => E.ε m ^ x) = x) →
  IsBoundedPolynomialOnRoots (l ^ m) φ l
def PolynomialBoundAtOneLevel (E : Cy l C) : Prop := ∀ (m : ℕ) (f : (Fin 3 → C) → C) (g : (Fin 2 → C) → C) (A : ℝ), IsBoundedPolynomialOnRoots (l ^ m) f A →
  (∀ x < l ^ m, ∀ y < l ^ m, ∀ z < l ^ m, z ≠ 0 → (x + y + z < l ^ m ∨ 2 * l ^ m ≤ x + y + z) →
    f ![E.ε m ^ x, E.ε m ^ y, E.ε m ^ z] = 0) →
  (∀ x < l ^ m, ∀ y < l ^ m, g (E.nd m x y) = if x + y < l ^ m then f ![E.ε m ^ x, E.ε m ^ y, 1] else 0) →
  IsBoundedPolynomialOnRoots (l ^ m) g (A * l)
def pos (E : Cy l C) (T : Fin 2 → C) : C :=
  if ∃ m x y, x < l ^ m ∧ y < l ^ m ∧ l ^ m < x + y ∧ T = E.nd m x y then 1 else 0
def Cut (E : Cy l C) : Prop :=
  (∀ m x y, x < l ^ m → y < l ^ m → pos E (E.nd m x y) = if l ^ m < x + y then 1 else 0) ∧
  (∀ β, Ord l 0 β → β 1 = 0 → IsOrderOneVanishingBelowLine E (β * pos E)) ∧ ∃ V T, IsOrderOneVanishingBelowLine E V ∧ IsPrimePowerTorsionFamily l T ∧ V T ≠ 0
def IsAdmissibleWeight (ω : ℕ → ℕ → ℕ → ℤ) (ep : ℤ) : Prop := ∀ N x y, x < N → y < N →
  |ω N x y| ≤ 2 ∧ (N < x + y → ω N x y = 0) ∧ (0 < x + y → x + y < N → ω N x y ≤ 1) ∧
  (x ≠ 0 → y ≠ 0 → x + y < N → ω N x y = ep)
def wt (l : ℕ) (ω : ℕ → ℕ → ℕ → ℤ) (m x y : ℕ) : ℝ :=
  (∑ c ∈ range m, (ω (l ^ c) (x % l ^ c) (y % l ^ c) : ℝ) * (l : ℝ) ^ c / (l : ℝ) ^ m) + (ω 1 0 0 : ℝ) * pp l (m + 1)
def PeV (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) (e m x y : ℕ) (r : ℝ) : Prop :=
  ∃ z : ℤ, r = lp l ((z : ℝ) / ((e : ℝ) * (l : ℝ) ^ m) + wt l ω m x y) ∧
    ‖(z : ℚ_[l]) - e * (α * x + β * y)‖ ≤ ((l : ℝ) ^ m)⁻¹
def nodeWeight₂ (ep : ℤ) (neg pr : Bool) (N x y : ℕ) : ℤ :=
  (if (if neg then x ≠ 0 ∧ y ≠ 0 ∧ x + y ≤ N else x + y < N) then ep else 0) + if pr ∧ N ∣ x + y then 1 else 0
def IsNonpositiveWeight (ω : ℕ → ℕ → ℕ → ℤ) : Prop := ω 1 0 0 ≤ 1 ∧ ∀ N x y, x < N → y < N → 0 < x + y → ω N x y ≤ 0
def OmG : Prop := (∀ ep neg pr, |ep| ≤ 1 → IsAdmissibleWeight (nodeWeight₂ ep neg pr) ep) ∧ nodeWeight₂ 0 false false = 0 ∧
  IsNonpositiveWeight (nodeWeight₂ (-1) false false) ∧ ∀ pr, IsNonpositiveWeight (nodeWeight₂ (-1) true pr)
structure Act (l : ℕ) (C : Type) [NormedField C] where
  G : Type
  σ : G → C →+* C
  iso : ∀ g x, ‖σ g x‖ = ‖x‖
  ψ : G → (Fin 2 → C) → C
  int : ∀ g m, IsBoundedPolynomialOnRoots (l ^ m) (ψ g) 1
def Act.MovesWithinBound (𝒜 : Act l C) (V : (Fin 2 → C) → C) (t : ℝ) : Prop :=
  ∀ g T, IsPrimePowerTorsionFamily l T → ‖𝒜.ψ g T * 𝒜.σ g (V T) - V T‖ ≤ t
def NodeEigenvalueCondition (E : Cy l C) (𝒜 : Act l C) (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ γ : ℝ, 0 < γ → ∃ e : ℕ, 0 < e ∧
  ∀ m x y, x < l ^ m → y < l ^ m → l ^ m < x + y → ∀ c : C, c ≠ 0 →
    (∀ g, ‖𝒜.ψ g (E.nd m x y) * 𝒜.σ g c - c‖ ≤ ‖c‖ * lp l γ) → PeV α β ω e m x y ‖c‖
def Tr (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop := α = 0 ∧ β = 0 ∧ ω = 0
def S3a (E : Cy l C) : Prop := ∀ 𝒜 α β ω ep, NodeEigenvalueCondition E 𝒜 α β ω → IsAdmissibleWeight ω ep → ep ≠ 0 →
  ∀ f t, Ord l 0 f → 0 ≤ t → 𝒜.MovesWithinBound f t → ∀ m, IsBoundedPolynomialOnRoots (l ^ m) f t
def S3b (E : Cy l C) : Prop := ∀ 𝒜, NodeEigenvalueCondition E 𝒜 0 0 0 →
  ∀ f t, Ord l 0 f → 𝒜.MovesWithinBound f t → (∃ T, IsPrimePowerTorsionFamily l T ∧ ‖f T‖ ≤ t) → ∀ m, IsBoundedPolynomialOnRoots (l ^ m) f t
structure NearSupremumData (E : Cy l C) (V : (Fin 2 → C) → C) (B δ : ℝ) (e : ℕ) (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop where
  ii : IsOrderOneVanishingBelowLine E V
  le : ∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ B
  lub : ∀ t < B, ∃ m x y, x < l ^ m ∧ y < l ^ m ∧ t < ‖V (E.nd m x y)‖
  pos : 0 < B ∧ 0 < δ ∧ 0 < e ∧ ‖e * α‖ ≤ 1 ∧ ‖e * β‖ ≤ 1
  om : ∃ ep, IsAdmissibleWeight ω ep
  dd : ∀ m a b x y, IsIndexNearAntidiagonal l m a b x y → ‖V (E.nd m x y)‖ ≤ B * lp l (min (pp l a - pp l (b + 1)) δ)
  pe : ∀ m x y, x < l ^ m → y < l ^ m → B * lp l δ < ‖V (E.nd m x y)‖ → PeV α β ω e m x y ‖V (E.nd m x y)‖
def DD (E : Cy l C) : Prop := ∀ 𝒜 α β ω ep, NodeEigenvalueCondition E 𝒜 α β ω → IsAdmissibleWeight ω ep → (ep ≠ 0 ∨ Tr α β ω) → ∀ V t, IsOrderOneVanishingBelowLine E V → 0 ≤ t →
  𝒜.MovesWithinBound V t → (∃ T, IsPrimePowerTorsionFamily l T ∧ t < ‖V T‖) → ∃ B δ e, NearSupremumData E V B δ e α β ω ∧ δ ≤ 1 ∧ t ≤ B * lp l (2 * δ)
def NormalizedCoefficientBound (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ m i j, i < l ^ m → j < l ^ m →
  ‖E.be V m i j‖ ≤ B ∧ ∀ a b, IsIndexNearAntidiagonal l m a b i j → ‖E.be V m i j‖ ≤ B * lp l (min (pp l a - pp l (b + 1)) δ)
def NormalizedFunctionComparison (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ a k D D' y y', 1 ≤ a → 1 / (l : ℝ) ^ a ≤ δ →
  D < l ^ a → D' < l ^ a → y < l ^ k → y' < l ^ k →
  ‖V (E.nd (a + k) (D * l ^ k + y) (D' * l ^ k + y')) - ∑ I ∈ range (l ^ a),
    V (E.nd (a + k) (I * l ^ k + y) ((l ^ a - 1 - I) * l ^ k + y')) * E.qb a D I * E.qb a D' (l ^ a - 1 - I)‖
    ≤ B * lp l (1 / (l : ℝ) ^ a)
def F1 (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ a m x y, 1 ≤ a → 1 / (l : ℝ) ^ a ≤ δ →
  x < l ^ m → y < l ^ m → B * lp l (1 / (l : ℝ) ^ a) < ‖V (E.nd m x y)‖ → a < m ∧
  (∀ c, m - a ≤ c → l ^ c < x % l ^ c + y % l ^ c ∨ m < c) ∧ |wt l ω m x y| ≤ 2 * pp l (a + 1) ∧
  ∃ I < l ^ a, I % l ≤ x / l ^ (m - a) % l ∧ ‖V (E.nd m x y)‖ ≤
    ‖V (E.nd m (I * l ^ (m - a) + x % l ^ (m - a)) ((l ^ a - 1 - I) * l ^ (m - a) + y % l ^ (m - a)))‖
def IsNearSupremumNode (E : Cy l C) (V : (Fin 2 → C) → C) (B : ℝ) (e a m x y : ℕ) : Prop :=
  x < l ^ m ∧ y < l ^ m ∧ B * lp l (1 / ((e : ℝ) * (l : ℝ) ^ a)) < ‖V (E.nd m x y)‖
def NormalizedFourNodeRelation (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ a k D₁ D₂ D₃ D₄ y y', 1 ≤ a →
  1 / (l : ℝ) ^ a ≤ δ → IsNearSupremumNode E V B e a (a + k) (D₁ * l ^ k + y) (D₂ * l ^ k + y') →
  IsNearSupremumNode E V B e a (a + k) (D₃ * l ^ k + y) (D₄ * l ^ k + y') →
  ‖e * (α * ((D₁ : ℚ_[l]) - D₃) + β * ((D₂ : ℚ_[l]) - D₄))‖ ≤ ((l : ℝ) ^ a)⁻¹
def DistinctExponentEstimate (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → α ≠ β → ∃ a₁ ≥ 1, 1 / (l : ℝ) ^ a₁ ≤ δ ∧
  ∀ a ≥ a₁, ∀ k I y y', I < l ^ a → y < l ^ k → y' < l ^ k →
    IsNearSupremumNode E V B e a (a + k) (I * l ^ k + y) ((l ^ a - 1 - I) * l ^ k + y') → (α ≠ 0 → I % l = l - 1) ∧ (β ≠ 0 → I % l = 0)
def RationalExponentNormFormula (E : Cy l C) : Prop := ∀ V B δ e (r : ℚ) ω, NearSupremumData E V B δ e r 0 ω → ∃ A₀, ∀ A ≥ A₀, ∀ m x y, IsNearSupremumNode E V B e A m x y →
  ‖V (E.nd m x y)‖ = B * lp l (wt l ω m x y - r * ((l ^ (m - A) - x % l ^ (m - A) : ℕ) : ℝ) / (l : ℝ) ^ m)
def P2 (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ m x y, 1 ≤ m → 1 / (l : ℝ) ^ m ≤ δ →
  x < l ^ m → y < l ^ m → ‖V (E.nd m x y)‖ ≤ B * lp l (pp l m + 1 / (l : ℝ) ^ m)
def Lo (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ m b x y, b ≤ m → x < l ^ m → y < l ^ m →
  x + y < l ^ m + l ^ (m - b) → B * lp l δ < ‖V (E.nd m x y)‖ →
  ‖V (E.nd m x y)‖ ≤ B * lp l (wt l ω m x y - 2 * pp l (b + 1))
def Gd (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop :=
  α * β * (α - β) ≠ 0 ∨ (β = 0 ∧ ((α = 0 ∧ IsNonpositiveWeight ω) ∨ ∃ r : ℚ, 0 < r ∧ α = r))
def NoN (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ¬ Gd α β ω
def EigenfunctionVanishingLemma (E : Cy l C) : Prop := ∀ 𝒜 α β ω ep, NodeEigenvalueCondition E 𝒜 α β ω → IsAdmissibleWeight ω ep → (ep ≠ 0 ∨ Tr α β ω) → Gd α β ω →
  ∀ V t, IsOrderOneVanishingBelowLine E V → 0 ≤ t → 𝒜.MovesWithinBound V t → ∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ t
end PadicSections.G.CyclotomicNodeFunctions
