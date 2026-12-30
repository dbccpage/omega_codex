import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
def PruferGroup (l : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ m : ℕ, l ^ m • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [smul_add, pow_add, mul_comm, mul_smul, hm, mul_comm, mul_smul, hn]; simp⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [smul_neg, hm, neg_zero]⟩
variable {l : ℕ} [Fact l.Prime]
def fr (x : PruferGroup l) : ℝ := ((AddCircle.equivIco (1 : ℚ) 0 x.1 : ℚ) : ℝ)
abbrev Au (l : ℕ) [Fact l.Prime] := ℂ_[l] ≃+* ℂ_[l]
abbrev FinitePadicSubfield (l : ℕ) [Fact l.Prime] := {k : IntermediateField ℚ_[l] ℂ_[l] // FiniteDimensional ℚ_[l] k}
abbrev PruferCharEmbedding (l : ℕ) [Fact l.Prime] := {E : AddChar (PruferGroup l) ℂ_[l] // Function.Injective E}
abbrev PruferNode (l r : ℕ) := Fin r → PruferGroup l
def zc : ℤ_[l] →+* ℂ_[l] := (algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom
def chi (σ : Au l) : ℂ_[l] := zc ((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l])
def IsIsometryFixingField (k : FinitePadicSubfield l) (σ : Au l) : Prop := (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ a ∈ k.1, σ a = a
def HoldsOnOpenSubgroup₂ (P : Au l → Prop) : Prop := ∃ k : FinitePadicSubfield l, ∀ σ, IsIsometryFixingField k σ → P σ
section N
variable (E : PruferCharEmbedding l) {r : ℕ}
def S (y : PruferGroup l) : ℂ_[l] := E.1 y - 1
def dq (σ : Au l) (y : PruferGroup l) : ℂ_[l] := if y = 0 then chi σ else σ (S E y) / S E y
def Lam (m : ℕ) (K : ℝ) (V : PruferNode l r → ℂ_[l]) : Prop := ∃ P : MvPolynomial (Fin r) ℂ_[l],
  (∀ d, ‖P.coeff d‖ ≤ K) ∧ ∀ x : PruferNode l r, l ^ m • x = 0 → V x = MvPolynomial.eval (fun j => E.1 (x j)) P
def Bd (K : ℝ) (V : PruferNode l r → ℂ_[l]) : Prop := ∀ m, Lam E m K V
def HasGrowthOrder (h : ℝ) (V : PruferNode l r → ℂ_[l]) : Prop := ∃ K : ℝ, ∀ m : ℕ, Lam E m (K * (l : ℝ) ^ (h * m)) V
def IsIwasawaFunction₂ (V : PruferNode l r → ℂ_[l]) : Prop := ∀ m : ℕ, ∃ P : MvPolynomial (Fin r) ℤ_[l],
  ∀ x : PruferNode l r, l ^ m • x = 0 → V x = MvPolynomial.eval₂ zc (fun j => E.1 (x j)) P
def sm (x : PruferNode l r) : ℝ := ∑ j, fr (x j)
def IsOrderOneVanishingOnSimplex (V : PruferNode l 2 → ℂ_[l]) : Prop := HasGrowthOrder E 1 V ∧ ∀ x, sm x ≤ 1 → V x = 0
def PP (x : PruferNode l 2) : ℝ := ∑' b : ℕ, if 1 ≤ sm (l ^ (b + 1) • x) then ((l : ℝ) ^ (b + 1))⁻¹ else 0
end N
section Sen
variable {n : Type} [Fintype n] [DecidableEq n]
def Coc (k : FinitePadicSubfield l) (U : Au l → Matrix n n ℂ_[l]) : Prop :=
  (∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → U (σ * τ) = U σ * (U τ).map σ) ∧
  ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ∀ i j, ‖(U σ - 1) i j‖ ≤ ε
def IsSen (U : Au l → Matrix n n ℂ_[l]) (Θ : Matrix n n ℂ_[l]) : Prop :=
  ∃ (B Θ₀ : Matrix n n ℂ_[l]) (k : FinitePadicSubfield l) (K : ℝ), IsUnit B ∧ Θ * B = B * Θ₀ ∧ ∀ σ, IsIsometryFixingField k σ → ∀ i j,
    (B⁻¹ * U σ * B.map σ) i j ∈ k.1 ∧
    ‖(B⁻¹ * U σ * B.map σ - 1 - (chi σ - 1) • Θ₀) i j‖ ≤ K * ‖chi σ - 1‖ ^ 2
def HasPureHodgeTateWeight (U : Au l → Matrix n n ℂ_[l]) (j : ℤ) : Prop :=
  ∃ B : Matrix n n ℂ_[l], IsUnit B ∧ HoldsOnOpenSubgroup₂ fun σ => U σ * B.map σ = chi σ ^ j • B
end Sen
section J
variable (E : PruferCharEmbedding l) (k : FinitePadicSubfield l)
def IsNontrivialKummerCharacterProduct (ψ : Au l → PruferNode l 2 → ℂ_[l]) : Prop :=
  ∃ (N r₀ : ℕ) (n c f : Fin N → ℤ) (j : ℤ) (h : ℝ) (p q : PruferNode l 2 → ℂ_[l]) (κ : Au l → PruferNode l 2 →+ PruferGroup l) (k' : FinitePadicSubfield l),
    k.1 ≤ k'.1 ∧ (∀ i, ¬ (l : ℤ) ∣ c i) ∧ h < 1 ∧ HasGrowthOrder E h p ∧ HasGrowthOrder E 0 q ∧ p ≠ 0 ∧ q ≠ 0 ∧
    (∀ σ, IsIsometryFixingField k' σ → ‖chi σ - 1‖ < 1 ∧ ∀ x, (∏ i, ψ σ ![c i • x 0, f i • x 0 + x 1] ^ n i) * σ (p x) * q x =
      chi σ ^ j * E.1 (κ σ x) * p x * σ (q x)) ∧
    (HoldsOnOpenSubgroup₂ fun σ => ∀ x, l ^ r₀ • x = 0 → κ σ x = 0) ∧
    ∀ z : Fin 2 → ℤ, ∃ σ x, IsIsometryFixingField k' σ ∧ l ^ r₀ • x = 0 ∧
      E.1 (κ σ x) * σ (E.1 (z 0 • x 0 + z 1 • x 1)) ≠ E.1 (z 0 • x 0 + z 1 • x 1)
structure JD (ψ : Au l → PruferNode l 2 → ℂ_[l]) (A B : PruferGroup l →+ PruferGroup l) : Prop where
  isR : ∀ σ, IsIsometryFixingField k σ → IsIwasawaFunction₂ E (ψ σ) ∧ ψ σ 0 = 1
  rankOneCocycle : ∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → ∀ x, ψ (σ * τ) x = ψ σ x * σ (ψ τ x)
  pe : ∃ (k' : FinitePadicSubfield l) (e : ℕ), k.1 ≤ k'.1 ∧ 0 < e ∧ ∀ x, ∃ (y : ℂ_[l]) (z : ℤ),
    ‖y‖ = (l : ℝ) ^ (-((z + fr (A (x 0) + B (x 1))) / e + PP x)) ∧
    ∀ σ, IsIsometryFixingField k' σ → ψ σ x * (if 1 ≤ sm x then chi σ else 1) * σ y = y
  nk : IsNontrivialKummerCharacterProduct E k ψ ∧ IsNontrivialKummerCharacterProduct E k fun σ x => ψ σ ![x 1, x 0]
def LL (ψ : Au l → PruferNode l 2 → ℂ_[l]) (s c j : ℤ) (p : ℕ) (σ : Au l) (x : PruferNode l 2) : ℂ_[l] :=
  ψ σ (c • x) ^ s * chi σ ^ j / dq E σ (-(c • (x 0 + x 1))) ^ p
def HasScalarSign (A : PruferGroup l →+ PruferGroup l) (ep : ℤ) : Prop := ∀ (n : ℕ) (p : ℤ), 0 < n → (∀ x, n • A x = p • x) →
  (ep = -1 → 0 ≤ p) ∧ (ep = 1 → p < 0)
def Good (A B : PruferGroup l →+ PruferGroup l) (ep : ℤ) : Prop :=
  (A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B) ∨ (B = 0 ∧ HasScalarSign A ep) ∨ (A = 0 ∧ HasScalarSign B ep)
def NoV (φ : Au l → PruferNode l 2 → ℂ_[l]) : Prop := ∀ (V : PruferNode l 2 → ℂ_[l]) (K : ℝ), IsOrderOneVanishingOnSimplex E V →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, ‖φ σ x * σ (V x) - V x‖ ≤ K) → ∀ x, ‖V x‖ ≤ K
def NoB (φ : Au l → PruferNode l 2 → ℂ_[l]) : Prop := ∀ (V : PruferNode l 2 → ℂ_[l]) (K : ℝ), HasGrowthOrder E 0 V →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, ‖φ σ x * σ (V x) - V x‖ ≤ K) → (∃ x, ‖V x‖ ≤ K) → ∀ x, ‖V x‖ ≤ K
def HasL (φ : Au l → PruferNode l 2 → ℂ_[l]) : Prop := ∀ (c : Au l → PruferNode l 2 → ℂ_[l]) (V : PruferNode l 2 → ℂ_[l]) (K : ℝ),
  IsOrderOneVanishingOnSimplex E V → (∀ σ, IsIsometryFixingField k σ → Bd E K (c σ) ∧ ∀ x, 1 < sm x → φ σ x * σ (V x) - V x = c σ x) →
  ∃ Y, Bd E K Y ∧ ∀ σ, IsIsometryFixingField k σ → ∀ x, φ σ x * σ (Y x) - Y x = c σ x
def w3 (x : PruferNode l 2) : PruferNode l 3 := ![x 0, x 1, 0]
def Wall (x : PruferNode l 3) : Prop := x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 0 + x 1 + x 2 = 0
abbrev Fam (l r : ℕ) [Fact l.Prime] := Au l → PruferNode l r → Matrix (Fin 2) (Fin 2) ℂ_[l]
structure RankTwoModuleDatum (U : Fam l 3) (A B : PruferGroup l →+ PruferGroup l) : Prop where
  isR : ∀ σ, IsIsometryFixingField k σ → (∀ i j, IsIwasawaFunction₂ E fun x => U σ x i j) ∧ U σ 0 = 1
  rankTwoCocycle : ∀ x, Coc k fun σ => U σ x
  e3 : ∀ x, x 2 = 0 → (∀ σ, IsIsometryFixingField k σ → U σ x 1 0 = 0) ∧ HoldsOnOpenSubgroup₂ fun σ => U σ x 0 0 = 1
  e1 : ∀ x, x 0 = 0 → HoldsOnOpenSubgroup₂ fun σ => U σ x *ᵥ ![0, 1] = ![0, 1]
  e2 : ∃ u : PruferNode l 3 → ℂ_[l], IsIwasawaFunction₂ E u ∧ ∀ x, x 1 = 0 → HoldsOnOpenSubgroup₂ fun σ => U σ x *ᵥ ![u x, 1] = ![u x, 1]
  dw : ∀ x, x 0 = 0 ∨ x 1 = 0 → sm x < 1 → HasPureHodgeTateWeight (fun σ => !![(U σ x).det]) 0
  jd : JD E k (fun σ x => U σ (w3 x) 1 1 / U σ (w3 x) 0 0) A B
def H0 (U : Fam l 3) : Prop := ∀ x, ¬ Wall x → sm x < 1 ∨ 2 < sm x →
  ∃ a : ℂ_[l], IsSen (fun σ => U σ x) (a • 1)
def Rel (U U' : Fam l 3) : Prop := ∀ σ, IsIsometryFixingField k σ → (∀ x, Wall x → U' σ x = U σ x) ∧
  (∀ x, (U' σ x).det = (U σ x).det) ∧
  ∃ g, IsIwasawaFunction₂ E g ∧ ∀ x, U' σ x 1 0 - U σ x 1 0 = S E (x 2) ^ 2 * g x
end J
def RankTwoModuleWallTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U : Fam l 3) (A B : PruferGroup l →+ PruferGroup l),
  RankTwoModuleDatum E k U A B → H0 U → (A = B → A = 0) → ∀ x, x 2 = 0 → sm x < 1 → HasPureHodgeTateWeight (fun σ => U σ x) 0
def TowerFamilyPairTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U U' : Fam l 3) (A B : PruferGroup l →+ PruferGroup l),
  RankTwoModuleDatum E k U A B → RankTwoModuleDatum E k U' A B → H0 U → H0 U' → (A = B → A = 0) → Rel E k U U' →
  ∃ X : PruferNode l 3 → Matrix (Fin 2) (Fin 2) ℂ_[l], (∀ i j, IsIwasawaFunction₂ E fun x => X x i j) ∧ (∀ x, (X x).det = 1) ∧
    (∀ x, Wall x → X x = 1) ∧ ∀ σ, IsIsometryFixingField k σ → ∀ x, X x * U σ x = U' σ x * (X x).map σ
def PruferNodeCharacterProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (ψ : Au l → PruferNode l 2 → ℂ_[l]) (A B : PruferGroup l →+ PruferGroup l),
  JD E k ψ A B → ∀ (s c j : ℤ) (p : ℕ), s ^ 2 = 1 → c ^ 2 = 1 → p = 0 ∨ (p = 1 ∧ s = -1 ∧ j = 0) →
    Good A B (-(s * c)) → NoV E k (LL E ψ s c j p)
def CyclotomicPowerNoEigenfunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (j : ℤ), NoV E k fun σ _ => chi σ ^ j
def S3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (ψ : Au l → PruferNode l 2 → ℂ_[l]) (A B : PruferGroup l →+ PruferGroup l),
  JD E k ψ A B → ∀ (s c j : ℤ) (p : ℕ), s ^ 3 = s → c ^ 2 = 1 → p = 0 ∨ (p = 1 ∧ s = -1) → NoB E k (LL E ψ s c j p)
def Ser : Prop := ∀ (l r : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (K : ℝ) (V : PruferNode l r → ℂ_[l]),
  (Bd E K V ↔ ∃ a : (Fin r → ℕ) → ℂ_[l], (∀ d, ‖a d‖ ≤ K) ∧ ∀ x, HasSum (fun d => a d * ∏ j, S E (x j) ^ d j) (V x)) ∧
  (IsIwasawaFunction₂ E V ↔ ∃ a : (Fin r → ℕ) → ℤ_[l], ∀ x, HasSum (fun d => zc (a d) * ∏ j, S E (x j) ^ d j) (V x))
def Un : Prop := ∀ (l r : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (K ζ : ℝ) (V : PruferNode l r → ℂ_[l]) (x₀ : PruferNode l r), 0 < ζ →
  HasGrowthOrder E 0 V → (∀ u, sm u < ζ → ‖V (x₀ + u)‖ ≤ K) → Bd E K V
def OrderOneExtensionEstimate : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (V : PruferNode l 2 → ℂ_[l]) (K η : ℝ) (θ : PruferGroup l) (a b : ℕ), IsOrderOneVanishingOnSimplex E V →
  (∀ x, ‖V x‖ ≤ K) → θ ≠ 0 → l ^ a • θ = 0 → a ≤ b → η < ∑ i ∈ Finset.Icc a b, ((l : ℝ) ^ i)⁻¹ →
  ∃ β, Bd E K β ∧ ∀ u : PruferNode l 2, sm u < ((l : ℝ) ^ b)⁻¹ → ‖V (![θ, -θ] + u) - β (![θ, -θ] + u)‖ ≤ K * (l : ℝ) ^ (-η)
def LemS : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (f : PruferNode l 3 → ℂ_[l]), HasGrowthOrder E 1 f →
  (∀ x, x 2 ≠ 0 → sm x < 1 ∨ 2 ≤ sm x → f x = 0) → HasGrowthOrder E 1 fun x : PruferNode l 2 => if sm x < 1 then f (w3 x) else 0
def OrderOfTruncation : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (β : PruferNode l 2 → ℂ_[l]), HasGrowthOrder E 0 β →
  (HasGrowthOrder E 1 fun x => if sm x < 1 then β x else 0) ∧ (β 0 = 0 → IsOrderOneVanishingOnSimplex E fun x => if 1 < sm x then β x else 0)
def NodeFunctionRingRules : Prop := ∀ (l r : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l),
  (∀ m K K' (V W : PruferNode l r → ℂ_[l]), Lam E m K V → Lam E m K' W → Lam E m (max K K') (V - W) ∧ Lam E m (K * K') (V * W)) ∧
  (∀ V W : PruferNode l r → ℂ_[l], IsIwasawaFunction₂ E V → IsIwasawaFunction₂ E W → IsIwasawaFunction₂ E (V - W) ∧ IsIwasawaFunction₂ E (V * W) ∧ Bd E 1 V) ∧
  (∀ (r' : ℕ) (a : Fin r → Fin r' → ℤ) (V : PruferNode l r → ℂ_[l]),
    (∀ m K, Lam E m K V → Lam E m K fun x : PruferNode l r' => V fun i => ∑ j, a i j • x j) ∧
    (IsIwasawaFunction₂ E V → IsIwasawaFunction₂ E fun x : PruferNode l r' => V fun i => ∑ j, a i j • x j)) ∧
  (∀ (k : FinitePadicSubfield l) σ (V : PruferNode l r → ℂ_[l]), IsIsometryFixingField k σ →
    (∀ m K, Lam E m K V → Lam E m K fun x => σ (V x)) ∧ (IsIwasawaFunction₂ E V → IsIwasawaFunction₂ E fun x => σ (V x)) ∧
    ∀ j, IsIwasawaFunction₂ E fun x : PruferNode l r => dq E σ (x j)) ∧
  (∀ (V : ℕ → PruferNode l r → ℂ_[l]) W, Filter.Tendsto V Filter.atTop (nhds W) →
    (∀ m K, (∀ i, Lam E m K (V i)) → Lam E m K W) ∧ ((∀ i, IsIwasawaFunction₂ E (V i)) → IsIwasawaFunction₂ E W)) ∧
  ∀ V : PruferNode l r → ℂ_[l], Bd E 1 V → ‖V 0‖ = 1 → (∀ x, ‖V x‖ = 1) ∧ Bd E 1 V⁻¹ ∧ (IsIwasawaFunction₂ E V → IsIwasawaFunction₂ E V⁻¹)
def DivisionByWallFunction : Prop := ∀ (l r : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (j : Fin r),
  (∀ K (V : PruferNode l r → ℂ_[l]), Bd E K V → (∀ x, x j = 0 → V x = 0) →
    ∃ g, Bd E K g ∧ (IsIwasawaFunction₂ E V → IsIwasawaFunction₂ E g) ∧ ∀ x, V x = S E (x j) * g x) ∧
  ∀ (x₀ : PruferNode l r) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ g, Bd E 1 g →
    (∀ x, l ^ m • x = 0 → ‖S E (x j) * g x‖ ≤ δ) → ‖g x₀‖ ≤ ε
def AxV : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ), ρ < 1 → ∃ e : ℕ, 0 < e ∧ ∀ y : ℂ_[l], y ≠ 0 →
  (∀ σ, IsIsometryFixingField k σ → ‖σ y - y‖ ≤ ρ * ‖y‖) → ∃ z : ℤ, ‖y‖ = (l : ℝ) ^ ((z : ℝ) / e)
end PadicSections.G.SectionDatumSenTheory
