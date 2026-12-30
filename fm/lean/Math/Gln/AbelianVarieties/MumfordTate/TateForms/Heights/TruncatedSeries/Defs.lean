import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Tower
import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

abbrev Ax (Γ I : Type) (B : ℕ) := (Γ × Bool ⊕ Unit) ⊕ Option (Γ ⊕ I) × Fin B
def cen {Γ I A : Type} [CommRing A] {B : ℕ} (κ : ℕ) (g g' : Γ → A) (u : A) (ξ : I → A) : Ax Γ I B → A :=
  Sum.elim (Sum.elim (fun x => cond x.2 (g x.1) (g' x.1)) fun _ => u) fun x => x.1.elim 2 (Sum.elim g ξ) ^ κ ^ (x.2 + 1 : ℕ)
def PolynomialPresentation : Prop := ∀ (j B : ℕ) (Γ I W : Type) [Fintype Γ] [Fintype I] [Fintype W] (P : Γ → Polynomial (MvPolynomial W ℤ)) (e : I → Γ),
  ∀ᶠ κ : ℕ in atTop, ∀ (N : MvPolynomial Γ ℤ) (F : MvPolynomial (Γ ⊕ I) ℤ), Low (κ ^ B) N → Low (κ ^ B) F →
    ∃ F' : MvPolynomial (W ⊕ I ⊕ Ax Γ I B) ℤ, Low (κ ^ 4) F' ∧ ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (t : W → A) (g g' : Γ → A) (u : A) (ξ : I → A) (o : Ax Γ I B → A),
      (∀ γ, (P γ).eval₂ (aeval t).toRingHom (g γ) = 0 ∧ g' γ * (P γ).derivative.eval₂ (aeval t).toRingHom (g γ) = 1) → u * aeval g N = 1 →
      (∀ a, o a - cen κ g g' u ξ a ∈ 𝔪) → aeval (Sum.elim t (Sum.elim (fun i => g (e i) + ξ i) o)) F' - u * aeval (Sum.elim g ξ) F ∈ 𝔪 ^ j
def TruncatedSeriesSplitting : Prop := ∀ (j : ℕ) (V : Type) (v₀ : V), ∃ C, ∀ s (F : MvPolynomial (Unit ⊕ V) ℤ), Low s F → ∃ S : Fin j → MvPolynomial V ℤ,
  (∀ m, Low (C * (s + 1)) (S m)) ∧ ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (t : A) (x : V → A), x v₀ - t ∈ 𝔪 →
    aeval (Sum.elim (fun _ => t) x) F - ∑ m : Fin j, t ^ (m : ℕ) * aeval x (S m) ∈ 𝔪 ^ j
def TruncationLowPolynomialProperty : Prop := ∀ (V V' J : Type) [Fintype V] [Fintype V'] [Fintype J], ∃ C, ∀ s,
  (∀ t (ι : V → V') (c : V → ℤ) (F : MvPolynomial V ℤ), Low s F → (∀ v, |c v| ≤ 2 ^ t) → Low (C * (s + 1) * (t + 1)) (aeval (fun v => X (ι v) - .C (c v)) F)) ∧
  ∀ (F : MvPolynomial V ℤ) (G H : J → MvPolynomial V ℤ), Low s F → (∀ i, Low s (G i) ∧ Low s (H i)) → Low (C * (s + 1)) (F - ∑ i, G i * H i)
def AlgStmt : Prop := ∀ (E : Type) [Field E] [CharZero E] (L : IntermediateField ℚ E) (t g : E), Algebra.trdeg ℚ L = 1 → t ∈ L → g ∈ L → Transcendental ℚ t →
  ∃ P : Polynomial (MvPolynomial Unit ℤ), P.eval₂ (aeval fun _ => t).toRingHom g = 0 ∧ P.derivative.eval₂ (aeval fun _ => t).toRingHom g ≠ 0

def HouseBound {K : Type} [Field K] (s : ℕ) (y : 𝓞 K) : Prop := ∀ σ : K →+* ℂ, ‖σ y‖ ≤ 2 ^ s
def AllK (P : ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime], (K →+* ℂ_[p]) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]), P io
def GeneratorAndPrimePowerElement : Prop := AllK fun {K _ _ p _} io => ∃ (θ ϖ : 𝓞 K) (f : Polynomial ℤ) (C d : ℕ), d ≠ 0 ∧ f.Monic ∧ f.aeval θ = 0 ∧ f.derivative.aeval θ ≠ 0 ∧
  ϖ ≠ 0 ∧ ‖io ϖ‖ ≤ (p : ℝ)⁻¹ ∧ (∀ y : 𝓞 K, ‖io y‖ ≤ 1) ∧
  (∀ s (y : 𝓞 K), HouseBound s y → ∃ F : Polynomial ℤ, F.natDegree ≤ C ∧ (∀ i, |F.coeff i| ≤ 2 ^ (s + C)) ∧ (d : 𝓞 K) * y = F.aeval θ) ∧
  (∀ s R (y : 𝓞 K), HouseBound s y → ‖io y‖ ≤ ‖io ϖ‖ ^ R → (y ≠ 0 → R ≤ C * s) ∧ ∃ y', y = ϖ ^ R * y' ∧ HouseBound (s + C * R) y') ∧
  ∀ x ∈ closure (Set.range io), ‖x‖ ≤ 1 → ∀ R, ∃ y : 𝓞 K, HouseBound (C * (R + 1)) y ∧ ‖io y - x‖ ≤ ((p : ℝ) ^ R)⁻¹
def jt {V S : Type} [CommRing S] (w : V → S) (g : MvPolynomial V ℤ) : MvPolynomial V S := aeval (fun u => C (w u) + X u) g
def Tiny {V P : Type} {p : ℕ} [Fact p.Prime] (w : V → MvPowerSeries P ℂ_[p]) (d : ℕ) (M : P → ℕ) (δ : ℝ) (g : MvPolynomial V ℤ) : Prop :=
  ∀ (α : V →₀ ℕ) (β : P →₀ ℕ), α.degree < d → (∀ i, β i < M i) → ‖MvPowerSeries.coeff β ((jt w g).coeff α)‖ ≤ δ
def Szd {P S : Type} [CommRing S] (θ : S) (s : ℕ) (x : MvPolynomial P S) : Prop := ∃ F : MvPolynomial (Option P) ℤ, Low s F ∧ x = aeval (·.elim (C θ) X) F
def CentresMovedIntoField : Prop := AllK fun {K _ _ p _} io => ∀ (P V : Type) [Fintype P] [Fintype V] (d : ℕ), ∃ (θ : 𝓞 K) (f : Polynomial ℤ) (c : ℕ),
  f.Monic ∧ f.aeval θ = 0 ∧ f.derivative.aeval θ ≠ 0 ∧ ∀ (L r s M : ℕ) (o : P → ℕ) (w : V → MvPowerSeries P ℂ_[p]), (∀ i, o i ≤ M) →
    (∀ u β, MvPowerSeries.coeff β (w u) ∈ closure (Set.range io) ∧ ‖MvPowerSeries.coeff β (w u)‖ ≤ p ^ L) →
    ∃ (N ε : 𝓞 K) (a : V → MvPolynomial P K), ((p : ℝ) ^ (L * (s + 1) + c))⁻¹ ≤ ‖io N‖ ∧ ‖io N‖ ≤ ((p : ℝ) ^ L)⁻¹ ∧ ‖io ε‖ ≤ ((p : ℝ) ^ r)⁻¹ ∧
      (∀ u (β : P →₀ ℕ), (∀ i, β i < o i) → ‖io ((a u).coeff β) - MvPowerSeries.coeff β (w u)‖ ≤ ((p : ℝ) ^ r)⁻¹) ∧
      let Z := Szd (P := P) (θ : K) (c * (s + 1) ^ 2 * (r + L + M + 1)); let ε' : Option P → MvPolynomial P K := (·.elim (C (ε : K)) fun i => X i ^ o i)
      Z (C (N : K)) ∧ (∀ i, Z (ε' i)) ∧ (∀ u, Z ((N : K) • a u)) ∧ ∀ g, Low s g → Tiny w d (2 * d * o ·) ((p : ℝ) ^ (c * (r + 1)))⁻¹ g →
        ∀ α : V →₀ ℕ, α.degree < d → ∃ x : Option P → _, (∀ i, Z (x i)) ∧ (N : K) • (jt a g).coeff α = ∑ i, ε' i ^ (2 * d) * x i
def Shows {S I J : Type} [CommRing S] (d : ℕ) (x : I → S) (w : J → MvPolynomial I S) (E : Set I) (G : MvPolynomial (I ⊕ J) S) (T : MvPolynomial I S) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra S A] (𝔪 : Ideal A) (ξ : I → A) (o : J → A), (∀ i ∈ E, ξ i ∈ 𝔪) → (∀ a, o a - aeval ξ (w a) ∈ 𝔪) →
    aeval (Sum.elim (fun i => algebraMap S A (x i) + ξ i) o) G - aeval ξ T ∈ 𝔪 ^ d
def Bd {K I J : Type} [Field K] {p : ℕ} [Fact p.Prime] (io : K →+* ℂ_[p]) (s L : ℕ) (w : J → MvPolynomial I K) : Prop := ∃ N : 𝓞 K, N ≠ 0 ∧ HouseBound s N ∧
  ∀ a, (w a).totalDegree ≤ s ∧ ∀ β, ‖io ((w a).coeff β)‖ ≤ p ^ L ∧ ∃ y : 𝓞 K, HouseBound s y ∧ (y : K) = N * (w a).coeff β
abbrev zi {V : Type} (S : Type) [CommRing S] (G : MvPolynomial V ℤ) : MvPolynomial V S := map (Int.castRingHom S) G
def TruncatedSeriesPolynomial : Prop := AllK fun {K _ _ _ _} io => ∀ (I : Type) [Fintype I] (z : I → K) (d B : ℕ), (∀ i, ‖io (z i)‖ ≤ 1) → ∃ c : ℕ, ∀ᶠ κ : ℕ in atTop,
  ∀ (J : Type) (T : J → MvPolynomial I K) (s L : ℕ), c * (s + 1) ≤ κ ^ B → Bd io s L T → ∃ w : Ax (Option I) I B → MvPolynomial I K, Bd io (c * κ ^ B) (L + c) w ∧
    ∀ i, ∃ G, Low (κ ^ 4) G ∧ Shows d z w ∅ (zi K G) (T i)
def zt {n : ℕ} (S : Type) [CommRing S] (i₀ i : Fin n) : MvPowerSeries (Fin n) S := if i = i₀ then 0 else MvPowerSeries.X i
def shiftedRename {I J V : Type} (ι₀ : I → V) (ι : J → V) (s : V → ℤ) (G : MvPolynomial (I ⊕ J) ℤ) : MvPolynomial V ℤ :=
  aeval (Sum.elim (fun i => X (ι₀ i)) fun a => X (ι a) - C (s (ι a))) G
structure Ctr {K V J₁ J₂ J₃ : Type} [Field K] {p n : ℕ} [Fact p.Prime] (io : K →+* ℂ_[p]) (i₀ : Fin n) (x : Fin n → ℂ_[p]) (z : Fin n → K)
    (w₁ : J₁ → MvPolynomial (Fin n) ℂ_[p]) (w₂ : J₂ → MvPolynomial (Fin n) K) (w₃ : J₃ → MvPolynomial Empty K)
    (ι₀ : Fin n → V) (ι₁ : J₁ → V) (ι₂ : J₂ → V) (ι₃ : J₃ → V) (s : V → ℤ) (W : V → MvPowerSeries (Fin n) ℂ_[p]) : Prop where
  h₀ : ∀ i, W (ι₀ i) = .C (x i) + zt _ i₀ i
  h₁ : ∀ a, W (ι₁ a) = aeval (zt ℂ_[p] i₀) (w₁ a) + Int.cast (s (ι₁ a))
  h₂ : ∀ a, W (ι₂ a) = aeval (fun i => MvPowerSeries.C (x i - io (z i)) + zt ℂ_[p] i₀ i) (map io (w₂ a)) + Int.cast (s (ι₂ a))
  h₃ : ∀ a, W (ι₃ a) = .C (io ((w₃ a).coeff 0)) + Int.cast (s (ι₃ a))
def JoinProperty : Prop := AllK fun {K _ _ p _} io => ∀ (V J₁ J₂ J₃ J : Type) [Fintype J] (n d D e : ℕ) (i₀ : Fin n) x z w₁ w₂ w₃ ι₀ (ι₁ : J₁ → V) (ι₂ : J₂ → V) (ι₃ : J₃ → V) s W
  (S : J → MvPolynomial (Fin n ⊕ J₁) ℤ) (F : MvPolynomial (Fin n ⊕ J₂) ℤ) (G : J → MvPolynomial (Empty ⊕ J₃) ℤ) (c : J → ℂ_[p]) (c' : J → K) T₁ T₂ (δ H : ℝ), Ctr io i₀ x z w₁ w₂ w₃ ι₀ ι₁ ι₂ ι₃ s W →
  Shows d x w₁ {i₀} (∑ m, c m • zi _ (S m)) T₁ → Shows d z w₂ ∅ (zi K F) T₂ → (∀ m, Shows d Empty.elim w₃ ∅ (zi K (G m)) (C (c' m))) → Function.Injective ι₀ →
  1 ≤ H → 0 ≤ δ → (∀ i, ‖x i‖ ≤ 1) → (∀ a β, ‖(w₁ a).coeff β‖ ≤ H) → (∀ m, (S m).totalDegree ≤ e ∧ ‖io (c' m) - c m‖ * H ^ e ≤ δ) →
  (∀ β : Fin n →₀ ℕ, β.degree < n * D + d → ‖(aeval (fun i => C (x i - io (z i)) + X i) (map io T₂) - T₁ : MvPolynomial (Fin n) ℂ_[p]).coeff β‖ ≤ δ) →
  Tiny W d (fun _ => D) δ (shiftedRename ι₀ ι₂ s F - ∑ m, shiftedRename Empty.elim ι₃ s (G m) * shiftedRename ι₀ ι₁ s (S m))

variable {K₀ : IntermediateField ℚ ℂ} {n g k : ℕ} (Φ : Raw K₀ n g)
def fl (v : TensorCoordinates₂ g k ℂ) (s : Fin (2 * k) → Fin (g + g)) : Fn n := fun τ => slotwiseTensorAction (fun _ => Φ.per τ) v s
def TruncatedSeriesRecursion : Prop := AllF fun {_ n g} Φ K _ _ => ∀ k, ∃ (m C : ℕ) (w : Fin m → RegK Φ K), ∀ (β : Fin n →₀ ℕ) s, ∃ Q : _ → MvPolynomial (Fin m) ℤ,
  (∀ t, Low (C * (β.degree + 1) * Nat.log 2 (β.degree + 2)) (Q t)) ∧ ∀ (v : TensorCoordinates₂ g k ℂ) (τ : Φ.T),
    dy Φ β (fun τ => fl Φ v s τ) τ = ∑ t, (aeval w (Q t) : RegK Φ K).1 τ * fl Φ v t τ
def IsCut (K : IntermediateField ℚ ℂ) (z : Fin n → ℂ) (M : ℕ) (F : Fn n) (T : MvPolynomial (Fin n) K) : Prop :=
  ∀ β, (T.coeff β : ℂ) = if β.degree < M then MvPowerSeries.coeff β (Φ.ser z F) else 0
def TruncatedSeriesHeightBound : Prop := AllF fun {_ _ g} Φ K _ _ => ∀ (p k : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z (v : TensorCoordinates₂ g k ℂ), z ∈ Φ.T → Φ.fld z ≤ K → Φ.Good io z →
  (∀ s, fl Φ v s z ∈ K) → ∃ C, (∀ s β, ‖io (MvPowerSeries.coeff β (Φ.ser z (fl Φ v s)))‖ ≤ (β.degree + 2) ^ C) ∧ ∀ M, ∃ T, (∀ s, IsCut Φ K z M (fl Φ v s) (T s)) ∧
    Bd (io.comp (algebraMap K ℂ)) (C * (M + 1) * Nat.log 2 (M + 2)) (C * Nat.log 2 (M + 2)) T
def SlowGrowthTailBound : Prop := ∀ (p n c : ℕ) [Fact p.Prime] (u : Fin n → ℂ_[p]), (∀ i, ‖u i‖ < 1) → ∃ c', ∀ (F : MvPowerSeries (Fin n) ℂ_[p]) (T : MvPolynomial (Fin n) ℂ_[p])
  (M R : ℕ) (β : Fin n →₀ ℕ), (∀ γ, ‖MvPowerSeries.coeff γ F‖ ≤ (γ.degree + 2) ^ c) → (∀ γ, T.coeff γ = if γ.degree < M then MvPowerSeries.coeff γ F else 0) →
  2 * β.degree + c' * (R + 1) ≤ M → ‖(aeval (fun i => C (u i) + X i) T : MvPolynomial (Fin n) ℂ_[p]).coeff β -
    ∑' γ : Fin n →₀ ℕ, (∏ i, ((γ + β) i).choose (β i) : ℕ) * MvPowerSeries.coeff (γ + β) F * ∏ i, u i ^ γ i‖ ≤ ((p : ℝ) ^ R)⁻¹
def SpanStmt : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (L : IntermediateField ℚ E) (k : Subfield E) (R : Subring E) (U : Submodule L (ι → L)) (y : ι → E),
  (∀ x ∈ L, x ∈ k ∧ ∃ a ∈ R, a ≠ 0 ∧ a * x ∈ R) → (∀ x ∈ R, x ∈ k) → (∀ s, y s ∈ k) → y ∈ Submodule.span E ((fun w s => (w s : E)) '' (U : Set (ι → L))) →
  ∃ (c : Fin (Module.finrank L U) → E) (b : Fin (Module.finrank L U) → ι → E), (∀ i, c i ∈ k ∧ ∀ s, b i s ∈ R) ∧ y = ∑ i, c i • b i
def Rat (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (φ : RegK Φ K →+* ℂ_[p]) (s : ℕ) {J : Type} (w : J → MvPolynomial (Fin n) ℂ_[p]) : Prop :=
  ∃ u, φ u ≠ 0 ∧ ∀ a β, (w a).coeff β ∈ closure (io '' K) ∧ ‖(w a).coeff β‖ ≤ p ^ s ∧ ∃ f, φ u * (w a).coeff β = φ f ∧
    ∀ N (X : Tow Φ K N), X.HasIntegralSize s ⟨u, X.le u.2⟩ ∧ X.HasIntegralSize s ⟨f, X.le f.2⟩
structure Dat (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (k : ℕ) where
  z : Fin n → ℂ
  x : Fin n → ℂ_[p]
  i₀ : Fin n
  v : TensorCoordinates₂ g k ℂ
  φ : RegK Φ K →+* ℂ_[p]
  y : Fin n → K
  U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g k (Φ.Kx io K z x))
  pt : z ∈ Φ.T ∧ Φ.fld z ≤ K ∧ Φ.PointDegOne io K z x ∧ Transcendental ℚ (x i₀)
  eq : (∀ f, φ f = Φ.val io z x (MumfordTateTateForms.LG.ext Φ f.1)) ∧ (∀ i, (y i : ℂ) = Φ.y z i) ∧ ∀ s, fl Φ v s z ∈ K
  mem : (fun s => Φ.val io z x (fl Φ v s)) ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g k (Φ.Kx io K z x))))
abbrev Dat.J {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} (Δ : Dat Φ K io k) (d : ℕ) :=
  Fin d × Fin (Module.finrank (Φ.Kx io K Δ.z Δ.x) Δ.U)
def TruncatedSeriesAuxProperty : Prop := AllF fun {_ n _} Φ K _ _ => ∀ (p k : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (Δ : Dat Φ K io k) (d B : ℕ), ∃ (m C : ℕ) (c : Δ.J d → ℂ_[p]),
  (∀ i, c i ∈ closure (io '' K)) ∧ ∀ᶠ κ : ℕ in atTop, ∀ M, C * (M + 1) * Nat.log 2 (M + 2) ≤ κ ^ B → ∃ w : Fin m → MvPolynomial (Fin n) ℂ_[p], Rat Φ K io Δ.φ (C * κ ^ B) w ∧
    ∀ s, ∃ (S : Δ.J d → MvPolynomial (Fin n ⊕ Fin m) ℤ) (T : MvPolynomial (Fin n) ℂ_[p]), (∀ i, Low (κ ^ 5) (S i)) ∧ Shows d Δ.x w {Δ.i₀} (∑ i, c i • zi _ (S i)) T ∧
      ∀ β : Fin n →₀ ℕ, β.degree < M → T.coeff β = ∑' γ : Fin n →₀ ℕ, (∏ i, ((γ + β) i).choose (β i) : ℕ) *
        io (MvPowerSeries.coeff (γ + β) (Φ.ser Δ.z (fl Φ Δ.v s))) * ∏ i, (Δ.x i - io (Φ.y Δ.z i)) ^ γ i
def TruncationSmallJet : Prop := AllF fun {_ n _} Φ K _ _ => ∀ (p k : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (Δ : Dat Φ K io k) (d B B' : ℕ), B' + 6 ≤ B → ∃ m C : ℕ,
  ∀ᶠ κ : ℕ in atTop, ∀ D, C * (D + 1) * Nat.log 2 (D + 2) ≤ κ ^ B' → ∃ (w₁ : Fin m → MvPolynomial (Fin n) ℂ_[p]) (S : _ → Δ.J d → MvPolynomial (Fin n ⊕ Fin m) ℤ),
    Rat Φ K io Δ.φ (C * κ ^ B') w₁ ∧ (∀ s i, Low (κ ^ 5) (S s i)) ∧ ∀ M R, C * (M + 1) * Nat.log 2 (M + 2) ≤ κ ^ B → C * (D + R + 1) ≤ M →
    let j := io.comp (algebraMap K ℂ)
    ∃ (w₂ : Ax (Option (Fin n)) (Fin n) B → _) (w₃ : Ax (Option Empty) Empty B → _) (F : _ → _) (G : Δ.J d → _),
      Bd j (C * κ ^ B) (C * Nat.log 2 (M + 2)) w₂ ∧ Bd j (C * κ ^ B) C w₃ ∧ (∀ i, Low (κ ^ 4) (G i) ∧ ∃ c : K, Shows d Empty.elim w₃ ∅ (zi K (G i)) (.C c)) ∧
      ∀ s, Low (κ ^ 4) (F s) ∧ (∃ T, IsCut Φ K Δ.z M (fl Φ Δ.v s) T ∧ Shows d Δ.y w₂ ∅ (zi K (F s)) T) ∧
        ∀ (V : Type) ι₀ ι₁ ι₂ ι₃ (t : V → ℤ) W, Function.Injective ι₀ → Ctr j Δ.i₀ Δ.x Δ.y w₁ w₂ w₃ ι₀ ι₁ ι₂ ι₃ t W →
          Tiny W d (fun _ => D) ((p : ℝ) ^ R)⁻¹ (shiftedRename ι₀ ι₂ t (F s) - ∑ i, shiftedRename Empty.elim ι₃ t (G i) * shiftedRename ι₀ ι₁ t (S s i))

end MumfordTateTateForms.LU.S
