import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂ (TwistedMatrixConvolution)
open SymplecticTransfer (rt)
abbrev Gc (n : ℕ) := G ℂ n
abbrev Fn (n : ℕ) := Gc n → ℂ
section defs
variable {n m : ℕ}
def ev {ι : Type} (p : MvPolynomial (ι × Bool) ℂ) (x : ι → ℂ) : ℂ := MvPolynomial.eval (fun a => if a.2 then conj (x a.1) else x a.1) p
def PG1 {ι : Type} [Fintype ι] (Θ : (ι → ℂ) → ℂ) : Prop := ∃ p, ∀ x, Θ x = ev p x * (Real.exp (-(2 * Real.pi * ∑ i, ‖x i‖ ^ 2)) : ℝ)
def PG (Φ : (Fin n → Fin m → ℂ) → ℂ) : Prop := ∃ Θ, PG1 Θ ∧ ∀ x, Φ x = Θ fun a : Fin n × Fin m => x a.1 a.2
def PK (d : ℕ) (f : Fn n) : Prop := ∃ p : MvPolynomial ((Fin n × Fin n) × Bool) ℂ, p.totalDegree ≤ d ∧
  ∀ k ∈ MaximalCompactGL ℂ n, f k = ev p fun a => k.val a.1 a.2
def chs (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) : Fin n → ℂ → ℂ := fun a => chC (l a) (μ a)
def E (l : ℕ → ℤ) (μ : ℕ → ℂ) (f : Fn n) : Prop := IsLowerBorelSection (chs l μ n) f ∧ ∃ d, PK d f
def Sm (α : ℝ) (μ : ℕ → ℂ) (n : ℕ) : Prop := 0 ≤ α ∧ α < 1 / 2 ∧ ∀ a < n, |(μ a).re| ≤ α
def pr (f h : Fn n) : ℂ := ∫ k : MaximalCompactGL ℂ n, f k * h k ∂hm _
def av (p f : Fn n) : Fn n := fun g => ∫ k : MaximalCompactGL ℂ n, p k * f (g * k) ∂hm _
def bt : ∀ {n : ℕ}, Fn n → Fn n → ℂ
  | 0, W, W' => W 1 * W' 1
  | n + 1, W, W' => ∫ h, W (em h) * W' (em h) ∂νS ℂ n
def S (b : Bool) (l : ℕ → ℤ) (μ : ℕ → ℂ) : ∀ n, Submodule ℂ (Fn n × Fn n)
  | 0 => Submodule.span ℂ {(1, 1)}
  | n + 1 => Submodule.span ℂ {v | ∃ u ∈ S b l μ n, ∃ Φ, PG Φ ∧ v = (GodementSection (chC (l n) (μ n)) u.1 Φ, God b (chC (l n) (μ n)) u.2 Φ)}
def Wh0 (b : Bool) (α : ℝ) (W : Fn n) : Prop := Continuous W ∧ IsUnipotentEquivariant b W ∧ ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ g, ‖W g‖ ≤ C * gg (α + ε) 0 g
def hM (g : Gc n) : ℝ := 1 + ∑ i, ∑ j, ‖g.val i j‖ + ∑ i, ∑ j, ‖g⁻¹.val i j‖
def lam (n : ℕ) (j : ℤ) (s : ℂ) (x : ℂ) : ℂ := chC j s x * ab x (((n : ℂ) - 1) / 2)
def iZ (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) (j : ℤ) (s : ℂ) : ℂ := ∏ a ∈ Finset.range n, RankinSelbergTheory.iC (l a + j) (s + μ a)
def iL (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  ∏ c ∈ Finset.range m, iZ l μ n (l' c) (s + μ' c)
def Ct (x : ℝ) (F G : ℂ → ℂ) : Prop := Differentiable ℂ G ∧ ∀ s : ℂ, x < s.re → G s = F s
def ZV (b : Bool) (l : ℕ → ℤ) (μ : ℕ → ℂ) (α : ℝ) (j : ℤ) (u : Fn n × Fn n) (Ψ : (Fin n → Fin n → ℂ) → ℂ)
    (V : ℂ → Fn n × Fn n) : Prop := ∃ (r : ℕ) (v : Fin r → Fn n × Fn n) (c : Fin r → ℂ → ℂ), (∀ i, v i ∈ S b l μ n ∧ Differentiable ℂ (c i)) ∧
  (∀ s, V s = ∑ i, c i s • v i) ∧ ∀ s : ℂ, α < s.re → V s = iZ l μ n j s • (TwistedMatrixConvolution Ψ u.1 (lam n j s), TwistedMatrixConvolution Ψ u.2 (lam n j s))
def PsiM (h : m ≤ n) (s : ℂ) (W : Fn n) (w : Fn m) : ℂ :=
  ∫ t, W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ab (dt t) (s - ((n : ℂ) - m) / 2) ∂νS ℂ m
def SM' (h : m ≤ n) (σ : ℝ) (W : Fn n) (w : Fn m) : ℝ≥0∞ :=
  ∫⁻ t, ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ab (dt t) (σ - ((n : ℂ) - m) / 2)‖ₑ ∂νS ℂ m
def pad (u : ℕ → ℝ) (w : Fn m) (Φ : ∀ j, (Fin j → Fin (j + 1) → ℂ) → ℂ) : ∀ d, Fn (m + d)
  | 0 => w
  | d + 1 => God false (chC 0 (u d)) (pad u w Φ d) (Φ (m + d))
end defs
def PGF : Prop := (∀ (ι : Type) [Fintype ι] (Θ : (ι → ℂ) → ℂ), PG1 Θ → ∃ T : SchwartzMap (ι → ℂ) ℂ, ⇑T = Θ) ∧ ∀ n m : ℕ,
  (∀ Φ : (Fin n → Fin m → ℂ) → ℂ, PG Φ → (∃ T : SchwartzMatrixSpace ℂ n m, ⇑T = Φ) ∧
    (∀ k ∈ MaximalCompactGL ℂ n, ∀ k' ∈ MaximalCompactGL ℂ m, PG fun x : Fin n → Fin m → ℂ => Φ (k.val * of x * k'.val : Matrix _ _ ℂ)) ∧
    ∀ X : Matrix (Fin n) (Fin n) ℂ, ∃ Φ', PG Φ' ∧ ∀ x : Fin n → Fin m → ℂ, fderiv ℝ Φ x (X * of x : Matrix _ _ ℂ) = Φ' x) ∧
  (∀ b (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ), PG Φ → ∃ (r : ℕ) (Ψ : Fin r → _) (Θ : Fin r → _), (∀ i, PG (Ψ i) ∧ PG1 (Θ i)) ∧
    ∀ x η, ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.pY b Φ x η = ∑ i, Ψ i x * Θ i η) ∧
  (∀ b (Ψ : (Fin n → Fin n → ℂ) → ℂ) (Θ : (Fin n → ℂ) → ℂ), PG Ψ → PG1 Θ → ∃ Φ, PG Φ ∧ ∀ x η, ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.pY b Φ x η = Ψ x * Θ η) ∧
  (∀ (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ) (Θ : (Fin (n + 1) → ℂ) → ℂ), PG Φ → PG1 Θ →
    PG fun x : Fin (n + 1) → Fin (n + 1) → ℂ => Φ (fun i => x i.castSucc) * Θ (x (Fin.last n))) ∧
  ∀ Ψ : (Fin (n + 1) → Fin (n + 1) → ℂ) → ℂ, PG Ψ → ∃ (r : ℕ) (Φ : Fin r → (Fin n → Fin (n + 1) → ℂ) → ℂ) (Θ : Fin r → _),
    (∀ i, PG (Φ i) ∧ PG1 (Θ i)) ∧ ∀ x, Ψ x = ∑ i, Φ i (fun i => x i.castSucc) * Θ i (x (Fin.last n))
def PGD : Prop := ∀ (ι : Type) [Fintype ι] (X : Type) [MeasurableSpace X] (ν : Measure X) (q : X → ι → ℂ) (c : X → ℂ), Measurable q →
  (∀ a > (0 : ℝ), Integrable (fun x => c x * (Real.exp (-(a * ∑ i, ‖q x i‖ ^ 2)) : ℝ)) ν) →
  (∀ Θ, PG1 Θ → ∫ x, Θ (q x) * c x ∂ν = 0) → ∀ Θ : (ι → ℂ) → ℂ, Continuous Θ → HasCompactSupport Θ → ∫ x, Θ (q x) * c x ∂ν = 0
def KP : Prop := ∀ n : ℕ,
  (∀ F : Fn n, Continuous F → (∀ p d, PK d p → pr p F = 0) → ∀ k ∈ MaximalCompactGL ℂ n, F k = 0) ∧
  (∀ d, ∃ p : Fn n, PK d p ∧ Continuous p ∧ (∀ f, Continuous f → PK d f → ∀ k ∈ MaximalCompactGL ℂ n, av p f k = f k) ∧
    ∀ f h, Continuous f → Continuous h → PK d h → pr (av p f) h = pr f h) ∧
  (∀ d (p f : Fn n), PK d p → Continuous f → PK d (av p f)) ∧
  ∀ l μ, (∀ f : Fn n, IsLowerBorelSection (chs l μ n) f → (∀ k ∈ MaximalCompactGL ℂ n, f k = 0) → f = 0) ∧
    (∀ f h : Fn n, IsLowerBorelSection (chs l μ n) f → IsLowerBorelSection (chs (-l) (-μ) n) h → ∀ x, pr (rt x f) (rt x h) = pr f h) ∧
    (∀ f : Fn n, IsLowerBorelSection (chs l μ n) f → (∀ h, E (-l) (-μ) h → pr f h = 0) → f = 0) ∧
    (∀ F : Fn n, Continuous F → (∀ t ∈ MaximalCompactGL ℂ n, t.val.IsDiag → ∀ k ∈ MaximalCompactGL ℂ n, F (t * k) = (∏ a, chs l μ n a (t.val a a)) * F k) →
      ∃ f, IsLowerBorelSection (chs l μ n) f ∧ ∀ k ∈ MaximalCompactGL ℂ n, f k = F k) ∧
    (∀ d, ∃ (r : ℕ) (e h : Fin r → Fn n), (∀ i, E l μ (e i) ∧ PK d (e i) ∧ E (-l) (-μ) (h i) ∧ PK d (h i)) ∧
      ∀ f, IsLowerBorelSection (chs l μ n) f → PK d f → f = ∑ i, pr f (h i) • e i) ∧
    ∀ U : Submodule ℂ (Fn n), (∀ f ∈ U, E l μ f ∧ ∀ k ∈ MaximalCompactGL ℂ n, rt k f ∈ U) →
      (∀ h, E (-l) (-μ) h → (∀ f ∈ U, pr f h = 0) → h = 0) → ∀ f, E l μ f → f ∈ U
def GS : Prop := ∀ (n : ℕ) l μ α (f : Fn n) (Φ : SchwartzMatrixSpace ℂ n (n + 1)), Sm α μ (n + 1) → IsLowerBorelSection (chs l μ n) f →
  IsLowerBorelSection (chs l μ (n + 1)) (GodementSection (chC (l n) (μ n)) f Φ) ∧ ∀ g a, 0 < a → Integrable (fun h : Gc n =>
    (Real.exp (-(a * ∑ i, ∑ j, ‖hy h 0 g i j‖ ^ 2)) : ℂ) * f h⁻¹ * (chC (l n) (μ n) (dt h) * ab (dt h) ((n + 1) / 2))) (μG ℂ n)
def SB : Prop := ∀ b l μ α (n : ℕ), Sm α μ n → ∀ u ∈ S b l μ n, E l μ u.1 ∧ WhittakerWithSharpGauge b α u.2 ∧ ∀ k ∈ MaximalCompactGL ℂ n, (rt k u.1, rt k u.2) ∈ S b l μ n
def GT2 : Prop := (∀ (n : ℕ) β N, 0 ≤ β → ∃ (C : ℝ) (r : ℕ), ∀ g x : Gc n, gg β N (g * x) ≤ C * hM x ^ r * gg β N g) ∧
  ∀ (m n : ℕ) (h : m < n) (β β' σ : ℝ), 0 ≤ β → 0 ≤ β' → β + β' < σ → ∃ N,
    Integrable (fun t : Gc m => gg β N (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * gg β' 0 t * ‖dt t‖ ^ (2 * (σ - ((n : ℝ) - m) / 2))) (νS ℂ m) ∧
    Integrable (fun t : Gc m => gg β N (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * gg β' 0 (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * ‖dt t‖ ^ (2 * (σ - ((n : ℝ) - m)))) (νS ℂ m)
def PI : Prop := ∀ n : ℕ, ∃ c : ℂ, c ≠ 0 ∧ ∀ b l μ α, Sm α μ n → ∀ u ∈ S b l μ n, ∀ u' ∈ S (!b) (-l) (-μ) n, ∀ x y,
  pr (rt y u.1) (rt x u'.1) = c * bt (rt y u.2) (rt x u'.2)
def Van : Prop := ∀ (n r : ℕ) b α (W W' : Fin r → Fn n), 0 ≤ α → α < 1 / 2 → (∀ i, Wh0 b α (W i) ∧ WhittakerWithSharpGauge (!b) α (W' i)) →
  (∀ x y, ∑ i, bt (rt y (W i)) (rt x (W' i)) = 0) → ∀ x y, ∑ i, W i y * W' i x = 0
def Span : Prop := ∀ b l μ α (n : ℕ), Sm α μ n → ∀ f : Fn n, E l μ f → ∃ W, (f, W) ∈ S b l μ n
def Irr : Prop := ∀ b l μ α (n : ℕ), Sm α μ n → (∀ u ∈ S b l μ n, u.1 = 0 ↔ u.2 = 0) ∧ (∃ u ∈ S b l μ n, u.2 ≠ 0) ∧
  (∀ (F V : Fn n) (c : ℂ), E l μ F → Wh0 b α V → (∀ u ∈ S b l μ n, ∀ u' ∈ S (!b) (-l) (-μ) n, ∀ x y,
      pr (rt y u.1) (rt x u'.1) = c * bt (rt y u.2) (rt x u'.2)) → c ≠ 0 →
    (∀ u' ∈ S (!b) (-l) (-μ) n, ∀ x y, pr (rt y F) (rt x u'.1) = c * bt (rt y V) (rt x u'.2)) → (F, V) ∈ S b l μ n) ∧
  (∀ u ∈ S b l μ n, ∀ p d x, PK d p → Continuous p → (av p (rt x u.1), av p (rt x u.2)) ∈ S b l μ n) ∧
  (∀ (r : ℕ) (f h : Fin r → Fn n), LinearIndependent ℂ f → (∀ i, E l μ (f i) ∧ E (-l) (-μ) (h i)) →
    (∀ x, ∑ i, pr (rt x (f i)) (h i) = 0) → ∀ i, h i = 0) ∧
  ∀ (r : ℕ) (u v : Fin r → Fn n × Fn n), LinearIndependent ℂ u → (∀ i, u i ∈ S b l μ n ∧ v i ∈ S b l μ n) →
    ∃ (p : Fn n) (d q : ℕ) (c : Fin q → ℂ) (x : Fin q → Gc n), PK d p ∧ Continuous p ∧
      ∀ i, (v i).2 = ∑ j, c j • av p (rt (x j) (u i).2)
def Ana : Prop := ∀ (n : ℕ) l μ, (∀ f : Fn n, E l μ f → ∀ (X : Matrix (Fin n) (Fin n) ℂ) (g : Gc n), DifferentiableAt ℝ (fun t : ℝ => f (g * matrixExpGL X t)) 0) ∧
  ∀ U : Submodule ℂ (Fn n), (∀ f ∈ U, E l μ f ∧ (∀ k ∈ MaximalCompactGL ℂ n, rt k f ∈ U) ∧ ∀ X, lieDerivativeAlong (MonoidHom.id _) X f ∈ U) →
    ∀ h, E (-l) (-μ) h → (∀ f ∈ U, pr f h = 0) → ∀ f ∈ U, ∀ g, pr (rt g f) h = 0
def Tate : Prop := ∀ (n : ℕ) l μ α j, Sm α μ n →
  (∀ (Ψ : (Fin n → Fin n → ℂ) → ℂ) (f : Fn n), PG Ψ → IsLowerBorelSection (chs l μ n) f → ∃ d, ∀ s : ℂ, α < s.re →
    IsLowerBorelSection (chs l μ n) (TwistedMatrixConvolution Ψ f (lam n j s)) ∧ PK d (TwistedMatrixConvolution Ψ f (lam n j s))) ∧
  (∀ Ψ (f h : Fn n), PG Ψ → E l μ f → E (-l) (-μ) h → ∃ z, Ct α (fun s => iZ l μ n j s * pr (TwistedMatrixConvolution Ψ f (lam n j s)) h) z) ∧
  ∀ s₀, ∃ Ψ f h z, PG Ψ ∧ E l μ f ∧ E (-l) (-μ) (h : Fn n) ∧ Ct α (fun s => iZ l μ n j s * pr (TwistedMatrixConvolution Ψ f (lam n j s)) h) z ∧ z s₀ ≠ 0
def GJ1 : Prop := ∀ b l μ α j (n : ℕ), Sm α μ n → ∀ u ∈ S b l μ n, ∀ Ψ, PG Ψ → ∃ V, ZV b l μ α j u Ψ V
def GJ2 : Prop := ∀ b l μ α j (n : ℕ) (s₀ : ℂ), Sm α μ n →
  S b l μ n ≤ Submodule.span ℂ {v | ∃ u ∈ S b l μ n, ∃ Ψ V, PG Ψ ∧ ZV b l μ α j u Ψ V ∧ v = V s₀}
def Rec : Prop := ∀ n : ℕ, (∀ α α' j (u s : ℂ) (W w : Fn n) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (r : ℕ) (Ψ : Fin r → SchwartzMatrixSpace ℂ n n)
    (Θ : Fin r → SchwartzMap (Fin n → ℂ) ℂ), |u.re| ≤ α → 0 ≤ α' → α + α' < s.re → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w →
    (∀ x η, ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.pY false Φ x η = ∑ i, Ψ i x * Θ i η) →
    AdjacentRankRankinSelbergIntegral s (God true (chC j u) W Φ) w = ∑ i, EqualRankRankinSelbergIntegral s W (TwistedMatrixConvolution (Ψ i) w (lam n j (s + u))) (Θ i)) ∧
  ∃ c : ℂ, c ≠ 0 ∧ ∀ α α' j (u s : ℂ) (W : Fn (n + 1)) (w : Fn n) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (Θ : SchwartzMap (Fin (n + 1) → ℂ) ℂ),
    |u.re| ≤ α' → 0 ≤ α → α + α' < s.re → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w → EqualRankRankinSelbergIntegral s W (God false (chC j u) w Φ) Θ =
      c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution (fun x => Φ (fun i => x i.castSucc) * Θ (x (Fin.last n))) W (lam (n + 1) j (s + u))) w
def Loc : Prop := ∀ (n : ℕ) l μ α l' μ' α', Sm α μ (n + 1) → Sm α' μ' (n + 1) →
  ((∀ W ∈ S true l μ (n + 1), ∀ w ∈ S false l' μ' n, ∃ G, Ct (α + α') (fun s => iL l μ (n + 1) l' μ' n s * AdjacentRankRankinSelbergIntegral s W.2 w.2) G) ∧
    ∀ s₀, ∃ W ∈ S true l μ (n + 1), ∃ w ∈ S false l' μ' n, ∃ G,
      Ct (α + α') (fun s => iL l μ (n + 1) l' μ' n s * AdjacentRankRankinSelbergIntegral s W.2 w.2) G ∧ G s₀ ≠ 0) ∧
  (∀ W ∈ S true l μ n, ∀ w ∈ S false l' μ' n, ∀ Θ, PG1 Θ → ∃ G, Ct (α + α') (fun s => iL l μ n l' μ' n s * EqualRankRankinSelbergIntegral s W.2 w.2 Θ) G) ∧
    ∀ s₀, ∃ W ∈ S true l μ n, ∃ w ∈ S false l' μ' n, ∃ Θ G, PG1 Θ ∧
      Ct (α + α') (fun s => iL l μ n l' μ' n s * EqualRankRankinSelbergIntegral s W.2 w.2 Θ) G ∧ G s₀ ≠ 0
def PadL : Prop := ∀ (m d : ℕ) (u : ℕ → ℝ) (W : Fn (m + d + 1)) (w : Fn m) (Φ : Tw ℂ), StrictMono u → 1 / 4 < u 0 → u d < 1 / 2 →
  WhittakerWithSharpGauge true (1 / 4) W → WhittakerWithSharpGauge false (1 / 4) w →
  DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W (pad u w (fun j => Φ j) d)) {s | 1 / 2 < s.re} ∧
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → Gc (m + d + 1)) (κ : Y → ℂ) (D H : Y → ℝ) (η ρ' : ℝ), SFinite ν ∧
    Measurable X ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ 0 < η ∧ 0 ≤ ρ' ∧ (∀ y, 0 < D y ∧ 1 ≤ H y ∧ hM (X y) ≤ H y) ∧
    (∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 1 / 2 + η → AdjacentRankRankinSelbergIntegral s W (pad u w (fun j => Φ j) d) =
      ∫ y, κ y * (D y : ℂ) ^ s * PsiM (by omega) s (rt (X y) W) w ∂ν) ∧
    ∀ σ σ' : ℝ, 1 / 2 < σ → σ ≤ 1 / 2 + η → |σ' - 1 / 2| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * SM' (by omega) σ (rt (X y) W) w ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν
def TC : Prop := ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (κ : Y → ℂ) (D H : Y → ℝ) (I : Y → ℂ → ℂ) (B : ℝ → Y → ℝ≥0∞)
  (η ρ' C : ℝ) (r : ℕ), Measurable κ → Measurable D → Measurable H → (∀ σ, Measurable (B σ)) → (∀ s, Measurable (I · s)) → 0 < η → 0 ≤ ρ' →
  (∀ y, 0 < D y ∧ 1 ≤ H y ∧ Differentiable ℂ (I y) ∧ (∀ s : ℂ, ‖s‖ ≤ 2 → ‖I y s‖ ≤ C * H y ^ r) ∧
    ∀ (a b : ℝ) (s : ℂ), 1 / 2 < a → a ≤ s.re → s.re ≤ b → b ≤ 1 / 2 + η → ‖s‖ ≤ 2 → ‖I y s‖ₑ ≤ B a y + B b y) →
  (∀ σ σ' : ℝ, 1 / 2 < σ → σ ≤ 1 / 2 + η → |σ' - 1 / 2| ≤ η → ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * B σ y ∂ν < ∞ ∧
    Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν) →
  ∃ ε > (0 : ℝ), DifferentiableOn ℂ (fun s => ∫ y, κ y * (D y : ℂ) ^ s * I y s ∂ν) (Metric.ball (1 / 2 + 2 * ε : ℂ) (3 * ε)) ∧
    ∀ s ∈ Metric.ball (1 / 2 + 2 * ε : ℂ) (3 * ε), Integrable (fun y => κ y * (D y : ℂ) ^ s * I y s) ν
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.CompactPictureSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections MvPolynomial
variable {n : ℕ}
theorem int_mem {X Y W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [MeasurableSpace Y]
    (ν : Measure Y) (e : X → Module.Dual ℂ W) (sep : ∀ w, (∀ x, e x w = 0) → w = 0) (Φ : Y → W)
    (hi : ∀ x, Integrable (fun y => e x (Φ y)) ν) : ∃ w, ∀ x, e x w = ∫ y, e x (Φ y) ∂ν := by
  have top : Submodule.span ℂ (Set.range e) = ⊤ := by
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq (K := ℂ) (V := W) (W := Submodule.span ℂ (Set.range e))
    have h0 : (Submodule.span ℂ (Set.range e)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [Submodule.mem_dualCoannihilator] at hw
      exact sep w fun x => hw _ (Submodule.subset_span ⟨x, rfl⟩)
    rw [← h, h0]; simp
  have all : ∀ l : Module.Dual ℂ W, Integrable (fun y => l (Φ y)) ν := fun l => by
    have hl : l ∈ Submodule.span ℂ (Set.range e) := top ▸ Submodule.mem_top
    induction hl using Submodule.span_induction with
    | mem l h => obtain ⟨x, rfl⟩ := h; exact hi x
    | zero => simp
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  let b := Module.finBasis ℂ W
  refine ⟨∑ i, (∫ y, b.coord i (Φ y) ∂ν) • b i, fun x => ?_⟩
  have e1 : ∀ y, e x (Φ y) = ∑ i, b.coord i (Φ y) * e x (b i) := fun y => by
    have := congrArg (e x) (b.sum_repr (Φ y))
    rw [map_sum] at this
    simp only [map_smul, smul_eq_mul] at this
    simp only [Module.Basis.coord_apply]
    exact this.symm
  simp only [e1, map_sum, map_smul, smul_eq_mul]
  rw [integral_finset_sum _ fun i _ => (all _).mul_const _]
  exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm
theorem deg_bind {σ τ : Type} (s : σ → MvPolynomial τ ℂ) (hs : ∀ a, (s a).totalDegree ≤ 1) (q : MvPolynomial σ ℂ) :
    (bind₁ s q).totalDegree ≤ q.totalDegree := by
  conv_lhs => rw [← q.support_sum_monomial_coeff]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hm)
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hs i)
abbrev CK (n : ℕ) := C(MaximalCompactGL ℂ n, ℂ)
abbrev Sg (n : ℕ) := (Fin n × Fin n) × Bool
theorem c_ent (i j : Fin n) : Continuous fun k : MaximalCompactGL ℂ n => k.1.val i j :=
  ((Units.continuous_val (M := Matrix (Fin n) (Fin n) ℂ)).comp continuous_subtype_val).matrix_elem i j
def co (a : Sg n) : CK n := ⟨fun k => if a.2 then conj (k.1.val a.1.1 a.1.2) else k.1.val a.1.1 a.1.2, by
  by_cases h : a.2 <;> simp only [h, if_true, Bool.false_eq_true, if_false]
  · exact Complex.continuous_conj.comp (c_ent _ _)
  · exact c_ent _ _⟩
def rs : MvPolynomial (Sg n) ℂ →ₐ[ℂ] CK n := aeval co
theorem parts_lemma59 (f : Sg n → CK n) (q : MvPolynomial (Sg n) ℂ) (k) : aeval f q k = eval (fun a => f a k) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p a hp => rw [map_mul, ContinuousMap.mul_apply, hp]; simp
theorem parts_lemma127 (q : MvPolynomial (Sg n) ℂ) (k) : rs q k = eval (fun a => co a k) q := parts_lemma59 _ _ _
theorem rs_ev (q : MvPolynomial (Sg n) ℂ) (k : MaximalCompactGL ℂ n) : rs q k = ev q fun a => k.1.val a.1 a.2 := by
  rw [parts_lemma127, ev]; rfl
def Vd (n d : ℕ) : Submodule ℂ (CK n) := (restrictTotalDegree (Sg n) ℂ d).map rs.toLinearMap
theorem parts_lemma100 {d} {φ : CK n} : φ ∈ Vd n d ↔ ∃ q : MvPolynomial (Sg n) ℂ, q.totalDegree ≤ d ∧ rs q = φ := by
  simp [Vd, Submodule.mem_map, mem_restrictTotalDegree]
instance (d : ℕ) : FiniteDimensional ℂ (restrictTotalDegree (Sg n) ℂ d) := by
  have f : {m : Sg n →₀ ℕ | (m.sum fun _ e => e) ≤ d}.Finite :=
    Set.Finite.subset (Finsupp.finite_of_degree_le d) fun m hm => by
      change ∑ i ∈ m.support, m i ≤ d
      simpa [Finsupp.sum] using hm
  have := f.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport ℂ {m : Sg n →₀ ℕ | (m.sum fun _ e => e) ≤ d})
instance (d : ℕ) : FiniteDimensional ℂ (Vd n d) := by unfold Vd; infer_instance
theorem stab {θ : C(MaximalCompactGL ℂ n, MaximalCompactGL ℂ n)} (s : Sg n → MvPolynomial (Sg n) ℂ) (hs : ∀ a, (s a).totalDegree ≤ 1)
    (h : ∀ a k, co a (θ k) = eval (fun b => co b k) (s a)) {d} {φ : CK n} (hφ : φ ∈ Vd n d) : φ.comp θ ∈ Vd n d := by
  obtain ⟨q, hq, rfl⟩ := parts_lemma100.1 hφ
  refine parts_lemma100.2 ⟨bind₁ s q, (deg_bind s hs q).trans hq, ?_⟩
  ext k
  have h1 : rs (bind₁ s q) = aeval (fun i => rs (s i)) q := by rw [rs, aeval_bind₁]
  have h2 : (fun a => rs (s a) k) = fun a => co a (θ k) := funext fun a => by rw [h a k, parts_lemma127]
  rw [h1, parts_lemma59, ContinuousMap.comp_apply, parts_lemma127, h2]
theorem K_inv (k : MaximalCompactGL ℂ n) (i j) : (k⁻¹).1.val i j = conj (k.1.val j i) := by
  have h : k.1.valᴴ * k.1.val = 1 := Loc.mem_unitaryMaximalCompact.1 k.2
  have : (k.1⁻¹).val = k.1.valᴴ := Units.inv_eq_of_mul_eq_one_left h
  simp [this]
def lt (g : MaximalCompactGL ℂ n) : C(MaximalCompactGL ℂ n, MaximalCompactGL ℂ n) := ⟨fun k => g * k, by fun_prop⟩
def rtm (g : MaximalCompactGL ℂ n) : C(MaximalCompactGL ℂ n, MaximalCompactGL ℂ n) := ⟨fun k => k * g, by fun_prop⟩
def iv : C(MaximalCompactGL ℂ n, MaximalCompactGL ℂ n) := ⟨fun k => k⁻¹, continuous_inv⟩
theorem deg1 (a : Sg n) (c : ℂ) : (C c * X a : MvPolynomial (Sg n) ℂ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simp)
theorem parts_lemma56 (g : MaximalCompactGL ℂ n) {d} {φ : CK n} (h : φ ∈ Vd n d) : φ.comp (lt g) ∈ Vd n d := by
  refine stab (fun a => ∑ c, C (if a.2 then conj (g.1.val a.1.1 c) else g.1.val a.1.1 c) * X ((c, a.1.2), a.2))
    (fun a => (totalDegree_finset_sum _ _).trans (Finset.sup_le fun c _ => deg1 _ _)) (fun a k => ?_) h
  obtain ⟨⟨i, j⟩, b⟩ := a
  cases b <;> simp [co, lt, Matrix.mul_apply, map_sum]
theorem parts_lemma55 {d} {φ : CK n} (h : φ ∈ Vd n d) : φ.comp iv ∈ Vd n d := by
  refine stab (fun a => X ((a.1.2, a.1.1), !a.2)) (fun a => by simp) (fun a k => ?_) h
  obtain ⟨⟨i, j⟩, b⟩ := a
  have := K_inv k i j
  cases b
  · simpa [co, iv] using this
  · simp only [co, iv]
    simpa using congrArg conj this
theorem parts_lemma57 (g : MaximalCompactGL ℂ n) {d} {φ : CK n} (h : φ ∈ Vd n d) : φ.comp (rtm g) ∈ Vd n d := by
  have := parts_lemma55 (parts_lemma56 g⁻¹ (parts_lemma55 h))
  convert this using 1
  ext k
  simp [rtm, iv, lt]
def sw (a : Sg n) : Sg n := (a.1, !a.2)
def cj (q : MvPolynomial (Sg n) ℂ) : MvPolynomial (Sg n) ℂ := rename sw (map (starRingEnd ℂ) q)
theorem parts_lemma64 (a : Sg n) : co (sw a) = star (co a) := by
  obtain ⟨⟨i, j⟩, b⟩ := a
  ext k
  cases b <;> simp [co, sw]
theorem rs_cj (q : MvPolynomial (Sg n) ℂ) : rs (cj q) = star (rs q) := by
  induction q using MvPolynomial.induction_on with
  | C a => ext k; simp [cj, rs]
  | add p q hp hq => simp only [cj, map_add, star_add] at *; rw [hp, hq]
  | mul_X p a hp =>
    simp only [cj, map_mul, star_mul'] at *
    rw [hp]
    simp [rs, parts_lemma64]
theorem parts_lemma58 {d} {φ : CK n} (h : φ ∈ Vd n d) : star φ ∈ Vd n d := by
  obtain ⟨q, hq, rfl⟩ := parts_lemma100.1 h
  refine parts_lemma100.2 ⟨cj q, ?_, rs_cj q⟩
  refine (totalDegree_rename_le _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans hq)
theorem star_rng {a : CK n} (h : a ∈ (rs (n := n)).range.carrier) : star a ∈ (rs (n := n)).range.carrier := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨cj q, rs_cj q⟩
def SA (n : ℕ) : StarSubalgebra ℂ (CK n) := { (rs (n := n)).range with star_mem' := star_rng }
theorem SA_top : (SA n).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro x y hxy
  have : ∃ i j, x.1.val i j ≠ y.1.val i j := by
    by_contra h
    exact hxy (Subtype.ext (Units.ext (Matrix.ext fun i j => by_contra fun e => h ⟨i, j, e⟩)))
  obtain ⟨i, j, h⟩ := this
  refine ⟨_, ⟨rs (X ((i, j), false)), ⟨X _, rfl⟩, rfl⟩, ?_⟩
  simpa [rs, co] using h
def Bf (n : ℕ) : LinearMap.BilinForm ℂ (CK n) := LinearMap.mk₂ ℂ (fun φ ψ => ∫ k, φ k * ψ k ∂hm (MaximalCompactGL ℂ n))
  (fun a b c => by
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add (A.int_K (by fun_prop)) (A.int_K (by fun_prop)))
  (fun c a b => by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _)
  (fun a b c => by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (A.int_K (by fun_prop)) (A.int_K (by fun_prop)))
  (fun c a b => by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c]
    exact integral_const_mul _ _)
theorem Bf_apply (φ ψ : CK n) : Bf n φ ψ = ∫ k, φ k * ψ k ∂hm (MaximalCompactGL ℂ n) := rfl
theorem parts_lemma3 (φ ψ : CK n) : Bf n φ ψ = Bf n ψ φ := by simp only [Bf_apply, mul_comm]
theorem parts_lemma2 {φ : CK n} (h : Bf n φ (star φ) = 0) : φ = 0 := by
  have c : Continuous fun k => ‖φ k‖ ^ 2 := by fun_prop
  have e : ∫ k, ((‖φ k‖ ^ 2 : ℝ) : ℂ) ∂hm (MaximalCompactGL ℂ n) = 0 := by
    rw [← h, Bf_apply]
    congr 1; funext k
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal] at e
  have e' : ∫ k, ‖φ k‖ ^ 2 ∂hm (MaximalCompactGL ℂ n) = 0 := by exact_mod_cast e
  rw [integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (c.integrable_of_hasCompactSupport (.of_compactSpace _))] at e'
  have := (Continuous.ae_eq_iff_eq (hm (MaximalCompactGL ℂ n)) c continuous_const).1 e'
  ext k
  have h0 : ‖φ k‖ ^ 2 = 0 := congrFun this k
  simpa using h0
theorem dens {φ : CK n} (h : ∀ q, Bf n (rs q) φ = 0) : φ = 0 := by
  let L : CK n →ₗ[ℂ] ℂ := (Bf n).flip φ
  have cL : Continuous L := AddMonoidHomClass.continuous_of_bound L ‖φ‖ fun ψ => by
    have : ‖L ψ‖ ≤ (‖ψ‖ * ‖φ‖) * (hm (MaximalCompactGL ℂ n)).real univ := norm_integral_le_of_norm_le_const (Eventually.of_forall fun k => by
      rw [norm_mul]
      exact mul_le_mul (ψ.norm_coe_le_norm k) (φ.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))
    simpa [mul_comm] using this
  have hc : IsClosed {ψ : CK n | L ψ = 0} := isClosed_eq cL continuous_const
  have mem : star φ ∈ (SA n).topologicalClosure := by rw [SA_top]; trivial
  have : star φ ∈ {ψ : CK n | L ψ = 0} := closure_minimal (s := ((SA n : StarSubalgebra ℂ (CK n)) : Set (CK n))) (by
    rintro _ ⟨q, rfl⟩
    exact h q) hc mem
  exact parts_lemma2 ((parts_lemma3 _ _).trans this)
end CyclicBaseChange.I.CompactPictureSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.CompactPictureSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections MvPolynomial
variable {n : ℕ}
theorem swapI {S H : Subgroup (G ℂ n)} [CompactSpace S] [CompactSpace H] {F : S → H → ℂ} (h : Continuous (Function.uncurry F)) :
    ∫ x, ∫ y, F x y ∂hm H ∂hm S = ∫ y, ∫ x, F x y ∂hm S ∂hm H :=
  integral_integral_swap (h.integrable_of_hasCompactSupport (.of_compactSpace _))
def res (f : Fn n) (hf : Continuous f) : CK n := ⟨fun k => f k.1, hf.comp continuous_subtype_val⟩
def pe (q : MvPolynomial (Sg n) ℂ) : Fn n := fun g => ev q fun a => g.val a.1 a.2
theorem parts_lemma112 (q : MvPolynomial (Sg n) ℂ) : Continuous (pe q) := by
  have h : ∀ i j : Fin n, Continuous fun g : Gc n => g.val i j := fun i j =>
    (Units.continuous_val (M := Matrix (Fin n) (Fin n) ℂ)).matrix_elem i j
  refine (MvPolynomial.continuous_eval q).comp (continuous_pi fun a => ?_)
  by_cases e : a.2 <;> simp only [e, if_true, Bool.false_eq_true, if_false]
  · exact Complex.continuous_conj.comp (h _ _)
  · exact h _ _
theorem pk_iff {d} {f : Fn n} : PK d f ↔ ∃ φ ∈ Vd n d, ∀ k : MaximalCompactGL ℂ n, f k.1 = φ k := by
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨rs q, parts_lemma100.2 ⟨q, hq, rfl⟩, fun k => by rw [h _ k.2, rs_ev]⟩
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨q, hq, rfl⟩ := parts_lemma100.1 hφ
    exact ⟨q, hq, fun k hk => by rw [h ⟨k, hk⟩, rs_ev]⟩
theorem parts_lemma126 (q : MvPolynomial (Sg n) ℂ) : res (pe q) (parts_lemma112 q) = rs q := by
  ext k; rw [rs_ev]; rfl
theorem lift {d} {φ : CK n} (h : φ ∈ Vd n d) : ∃ (p : Fn n) (c : Continuous p), PK d p ∧ res p c = φ := by
  obtain ⟨q, hq, rfl⟩ := parts_lemma100.1 h
  exact ⟨pe q, parts_lemma112 q, pk_iff.2 ⟨rs q, h, fun k => by rw [rs_ev]; rfl⟩, parts_lemma126 q⟩
theorem pk_res {d} {f : Fn n} (c : Continuous f) (h : PK d f) : res f c ∈ Vd n d := by
  obtain ⟨φ, hφ, e⟩ := pk_iff.1 h
  convert hφ
  ext k; exact e k
theorem pk_of {d} {f : Fn n} (c : Continuous f) (h : res f c ∈ Vd n d) : PK d f := pk_iff.2 ⟨_, h, fun _ => rfl⟩
theorem pr_res {f h : Fn n} (cf : Continuous f) (ch : Continuous h) : pr f h = Bf n (res f cf) (res h ch) := rfl
theorem pr_congr {f f' h h' : Fn n} (e : ∀ k : MaximalCompactGL ℂ n, f k.1 = f' k.1) (e' : ∀ k : MaximalCompactGL ℂ n, h k.1 = h' k.1) : pr f h = pr f' h' := by
  simp only [pr, e, e']
def Bd (n d : ℕ) : LinearMap.BilinForm ℂ (Vd n d) := (Bf n).restrict (Vd n d)
theorem parts_lemma1 (d : ℕ) : (Bd n d).Nondegenerate := by
  have l : ∀ x : Vd n d, (∀ y, Bd n d x y = 0) → x = 0 := fun x h =>
    Subtype.ext (parts_lemma2 (h ⟨_, parts_lemma58 x.2⟩))
  refine ⟨l, fun y h => l y fun x => ?_⟩
  exact (parts_lemma3 _ _).trans (h x)
theorem repr (d : ℕ) (l : Module.Dual ℂ (Vd n d)) : ∃ ψ ∈ Vd n d, ∀ (φ) (h : φ ∈ Vd n d), Bf n ψ φ = l ⟨φ, h⟩ := by
  refine ⟨_, ((Bd n d).toDual (parts_lemma1 d)).symm l |>.2, fun φ h => ?_⟩
  exact LinearMap.BilinForm.apply_toDual_symm_apply (B := Bd n d) (hB := parts_lemma1 d) l ⟨φ, h⟩
theorem dualB (d : ℕ) : ∃ (r : ℕ) (e e' : Fin r → CK n), (∀ i, e i ∈ Vd n d ∧ e' i ∈ Vd n d) ∧
    ∀ φ ∈ Vd n d, φ = ∑ i, Bf n φ (e' i) • e i := by
  let b := Module.finBasis ℂ (Vd n d)
  let b' := (Bd n d).dualBasis (parts_lemma1 d) b
  refine ⟨_, fun i => (b' i).1, fun i => (b i).1, fun i => ⟨(b' i).2, (b i).2⟩, fun φ h => ?_⟩
  have e1 : ∀ i, b'.repr ⟨φ, h⟩ i = Bd n d ⟨φ, h⟩ (b i) := fun i => LinearMap.BilinForm.dualBasis_repr_apply _ _ _ _
  have := b'.sum_repr ⟨φ, h⟩
  simp only [e1] at this
  calc φ = ((⟨φ, h⟩ : Vd n d) : CK n) := rfl
    _ = ((∑ i, Bd n d ⟨φ, h⟩ (b i) • b' i : Vd n d) : CK n) := by rw [this]
    _ = _ := by rw [AddSubmonoidClass.coe_finset_sum]; rfl
theorem int_rt (F : MaximalCompactGL ℂ n → ℂ) (g : MaximalCompactGL ℂ n) : ∫ k, F (k * g) ∂hm (MaximalCompactGL ℂ n) = ∫ k, F k ∂hm (MaximalCompactGL ℂ n) := integral_mul_right_eq_self F g
theorem int_lt (F : MaximalCompactGL ℂ n → ℂ) (g : MaximalCompactGL ℂ n) : ∫ k, F (g * k) ∂hm (MaximalCompactGL ℂ n) = ∫ k, F k ∂hm (MaximalCompactGL ℂ n) := integral_mul_left_eq_self F g
theorem parts_lemma88 (F : MaximalCompactGL ℂ n → ℂ) : ∫ k, F k⁻¹ ∂hm (MaximalCompactGL ℂ n) = ∫ k, F k ∂hm (MaximalCompactGL ℂ n) := integral_inv_eq_self F _
theorem ker (d : ℕ) : ∃ p ∈ Vd n d, p.comp iv = p ∧ ∀ φ ∈ Vd n d, Bf n p φ = φ 1 := by
  let l : Module.Dual ℂ (Vd n d) := { toFun := fun φ => φ.1 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨p, hp, e⟩ := repr d l
  refine ⟨p, hp, ?_, fun φ h => e φ h⟩
  have : (⟨p.comp iv, parts_lemma55 hp⟩ : Vd n d) - ⟨p, hp⟩ = 0 := (parts_lemma1 d).1 _ fun y => by
    have e1 : Bf n (p.comp iv) y.1 = Bf n p (y.1.comp iv) := by
      simp only [Bf_apply]
      rw [← parts_lemma88]
      simp [iv]
    have e2 := e _ (parts_lemma55 y.2)
    have e3 := e _ y.2
    show Bf n (p.comp iv - p) y.1 = 0
    rw [map_sub, LinearMap.sub_apply, e1, e2, e3]
    simp [l, iv]
  exact congrArg Subtype.val (sub_eq_zero.1 this)
theorem cl1 (F : Fn n) (c : Continuous F) (h : ∀ p d, PK d p → pr p F = 0) : ∀ k ∈ MaximalCompactGL ℂ n, F k = 0 := by
  have : res F c = 0 := dens fun q => by
    rw [← parts_lemma126 q, ← pr_res]
    exact h _ q.totalDegree (pk_iff.2 ⟨rs q, parts_lemma100.2 ⟨q, le_rfl, rfl⟩, fun k => by rw [rs_ev]; rfl⟩)
  exact fun k hk => congrArg (fun φ : CK n => φ ⟨k, hk⟩) this
theorem cl2 (d : ℕ) : ∃ p : Fn n, PK d p ∧ Continuous p ∧ (∀ f, Continuous f → PK d f → ∀ k ∈ MaximalCompactGL ℂ n, av p f k = f k) ∧
    ∀ f h, Continuous f → Continuous h → PK d h → pr (av p f) h = pr f h := by
  obtain ⟨p0, h0, iv0, e0⟩ := ker (n := n) d
  obtain ⟨p, cp, hp, rfl⟩ := lift h0
  have key : ∀ (f : Fn n) (c : Continuous f), PK d f → ∀ k : MaximalCompactGL ℂ n, av p f k.1 = f k.1 := fun f c hf k => by
    exact (e0 _ (parts_lemma56 k (pk_res c hf))).trans (by simp [lt, res])
  refine ⟨p, hp, cp, fun f c hf k hk => key f c hf ⟨k, hk⟩, fun f h cf ch hh => ?_⟩
  have ivp : ∀ k : MaximalCompactGL ℂ n, p k⁻¹.1 = p k.1 := fun k => congrArg (fun φ : CK n => φ k) iv0
  have s1 : pr (av p f) h = ∫ k, ∫ g, p k.1 * f (g.1 * k.1) * h g.1 ∂hm (MaximalCompactGL ℂ n) ∂hm (MaximalCompactGL ℂ n) := by
    simp only [pr, av, ← integral_mul_const]
    exact swapI (F := fun (g k : MaximalCompactGL ℂ n) => p k.1 * f (g.1 * k.1) * h g.1)
      (((cp.comp (by fun_prop)).mul (cf.comp (by fun_prop))).mul (ch.comp (by fun_prop)))
  have s2 : ∀ k : MaximalCompactGL ℂ n, ∫ g, p k.1 * f (g.1 * k.1) * h g.1 ∂hm (MaximalCompactGL ℂ n) =
      ∫ g, p k.1 * f g.1 * h (g * k⁻¹).1 ∂hm (MaximalCompactGL ℂ n) := fun k => by
    rw [← int_rt (fun g => p k.1 * f g.1 * h (g * k⁻¹).1) k]
    simp
  simp only [s2] at s1
  rw [s1, swapI (F := fun (k g : MaximalCompactGL ℂ n) => p k.1 * f g.1 * h (g * k⁻¹).1)
    (((cp.comp (by fun_prop)).mul (cf.comp (by fun_prop))).mul (ch.comp (by fun_prop)))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show ∫ k, p k.1 * f g.1 * h (g * k⁻¹).1 ∂hm (MaximalCompactGL ℂ n) = f g.1 * h g.1
  rw [← parts_lemma88]
  have := key h ch hh g
  simp only [av] at this
  rw [← this, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [inv_inv, ivp]
  simp only [Subgroup.coe_mul]
  ring
theorem cl3 (d : ℕ) (p f : Fn n) (hp : PK d p) (c : Continuous f) : PK d (av p f) := by
  obtain ⟨φ, hφ, e⟩ := pk_iff.1 hp
  let E : MaximalCompactGL ℂ n → Module.Dual ℂ (Vd n d) := fun x =>
    { toFun := fun ψ => ψ.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Φ : MaximalCompactGL ℂ n → Vd n d := fun k => f k.1 • ⟨(φ.comp (rtm k)).comp iv, parts_lemma55 (parts_lemma57 k hφ)⟩
  obtain ⟨w, hw⟩ := int_mem (hm (MaximalCompactGL ℂ n)) E (fun w h => Subtype.ext (ContinuousMap.ext h)) Φ fun x => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    show Continuous fun k : MaximalCompactGL ℂ n => f k.1 * φ (x⁻¹ * k)
    exact (c.comp continuous_subtype_val).mul (φ.continuous.comp (continuous_const.mul continuous_id))
  refine pk_iff.2 ⟨w.1, w.2, fun g => ?_⟩
  rw [show w.1 g = E g w from rfl, hw g]
  show ∫ k, p k.1 * f (g.1 * k.1) ∂hm (MaximalCompactGL ℂ n) = ∫ k, f k.1 * φ (g⁻¹ * k) ∂hm (MaximalCompactGL ℂ n)
  rw [← int_lt (fun k => f k.1 * φ (g⁻¹ * k)) g]
  simp only [inv_mul_cancel_left, Subgroup.coe_mul, e, mul_comm, ← Subgroup.coe_mul]
end CyclicBaseChange.I.CompactPictureSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.PartsPart04
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
variable {n : ℕ}
theorem ev_cd {ι : Type} [Fintype ι] (p : MvPolynomial (ι × Bool) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ι → ℂ => ev p x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [ev] using contDiff_const
  | add p q hp hq => simpa [ev] using hp.add hq
  | mul_X p a hp =>
    simp only [ev, map_mul, MvPolynomial.eval_X]
    refine ContDiff.mul hp ?_
    rcases a with ⟨i, s⟩
    cases s
    · simpa using contDiff_apply ℝ ℂ i
    · simp only [if_true]
      exact Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i)
theorem ev_sub {ι : Type} [Fintype ι] (p : MvPolynomial (ι × Bool) ℂ) (d : ℕ) (hd : p.totalDegree ≤ d) (c : ι → ι → ℂ) :
    ∃ q : MvPolynomial (ι × Bool) ℂ, q.totalDegree ≤ d ∧ ∀ x : ι → ℂ, ev p (fun a => ∑ b, c a b * x b) = ev q x := by
  let L : ι × Bool → MvPolynomial (ι × Bool) ℂ := fun a =>
    ∑ b, MvPolynomial.C (if a.2 then conj (c a.1 b) else c a.1 b) * MvPolynomial.X (b, a.2)
  have dL : ∀ a, (L a).totalDegree ≤ 1 := fun a => MvPolynomial.totalDegree_finsetSum_le fun b _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  refine ⟨MvPolynomial.aeval L p, ?_, fun x => ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (algebraMap ℂ (MvPolynomial (ι × Bool) ℂ) (p.coeff s)).totalDegree = 0 := MvPolynomial.totalDegree_C _
    rw [h1, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun a _ => (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (dL a))) ?_
    simp only [mul_one]
    refine le_trans ?_ (MvPolynomial.le_totalDegree hs |>.trans hd)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  · have e : ∀ a : ι × Bool, MvPolynomial.eval (fun a : ι × Bool => if a.2 then conj (x a.1) else x a.1) (L a) =
        if a.2 then conj (∑ b, c a.1 b * x b) else ∑ b, c a.1 b * x b := fun a => by
      rcases a with ⟨i, s⟩
      cases s <;> simp [L, map_sum, map_mul]
    simp only [ev]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul, map_prod, map_pow, e, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
abbrev J : Gc n := SymplecticTransfer.Jn n ℂ
def Lf (f : Fn n) : Fn n := fun g => f (J * g)
theorem J_sq : (J : Gc n) * J = 1 := SymplecticTransfer.Jn_mul_self_eq_one
theorem J_mul (g : Gc n) (i j) : (J * g).val i j = g.val i.rev j := by
  simp [Matrix.mul_apply, SymplecticTransfer.Jn_val]
theorem parts_lemma16 : (J : Gc n).valᴴ = (J : Gc n).val := by
  ext i j
  simp only [conjTranspose_apply, SymplecticTransfer.Jn_val]
  have : (i = j.rev) ↔ (j = i.rev) := by
    constructor <;> (rintro rfl; simp)
  by_cases h : j = i.rev <;> simp [h, this] 
theorem J_mem : (J : Gc n) ∈ MaximalCompactGL ℂ n := Subgroup.subset_closure (by
  show (J : Gc n).valᴴ * (J : Gc n).val = 1
  rw [parts_lemma16, ← Units.val_mul, J_sq]; rfl)
theorem rho_rev (a : Fin n) : rhoB n a.rev = -rhoB n a := by
  have : ((a.rev : ℕ) : ℂ) = (n : ℂ) - 1 - a := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  simp only [rhoB, this]; ring
def cp (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) : Fin n → ℂ → ℂ := fun a => chs l μ n a.rev
theorem eqv_L {l μ} {f : Fn n} (h : IsLowerBorelSection (chs l μ n) f) : LocalHarmonicAnalysis.Lr.Eqv (cp l μ n) (Lf f) := by
  intro b g hb
  have e : J * (b * g) = (J * b * J) * (J * g) := by
    calc J * (b * g) = J * b * 1 * g := by simp [mul_assoc]
      _ = _ := by rw [← J_sq (n := n)]; simp only [mul_assoc]
  have v : ∀ i j, (J * b * J : Gc n).val i j = b.val i.rev j.rev := fun i j => by
    rw [mul_assoc, J_mul]
    have : ∀ x : Fin n, (j = x.rev) ↔ (x = j.rev) := fun x => by
      constructor <;> (rintro rfl; simp)
    simp [Matrix.mul_apply, SymplecticTransfer.Jn_val, this]
  have t : (J * b * J : Gc n).valᵀ.BlockTriangular id := fun i j (hij : j < i) => by
    rw [transpose_apply, v]
    exact hb (show i.rev < j.rev by simpa [Fin.rev_lt_rev] using hij)
  show f (J * (b * g)) = _ * f (J * g)
  rw [e, h.2 _ _ t]
  congr 1
  simp only [v, cB]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun a => ?_
  simp only [Fin.revPerm_apply, cp, Fin.rev_rev, rho_rev, ab]
theorem fin_K (p : MvPolynomial ((Fin n × Fin n) × Bool) ℂ) (d) (hd : p.totalDegree ≤ d) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : MaximalCompactGL ℂ n => fun x : MaximalCompactGL ℂ n =>
      ev p fun a => (x.1 * k.1).val a.1.rev a.2)) := by
  let Φ : MvPolynomial ((Fin n × Fin n) × Bool) ℂ →ₗ[ℂ] (MaximalCompactGL ℂ n → ℂ) :=
    { toFun := fun q x => ev q fun a => x.1.val a.1 a.2
      map_add' := fun a b => by ext x; simp [ev]
      map_smul' := fun c a => by ext x; simp [ev, MvPolynomial.smul_eval] }
  have : Submodule.span ℂ (Set.range fun k : MaximalCompactGL ℂ n => fun x : MaximalCompactGL ℂ n => ev p fun a => (x.1 * k.1).val a.1.rev a.2) ≤
      (MvPolynomial.restrictTotalDegree ((Fin n × Fin n) × Bool) ℂ d).map Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨q, q1, q2⟩ := ev_sub p d hd fun a b => if b.1 = a.1.rev then k.1.val b.2 a.2 else 0
    refine ⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 q1, ?_⟩
    funext x
    refine (q2 (fun a => x.1.val a.1 a.2)).symm.trans ?_
    have : ∀ a : Fin n × Fin n, ∑ b : Fin n × Fin n, (if b.1 = a.1.rev then k.1.val b.2 a.2 else 0) * x.1.val b.1 b.2 =
        (x.1 * k.1).val a.1.rev a.2 := fun a => by
      rw [Fintype.sum_prod_type, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a.1.rev]
      · simp [mul_comm]
      · intro b _ hb; simp [hb]
      · simp
    simp only [this]
  exact Submodule.finiteDimensional_of_le this
def Fp (p : MvPolynomial ((Fin n × Fin n) × Bool) ℂ) (g : Gc n) : ℂ := ev p fun a => g.val a.1.rev a.2
theorem parts_lemma14 (p : MvPolynomial ((Fin n × Fin n) × Bool) ℂ) : SmoothG (Fp p) := by
  have l : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (x : Fin n → Fin n → ℂ) (a : Fin n × Fin n) => x a.1.rev a.2) :=
    contDiff_pi.2 fun a => contDiff_apply_apply ℝ ℂ a.1.rev a.2
  have cd := ContDiff.comp (g := fun y : Fin n × Fin n → ℂ => ev p y) (ev_cd p) l
  exact ⟨_, cd.contDiffOn, fun g => rfl⟩
theorem parts_lemma87 {χ : Fin n → ℂ → ℂ} {f F : Fn n} (q : ∀ a, LocalHarmonicAnalysis.Lr.IsQuasiCharacter₂ (χ a)) (eq : LocalHarmonicAnalysis.Lr.Eqv χ f) (sF : SmoothG F)
    (eK : ∀ k ∈ MaximalCompactGL ℂ n, F k = f k)
    (fin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : MaximalCompactGL ℂ n => fun x : MaximalCompactGL ℂ n => F (x * k)))) : f ∈ PrincipalSeriesSubmodule₂ χ := by
  have hE : LocalHarmonicAnalysis.Lr.Ext ℂ := LocalHarmonicAnalysis.Lr.ext
  obtain ⟨f', a1, a2, -, a4⟩ := (hE n).2.2 χ F q (fun t ht tr k hk => by
    have o : ∀ a, ‖t.val a a‖ = 1 := fun a => by
      have := (hE n).2.1 t 1 tr (one_mem _) a
      rw [mul_one, ← one_mul t, LocalHarmonicAnalysis.Lr.F.dI_mul_of_mem_maximalCompact hE _ ht, LocalHarmonicAnalysis.Lr.F.iwasawaDiag_one_eq_one hE, one_mul] at this; exact this.symm
    rw [eK _ (mul_mem ht hk), eK k hk, eq t k tr]
    congr 1
    simp [cB, o])
  have m := a4 sF fin
  have : f = f' := funext fun g => by
    obtain ⟨b, k, hk, hb, rfl, -⟩ := LocalHarmonicAnalysis.Lr.B.exists_iwasawa_diag_eq_dI g
    rw [eq b k hb, a1 b k hb, a2 k hk, eK k hk]
  rwa [this]
theorem parts_lemma91 {l μ} {f : Fn n} (h : E l μ f) : Lf f ∈ PrincipalSeriesSubmodule₂ (cp l μ n) := by
  obtain ⟨hs, d, p, hd, hp⟩ := h
  refine parts_lemma87 (F := Fp p) (fun a => LocalHarmonicAnalysis.Lr.G.qcC _ _) (eqv_L hs) (parts_lemma14 p) (fun k hk => ?_) (fin_K p d hd)
  rw [Lf, hp _ (mul_mem J_mem hk)]
  simp only [Fp, J_mul]
end CyclicBaseChange.I.PartsPart04
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped Classical ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.PartsPart04
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F ArchimedeanWhittakerTheory.GodementSections
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem bd {χ : Fin n → ℂ → ℂ} {P : Submodule ℂ (G ℂ n → ℂ)} (h : Gd χ P) (q : ∀ i, IsQuasiCharacter₂ (χ i)) {v : G ℂ n → ℂ}
    (v1 : Continuous v) (v2 : Eqv (fun a x => (χ a x)⁻¹) v) {γ : ℝ → G ℂ n} (hγ : Continuous γ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ f : PrincipalSubmoduleCarrier h, ‖LocalHarmonicAnalysis.Lr.pr (fun g => conj (v g)) (vl h f) (γ t)‖ ≤ C * ‖f‖ := by
  have c : Continuous fun p : ℝ × MaximalCompactGL ℂ n => v (p.2 * (γ p.1)⁻¹) := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).exists_bound_of_continuousOn c.continuousOn
  have C0 := (norm_nonneg _).trans (hC (0, 1) ⟨by simp, trivial⟩)
  refine ⟨‖compactToLTwo (1 : C(MaximalCompactGL ℂ n, ℂ))‖ * C, by positivity, fun t ht f => ?_⟩
  let w : C(MaximalCompactGL ℂ n, ℂ) := ⟨_, c.comp (.prodMk_right t)⟩
  have : LocalHarmonicAnalysis.Lr.pr (fun g => conj (v g)) (vl h f) (γ t) = ⟪compactToLTwo 1, compactToLTwo (w * rs h f)⟫_ℂ := by
    have := mv LocalHarmonicAnalysis.Lr.inv (fun i _ => IsQuasiCharacter.ne (q i)) (continuous_of_smooth_on_generalLinear (sm f)) v1 (h.le f.2).2.2 v2 1 (γ t)⁻¹ (γ t)
    simp only [mul_one, mul_inv_cancel] at this
    rw [ContinuousMap.inner_toLp, LocalHarmonicAnalysis.Lr.pr]
    rw [integral_congr_ae (g := fun k : MaximalCompactGL ℂ n => vl h f (k * γ t) * v k) (.of_forall fun k => by
      simp only [starRingEnd_self_apply, mul_comm])]
    refine this.trans (integral_congr_ae (.of_forall fun k => ?_))
    simp only [ContinuousMap.one_apply, map_one, mul_one, ContinuousMap.mul_apply, mul_comm (w k)]; rfl
  rw [this, mul_assoc]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_tL_mul_le _ _).trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ C0).2 fun k => hC (t, k) ⟨ht, trivial⟩) (norm_nonneg _)
theorem link (f h : Fn n) (g : G ℂ n) : CyclicBaseChange.I.pr (SymplecticTransfer.rt g f) h = LocalHarmonicAnalysis.Lr.pr (fun x => conj (Lf h x)) (Lf f) g := by
  rw [CyclicBaseChange.I.pr, LocalHarmonicAnalysis.Lr.pr]
  refine (integral_mul_left_eq_self (fun k : MaximalCompactGL ℂ n => SymplecticTransfer.rt g f k * h k) (⟨J, J_mem⟩ : MaximalCompactGL ℂ n)).symm.trans
    (integral_congr_ae (.of_forall fun k => ?_))
  simp [SymplecticTransfer.rt, Lf, mul_assoc, mul_comm]
theorem chC_neg (k : ℤ) (u : ℂ) {x : ℂ} : chC (-k) (-u) x = (chC k u x)⁻¹ := by
  rw [chC, chC, _root_.zpow_neg, mul_inv, mul_neg, Complex.cpow_neg]
def Lm : Fn n →ₗ[ℂ] Fn n where
  toFun := Lf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem eqv_dual {l : ℕ → ℤ} {μ : ℕ → ℂ} {h : Fn n} (hh : E (-l) (-μ) h) : Eqv (fun a x => (cp l μ n a x)⁻¹) (Lf h) := by
  intro b g hb
  rw [eqv_L hh.1 b g hb]
  congr 1
  simp only [cB]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  exact chC_neg _ _
theorem parts_lemma128 (k : G ℂ n) (f : Fn n) : SymplecticTransfer.rt k (Lf f) = Lf (SymplecticTransfer.rt k f) := funext fun g => by
  simp [SymplecticTransfer.rt, Lf, mul_assoc]
theorem parts_lemma90 (X : Matrix (Fin n) (Fin n) ℂ) (f : Fn n) : lieDerivativeAlong (MonoidHom.id _) X (Lf f) = Lf (lieDerivativeAlong (MonoidHom.id _) X f) := funext fun g => by
  simp [lieDerivativeAlong, Lf, mul_assoc]
theorem stable {l μ} (U : Submodule ℂ (Fn n)) (hU : ∀ f ∈ U, E l μ f ∧ (∀ k ∈ MaximalCompactGL ℂ n, SymplecticTransfer.rt k f ∈ U) ∧ ∀ X, lieDerivativeAlong (MonoidHom.id _) X f ∈ U)
    (h : Fn n) (hh : E (-l) (-μ) h) (ho : ∀ f ∈ U, CyclicBaseChange.I.pr f h = 0) : ∀ f ∈ U, ∀ g, CyclicBaseChange.I.pr (SymplecticTransfer.rt g f) h = 0 := by
  have hg : Gd (cp l μ n) (U.map Lm) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact parts_lemma91 (hU f hf).1
    · rintro _ ⟨f, hf, rfl⟩
      have m := parts_lemma91 (hU f hf).1
      refine ⟨m.1, m.2.1, fun k hk => ⟨_, (hU f hf).2.1 k hk, (parts_lemma128 k f).symm⟩, fun X => ⟨_, (hU f hf).2.2 X, (parts_lemma90 X f).symm⟩⟩
  have q : ∀ a, IsQuasiCharacter₂ (cp l μ n a) := fun a => LocalHarmonicAnalysis.Lr.G.qcC _ _
  have v1 : Continuous (Lf h) := hh.1.1.comp (continuous_const.mul continuous_id)
  have w1 : Continuous fun x => conj (Lf h x) := Complex.continuous_conj.comp v1
  let Q : G ℂ n → Prop := fun g => ∀ f ∈ U, CyclicBaseChange.I.pr (SymplecticTransfer.rt g f) h = 0
  have key : ∀ x g, Q g → Q (g * x) := gl_gen (P := fun x => ∀ g, Q g → Q (g * x)) (fun k hk g H f hf => by
      have := H _ ((hU f hf).2.1 k hk)
      rwa [show SymplecticTransfer.rt g (SymplecticTransfer.rt k f) = SymplecticTransfer.rt (g * k) f from funext fun y => by simp [SymplecticTransfer.rt, mul_assoc]] at this)
    (fun X g H f hf => ?_) fun a b p r g H => by rw [← mul_assoc]; exact r _ (p _ H)
  · intro f hf g
    have := key g 1 (fun f hf => by
      rw [show SymplecticTransfer.rt (1 : G ℂ n) f = f from funext fun y => by simp [SymplecticTransfer.rt]]; exact ho f hf) f hf
    rwa [one_mul] at this
  let u : PrincipalSubmoduleCarrier hg := ⟨Lf f, ⟨f, hf, rfl⟩⟩
  obtain ⟨R, R0, hR⟩ := growth_P hg X u
  obtain ⟨C, C0, hC⟩ := bd hg q v1 (eqv_dual hh) (γ := fun t => g * matrixExpGL X t) (continuous_const.mul (continuous_expG X))
  rw [link]
  have := eq_zero_of_deriv_factorial_bound (f := fun m t => LocalHarmonicAnalysis.Lr.pr (fun x => conj (Lf h x)) (vl hg ((LieAlgebraActionOnModule hg X ^ m) u)) (g * matrixExpGL X t))
    (C := C * ‖u‖) (R := R) (fun m t => ?_) R0 (fun m t ht => ?_) fun m => ?_
  · simp only [pow_zero, Module.End.one_apply] at this
    exact this
  · rw [pow_succ']; exact hasDerivAt_pr_mul_expG w1 (sm _) X g t
  · refine (hC t ht _).trans ?_
    calc _ ≤ C * (‖u‖ * R ^ m * m !) := by gcongr; exact hR m
      _ = _ := by ring
  · simp only [expG_zero, mul_one]
    obtain ⟨f', hf', e⟩ := ((LieAlgebraActionOnModule hg X ^ m) u).2
    rw [show vl hg ((LieAlgebraActionOnModule hg X ^ m) u) = Lf f' from e.symm, ← link]
    exact H _ hf'
end CyclicBaseChange.I.PartsPart04
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc PartsPart04
theorem ana (hK : KP) : Ana := fun n l μ => ⟨fun f hf X g => by
  have a := hasDerivAt_lD_of_smoothG (parts_lemma91 hf).1 X (J * g)
  have e : (fun t : ℝ => f (g * matrixExpGL X t)) = fun t : ℝ => Lf f (J * g * matrixExpGL X t) := funext fun t => by
    simp only [Lf, mul_assoc]
    rw [← mul_assoc J J, J_sq, one_mul]
  rw [e]
  exact a.differentiableAt, fun U hU h hh ho f hf g => stable U hU h hh ho f hf g⟩
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.NRAISp
section core
variable {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X] {ν : Measure X}

theorem split_int (q : X → ι → ℂ) (hq : Measurable q) (u : X → ℝ) (hu : Measurable u) (hi : Integrable u ν)
    (F : (ι → ℂ) → ℂ) (hF : Continuous F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) :
    ∫ y, F y ∂((ν.withDensity fun x => ENNReal.ofReal (u x)).map q) -
      ∫ y, F y ∂((ν.withDensity fun x => ENNReal.ofReal (-u x)).map q) = ∫ x, F (q x) * (u x : ℂ) ∂ν := by
  have hFm : Measurable F := hF.measurable
  have hFq : Measurable fun x => F (q x) := hFm.comp hq
  rw [integral_map hq.aemeasurable hF.aestronglyMeasurable, integral_map hq.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal (by simp),
    integral_withDensity_eq_integral_toReal_smul (show Measurable fun x => -u x from hu.neg).ennreal_ofReal (by simp)]
  have hb : ∀ v : X → ℝ, Measurable v → Integrable v ν → (∀ x, 0 ≤ v x) → Integrable (fun x => v x • F (q x)) ν := by
    intro v hv hvi h0
    refine Integrable.mono' (hvi.mul_const B) (hv.aestronglyMeasurable.smul hFq.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (h0 x)]
    exact mul_le_mul_of_nonneg_left (hB _) (h0 x)
  have h1 := hb (fun x => max (u x) 0) (hu.max measurable_const) hi.pos_part (fun x => le_max_right _ _)
  have h2 := hb (fun x => max (-u x) 0) (hu.neg.max measurable_const) hi.neg_part (fun x => le_max_right _ _)
  have e1 : ∀ x, (ENNReal.ofReal (u x)).toReal = max (u x) 0 := fun x => ENNReal.toReal_ofReal'
  have e2 : ∀ x, (ENNReal.ofReal (-u x)).toReal = max (-u x) 0 := fun x => ENNReal.toReal_ofReal'
  simp only [e1, e2]
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have : max (u x) 0 - max (-u x) 0 = u x := by
    rcases le_total (u x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  show max (u x) 0 • F (q x) - max (-u x) 0 • F (q x) = F (q x) * (u x : ℂ)
  rw [← sub_smul, this, Complex.real_smul, mul_comm]

theorem core (q : X → ι → ℂ) (hq : Measurable q) (u : X → ℝ) (hu : Measurable u) (hi : Integrable u ν)
    (h : ∀ L : StrongDual ℝ (ι → ℂ), ∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * (u x : ℂ) ∂ν = 0)
    (φ : (ι → ℂ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) : ∫ x, φ (q x) * (u x : ℂ) ∂ν = 0 := by
  have h1 : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (u x)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  have h2 : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (-u x)) :=
    isFiniteMeasure_withDensity_ofReal hi.neg.2
  have e : (ν.withDensity fun x => ENNReal.ofReal (u x)).map q = (ν.withDensity fun x => ENNReal.ofReal (-u x)).map q := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_apply, charFunDual_apply, ← sub_eq_zero,
      split_int q hq u hu hi (fun v => Complex.exp ((L v : ℝ) * Complex.I)) (by fun_prop) 1
        (fun y => (Complex.norm_exp_ofReal_mul_I _).le), h L]
  obtain ⟨B, hB⟩ := hφ.bounded_above_of_compact_support hc
  rw [← split_int q hq u hu hi φ hφ B hB, e, sub_self]
end core
section poly
variable {ι : Type} [Fintype ι]
def N2 (y : ι → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2
theorem N2_nonneg (y : ι → ℂ) : 0 ≤ N2 y := Finset.sum_nonneg fun _ _ => by positivity
theorem N2_cont : Continuous (N2 : (ι → ℂ) → ℝ) := by unfold N2; fun_prop
theorem sq_le_N2 (y : ι → ℂ) (i : ι) : ‖y i‖ ^ 2 ≤ N2 y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
theorem norm_sq_le_N2 (y : ι → ℂ) : ‖y‖ ^ 2 ≤ N2 y := by
  have h0 : 0 ≤ √(N2 y) := Real.sqrt_nonneg _
  have : ‖y‖ ≤ √(N2 y) := (pi_norm_le_iff_of_nonneg h0).2 fun i =>
    Real.le_sqrt_of_sq_le (sq_le_N2 y i)
  calc ‖y‖ ^ 2 ≤ √(N2 y) ^ 2 := by gcongr
    _ = N2 y := Real.sq_sqrt (N2_nonneg y)
theorem ev_mul (p r : MvPolynomial (ι × Bool) ℂ) (x : ι → ℂ) : ev (p * r) x = ev p x * ev r x := by simp [ev]
theorem ev_add (p r : MvPolynomial (ι × Bool) ℂ) (x : ι → ℂ) : ev (p + r) x = ev p x + ev r x := by simp [ev]
theorem ev_C (c : ℂ) (x : ι → ℂ) : ev (MvPolynomial.C c : MvPolynomial (ι × Bool) ℂ) x = c := by simp [ev]
theorem ev_pow (p : MvPolynomial (ι × Bool) ℂ) (k : ℕ) (x : ι → ℂ) : ev (p ^ k) x = ev p x ^ k := by simp [ev]
theorem ev_X (a : ι × Bool) (x : ι → ℂ) : ev (MvPolynomial.X a) x = if a.2 then conj (x a.1) else x a.1 := by simp [ev]
theorem ev_sum {α : Type} (s : Finset α) (p : α → MvPolynomial (ι × Bool) ℂ) (x : ι → ℂ) :
    ev (∑ a ∈ s, p a) x = ∑ a ∈ s, ev (p a) x := by simp [ev]
theorem ev_bd (p : MvPolynomial (ι × Bool) ℂ) : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ y, ‖ev p y‖ ≤ C * Real.exp (ε * N2 y) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro ε hε
    refine ⟨‖a‖, fun y => ?_⟩
    rw [ev_C]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hε.le (N2_nonneg y)))
  | add p r hp hr =>
    intro ε hε
    obtain ⟨A, hA⟩ := hp ε hε
    obtain ⟨B, hB⟩ := hr ε hε
    exact ⟨A + B, fun y => by
      rw [ev_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (hA y) (hB y))⟩
  | mul_X p a hp =>
    intro ε hε
    obtain ⟨A, hA⟩ := hp (ε / 2) (by positivity)
    refine ⟨|A| * (1 + 2 / ε), fun y => ?_⟩
    have h1 : ‖ev (MvPolynomial.X a) y‖ = ‖y a.1‖ := by
      rw [ev_X]; split_ifs <;> simp
    have h2 : ‖y a.1‖ ≤ (1 + 2 / ε) * Real.exp (ε / 2 * N2 y) := by
      have e1 : ε / 2 * N2 y + 1 ≤ Real.exp (ε / 2 * N2 y) := Real.add_one_le_exp _
      have e2 : ‖y a.1‖ ≤ 1 + N2 y := by nlinarith [sq_le_N2 y a.1, sq_nonneg (‖y a.1‖ - 1)]
      have e3 : 1 + N2 y ≤ (1 + 2 / ε) * (ε / 2 * N2 y + 1) := by
        have : (1 + 2 / ε) * (ε / 2 * N2 y + 1) = 1 + N2 y + (ε / 2 * N2 y + 2 / ε) := by field_simp; ring
        rw [this]
        have := N2_nonneg y
        have h3 : 0 ≤ ε / 2 * N2 y + 2 / ε := by positivity
        linarith
      exact e2.trans (e3.trans (mul_le_mul_of_nonneg_left e1 (by positivity)))
    rw [ev_mul, norm_mul, h1]
    calc ‖ev p y‖ * ‖y a.1‖ ≤ (|A| * Real.exp (ε / 2 * N2 y)) * ((1 + 2 / ε) * Real.exp (ε / 2 * N2 y)) :=
          mul_le_mul ((hA y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) h2 (norm_nonneg _) (by positivity)
      _ = |A| * (1 + 2 / ε) * Real.exp (ε * N2 y) := by
          rw [show ε * N2 y = ε / 2 * N2 y + ε / 2 * N2 y by ring, Real.exp_add]; ring
theorem lin_poly (L : StrongDual ℝ (ι → ℂ)) : ∃ P : MvPolynomial (ι × Bool) ℂ, ∀ y, ev P y = (L y : ℝ) := by
  classical
  let a : ι → ℂ := fun i => (L (Pi.single i 1) : ℝ)
  let b : ι → ℂ := fun i => (L (Pi.single i Complex.I) : ℝ)
  refine ⟨∑ i, (MvPolynomial.C ((a i - Complex.I * b i) / 2) * MvPolynomial.X (i, false) +
    MvPolynomial.C ((a i + Complex.I * b i) / 2) * MvPolynomial.X (i, true)), fun y => ?_⟩
  have hy : y = ∑ i, ((y i).re • (Pi.single i (1 : ℂ) : ι → ℂ) + (y i).im • (Pi.single i Complex.I : ι → ℂ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, if_true, Complex.real_smul, Complex.ofReal_re, mul_one, ↓reduceIte]
      exact (Complex.re_add_im _).symm
    · intro i _ h; simp [Ne.symm h]
    · simp
  have hL : L y = ∑ i, ((y i).re * L (Pi.single i 1) + (y i).im * L (Pi.single i Complex.I)) := by
    conv_lhs => rw [hy]
    simp [map_sum]
  rw [ev_sum, hL]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ev_add, ev_mul, ev_mul, ev_C, ev_C, ev_X, ev_X]
  simp only [Bool.false_eq_true, if_false, if_true]
  have key : ∀ r s A B : ℂ, (A - Complex.I * B) / 2 * (r + s * Complex.I) + (A + Complex.I * B) / 2 * (r - s * Complex.I) = r * A + s * B := by
    intro r s A B
    linear_combination (-(s * B)) * Complex.I_mul_I
  have e1 : y i = (y i).re + (y i).im * Complex.I := (Complex.re_add_im _).symm
  have e2 : conj (y i) = (y i).re - (y i).im * Complex.I := by
    apply Complex.ext <;> simp
  have := key (y i).re (y i).im (a i) (b i)
  rw [← e1, ← e2] at this
  exact this
end poly
section main
variable {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X] {ν : Measure X}
theorem four (q : X → ι → ℂ) (c : X → ℂ) (hq : Measurable q)
    (hc : ∀ a > (0 : ℝ), Integrable (fun x => c x * (Real.exp (-(a * ∑ i, ‖q x i‖ ^ 2)) : ℝ)) ν)
    (h0 : ∀ Θ, PG1 Θ → ∫ x, Θ (q x) * c x ∂ν = 0) (L : StrongDual ℝ (ι → ℂ)) :
    ∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * (c x * (Real.exp (-(2 * Real.pi * ∑ i, ‖q x i‖ ^ 2)) : ℝ)) ∂ν = 0 := by
  obtain ⟨P, hP⟩ := lin_poly L
  set w : X → ℂ := fun x => c x * (Real.exp (-(2 * Real.pi * ∑ i, ‖q x i‖ ^ 2)) : ℝ) with hw
  have hwi : Integrable w ν := hc _ (by positivity)
  have hLm : Measurable fun x => L (q x) := L.continuous.measurable.comp hq
  have hk : ∀ k : ℕ, ∫ x, (((L (q x) : ℝ) * Complex.I) ^ k / (k.factorial : ℂ)) * w x ∂ν = 0 := by
    intro k
    have := h0 (fun y => ev (MvPolynomial.C (Complex.I ^ k / (k.factorial : ℂ)) * P ^ k) y *
      (Real.exp (-(2 * Real.pi * ∑ i, ‖y i‖ ^ 2)) : ℝ)) ⟨_, fun _ => rfl⟩
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ev_mul, ev_C, ev_pow, hP, hw, mul_pow]
    ring
  have hs := hasSum_integral_of_dominated_convergence (μ := ν)
    (F := fun (k : ℕ) x => (((L (q x) : ℝ) * Complex.I) ^ k / (k.factorial : ℂ)) * w x)
    (f := fun x => Complex.exp ((L (q x) : ℝ) * Complex.I) * w x)
    (fun k x => |L (q x)| ^ k / (k.factorial : ℝ) * ‖w x‖) ?_ ?_ ?_ ?_ ?_
  · simp only [hk] at hs
    exact hs.unique hasSum_zero |>.symm ▸ rfl
  · intro k
    refine AEStronglyMeasurable.mul ?_ hwi.aestronglyMeasurable
    have : Measurable fun x => (((L (q x) : ℝ) * Complex.I) ^ k / (k.factorial : ℂ)) := by
      have := Complex.measurable_ofReal.comp hLm
      exact ((this.mul_const _).pow_const k).div_const _
    exact this.aestronglyMeasurable
  · intro k
    refine ae_of_all _ fun x => ?_
    simp [norm_mul, norm_pow, Complex.norm_real]
  · exact ae_of_all _ fun x => (Real.summable_pow_div_factorial _).mul_right _
  · have e : ∀ x, ∑' k, |L (q x)| ^ k / (k.factorial : ℝ) * ‖w x‖ = Real.exp |L (q x)| * ‖w x‖ := by
      intro x
      rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [e]
    have hi := (hc Real.pi Real.pi_pos).norm.const_mul (Real.exp (‖L‖ ^ 2 / (4 * Real.pi)))
    refine Integrable.mono' hi (((Real.measurable_exp.comp hLm.abs).aestronglyMeasurable).mul hwi.aestronglyMeasurable.norm) (ae_of_all _ fun x => ?_)
    have hN : ‖q x‖ ^ 2 ≤ ∑ i, ‖q x i‖ ^ 2 := norm_sq_le_N2 (q x)
    set S := ∑ i, ‖q x i‖ ^ 2
    have hp := Real.pi_pos
    have hb : |L (q x)| ≤ ‖L‖ ^ 2 / (4 * Real.pi) + Real.pi * S := by
      have h1 : |L (q x)| ≤ ‖L‖ * ‖q x‖ := L.le_opNorm _
      have h2 : ‖L‖ * ‖q x‖ ≤ ‖L‖ ^ 2 / (4 * Real.pi) + Real.pi * ‖q x‖ ^ 2 := by
        have : ‖L‖ ^ 2 / (4 * Real.pi) + Real.pi * ‖q x‖ ^ 2 - ‖L‖ * ‖q x‖ = (‖L‖ - 2 * Real.pi * ‖q x‖) ^ 2 / (4 * Real.pi) := by
          field_simp; ring
        have h3 : 0 ≤ (‖L‖ - 2 * Real.pi * ‖q x‖) ^ 2 / (4 * Real.pi) := by positivity
        linarith
      nlinarith
    have hw2 : ‖w x‖ = ‖c x‖ * Real.exp (-(2 * Real.pi * S)) := by
      simp only [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, S]
    have hw3 : ‖c x * (Real.exp (-(Real.pi * S)) : ℝ)‖ = ‖c x‖ * Real.exp (-(Real.pi * S)) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm, hw2]
    show _ ≤ _ * ‖c x * (Real.exp (-(Real.pi * S)) : ℝ)‖
    rw [hw3]
    calc Real.exp |L (q x)| * (‖c x‖ * Real.exp (-(2 * Real.pi * S)))
        ≤ Real.exp (‖L‖ ^ 2 / (4 * Real.pi) + Real.pi * S) * (‖c x‖ * Real.exp (-(2 * Real.pi * S))) := by
          gcongr
      _ = Real.exp (‖L‖ ^ 2 / (4 * Real.pi)) * (‖c x‖ * Real.exp (-(Real.pi * S))) := by
          rw [Real.exp_add, show -(2 * Real.pi * S) = -(Real.pi * S) + -(Real.pi * S) by ring, Real.exp_add,
            show -(Real.pi * S) = -(Real.pi * S) from rfl]
          have : Real.exp (Real.pi * S) * Real.exp (-(Real.pi * S)) = 1 := by rw [← Real.exp_add]; simp
          linear_combination (Real.exp (‖L‖ ^ 2 / (4 * Real.pi)) * ‖c x‖ * Real.exp (-(Real.pi * S))) * this
  · refine ae_of_all _ fun x => ?_
    have := (NormedSpace.expSeries_div_hasSum_exp ((L (q x) : ℝ) * Complex.I : ℂ)).mul_right (w x)
    rwa [← Complex.exp_eq_exp_ℂ] at this
theorem bdd_int (F : X → ℂ) (B : ℝ) (hF : Measurable F) (hB : ∀ x, ‖F x‖ ≤ B) (u : X → ℂ) (hu : Integrable u ν) :
    Integrable (fun x => F x * u x) ν := by
  refine Integrable.mono' (hu.norm.const_mul B) (hF.aestronglyMeasurable.mul hu.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
end main
theorem parts_lemma111 : PGD := by
  intro ι _ X _ ν q c hq hc h0 Θ hΘ hs
  set w : X → ℂ := fun x => c x * (Real.exp (-(2 * Real.pi * ∑ i, ‖q x i‖ ^ 2)) : ℝ) with hw
  have hwi : Integrable w ν := hc _ (by positivity)
  set w' := hwi.aestronglyMeasurable.mk w with hw'
  have hm : Measurable w' := hwi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : w =ᵐ[ν] w' := hwi.aestronglyMeasurable.ae_eq_mk
  have hwi' : Integrable w' ν := hwi.congr he
  have hu1 : Integrable (fun x => (w' x).re) ν := hwi'.re
  have hu2 : Integrable (fun x => (w' x).im) ν := hwi'.im
  have hu1c : Integrable (fun x => ((w' x).re : ℂ)) ν := hu1.ofReal
  have hu2c : Integrable (fun x => ((w' x).im : ℂ)) ν := hu2.ofReal
  have hE : ∀ L : StrongDual ℝ (ι → ℂ), Measurable fun x => Complex.exp ((L (q x) : ℝ) * Complex.I) := fun L => by
    have := Complex.measurable_ofReal.comp (L.continuous.measurable.comp hq)
    exact Complex.measurable_exp.comp (this.mul_const _)
  have hEb : ∀ (L : StrongDual ℝ (ι → ℂ)) x, ‖Complex.exp ((L (q x) : ℝ) * Complex.I)‖ ≤ 1 := fun L x =>
    (Complex.norm_exp_ofReal_mul_I _).le
  have hs1 : ∀ L : StrongDual ℝ (ι → ℂ), (∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * ((w' x).re : ℂ) ∂ν) +
      Complex.I * ∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * ((w' x).im : ℂ) ∂ν = 0 := by
    intro L
    have h4 := four q c hq hc h0 L
    rw [← integral_const_mul, ← integral_add (bdd_int _ 1 (hE L) (hEb L) _ hu1c)
      ((bdd_int _ 1 (hE L) (hEb L) _ hu2c).const_mul _), ← h4]
    refine integral_congr_ae (he.mono fun x hx => ?_)
    show _ = Complex.exp ((L (q x) : ℝ) * Complex.I) * w x
    rw [hx]
    conv_rhs => rw [← Complex.re_add_im (w' x)]
    ring
  have hconj : ∀ (L : StrongDual ℝ (ι → ℂ)) (u : X → ℝ), conj (∫ x, Complex.exp (((-L) (q x) : ℝ) * Complex.I) * (u x : ℂ) ∂ν) =
      ∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * (u x : ℂ) ∂ν := by
    intro L u
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, _root_.neg_apply]
    push_cast
    congr 2
    ring
  have hAB : ∀ L : StrongDual ℝ (ι → ℂ), (∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * ((w' x).re : ℂ) ∂ν) = 0 ∧
      (∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * ((w' x).im : ℂ) ∂ν) = 0 := by
    intro L
    have e1 := hs1 L
    have e2 := congrArg conj (hs1 (-L))
    rw [map_add, map_mul, Complex.conj_I, hconj L (fun x => (w' x).re), hconj L (fun x => (w' x).im), map_zero] at e2
    set A := ∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * ((w' x).re : ℂ) ∂ν
    set B := ∫ x, Complex.exp ((L (q x) : ℝ) * Complex.I) * ((w' x).im : ℂ) ∂ν
    constructor
    · linear_combination (e1 + e2) / 2
    · have : Complex.I * B = 0 := by linear_combination (e1 - e2) / 2
      simpa using this
  set φ : (ι → ℂ) → ℂ := fun y => Θ y * (Real.exp (2 * Real.pi * N2 y) : ℝ) with hφ
  have hφc : Continuous φ := hΘ.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul N2_cont)))
  have hφs : HasCompactSupport φ := hs.mul_right
  have c1 : ∫ x, φ (q x) * ((w' x).re : ℂ) ∂ν = 0 := core q hq _ (Complex.measurable_re.comp hm) hu1 (fun L => (hAB L).1) φ hφc hφs
  have c2 : ∫ x, φ (q x) * ((w' x).im : ℂ) ∂ν = 0 := core q hq _ (Complex.measurable_im.comp hm) hu2 (fun L => (hAB L).2) φ hφc hφs
  obtain ⟨B, hB⟩ := hφc.bounded_above_of_compact_support hφs
  have hφq : Measurable fun x => φ (q x) := hφc.measurable.comp hq
  have e3 : ∫ x, Θ (q x) * c x ∂ν = (∫ x, φ (q x) * ((w' x).re : ℂ) ∂ν) + Complex.I * ∫ x, φ (q x) * ((w' x).im : ℂ) ∂ν := by
    rw [← integral_const_mul, ← integral_add (bdd_int _ B hφq (fun x => hB _) _ hu1c)
      ((bdd_int _ B hφq (fun x => hB _) _ hu2c).const_mul _)]
    refine integral_congr_ae (he.mono fun x hx => ?_)
    show Θ (q x) * c x = φ (q x) * ((w' x).re : ℂ) + Complex.I * (φ (q x) * ((w' x).im : ℂ))
    have e4 : φ (q x) * w x = Θ (q x) * c x := by
      have : (Real.exp (2 * Real.pi * N2 (q x)) : ℂ) * (Real.exp (-(2 * Real.pi * ∑ i, ‖q x i‖ ^ 2)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp [N2]
      simp only [hφ, hw]
      push_cast at this ⊢
      linear_combination (Θ (q x) * c x) * this
    rw [← e4, hx]
    conv_lhs => rw [← Complex.re_add_im (w' x)]
    ring
  rw [e3, c1, c2]; simp
end CyclicBaseChange.I.NRAISp
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.NRAISp
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open LocalHarmonicAnalysis.MirabolicRankinSelberg (LeadingInclusionMatrix upperLeftEmbedMatrix)
variable {n : ℕ}
abbrev Rm (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℂ := (LeadingInclusionMatrix ℂ (n + 1) n)ᵀ
theorem parts_lemma51 : Rm n * (Rm n)ᵀ = 1 := LocalHarmonicAnalysis.MirabolicRankinSelberg.PtP n.le_succ
theorem parts_lemma50 : (Rm n)ᴴ = (Rm n)ᵀ := by
  ext a b; simp only [conjTranspose_apply, transpose_apply, LeadingInclusionMatrix, of_apply]; split_ifs <;> simp
theorem parts_lemma52 (g : Matrix (Fin n) (Fin n) ℂ) : Rm n * upperLeftEmbedMatrix (n + 1) g = g * Rm n := by
  ext a b
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.leadingInclusionMatrix_transpose_mul_apply n.le_succ, LocalHarmonicAnalysis.MirabolicRankinSelberg.mul_leadingInclusionMatrix_transpose_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  by_cases hb : b.val < n
  · have : (a.castLE n.le_succ).val < n := a.2
    simp [hb]
  · have : (a.castLE n.le_succ) ≠ b := fun e => hb (by rw [← e]; exact a.2)
    simp [hb, one_apply, this]
theorem hy_eq (h : G ℂ n) (g : G ℂ (n + 1)) : hy h 0 g = (h.val * Rm n * g.val : Matrix _ _ ℂ) := by
  unfold hy
  congr 2
  ext a b
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.mul_leadingInclusionMatrix_transpose_apply]
  refine Fin.lastCases ?_ (fun c => ?_) b
  · simp
  · simp [c.2]
theorem frob {a b : ℕ} (y : Matrix (Fin a) (Fin b) ℂ) (k : Matrix (Fin b) (Fin b) ℂ) (hk : kᴴ * k = 1) :
    ∑ i, ∑ j, ‖(y * k) i j‖ ^ 2 = ∑ i, ∑ j, ‖y i j‖ ^ 2 := by
  have e : ∀ z : Matrix (Fin a) (Fin b) ℂ, ((∑ i, ∑ j, ‖z i j‖ ^ 2 : ℝ) : ℂ) = (z * zᴴ).trace := by
    intro z
    simp only [trace, diag_apply, mul_apply, conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have h2 : k * kᴴ = 1 := mul_eq_one_comm.1 hk
  apply Complex.ofReal_injective
  rw [e, e, conjTranspose_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc k, h2, Matrix.one_mul]
theorem K_H {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) : k.valᴴ * k.val = 1 := Loc.mem_unitaryMaximalCompact.1 hk
theorem K_H' {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (K_H hk)
theorem K_inv {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) : (k⁻¹).val = k.valᴴ := by
  have : (k⁻¹).val * k.val = 1 := by rw [← Units.val_mul]; simp
  calc (k⁻¹).val = (k⁻¹).val * (k.val * k.valᴴ) := by rw [K_H' hk, Matrix.mul_one]
    _ = k.valᴴ := by rw [← Matrix.mul_assoc, this, Matrix.one_mul]
theorem em_mul (a b : G ℂ n) : em (a * b) = em a * em b := map_mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ) a b
theorem em_inv (a : G ℂ n) : em a⁻¹ = (em a)⁻¹ := map_inv (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ) a
theorem em_one : em (1 : G ℂ n) = 1 := map_one (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ)
theorem em_val (a : G ℂ n) : (em a).val = upperLeftEmbedMatrix (n + 1) a.val := rfl
theorem embM_H (g : Matrix (Fin n) (Fin n) ℂ) : (upperLeftEmbedMatrix (n + 1) g)ᴴ = upperLeftEmbedMatrix (n + 1) gᴴ := by
  ext a b
  simp only [conjTranspose_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  by_cases h : a.val < n ∧ b.val < n
  · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
  · rw [dif_neg h, dif_neg fun h' => h ⟨h'.2, h'.1⟩, one_apply, one_apply]
    by_cases e : a = b
    · subst e; simp
    · simp [e, Ne.symm e]
theorem em_K {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) : em k ∈ MaximalCompactGL ℂ (n + 1) := by
  refine Loc.mem_unitaryMaximalCompact.2 ?_
  rw [em_val, embM_H, ← K_inv hk, ← em_val, ← em_val, ← Units.val_mul, ← em_mul]
  simp [em_one]
theorem em_cont : Continuous (em : G ℂ n → G ℂ (n + 1)) := by
  refine LocalHarmonicAnalysis.NumberFieldFlath.val_emb.isInducing.continuous_iff.2 ?_
  show Continuous fun g : G ℂ n => upperLeftEmbedMatrix (n + 1) g.val
  unfold upperLeftEmbedMatrix
  exact continuous_const.add ((continuous_const.matrix_mul (Units.continuous_val.sub continuous_const)).matrix_mul continuous_const)
def emK (κ : MaximalCompactGL ℂ n) : MaximalCompactGL ℂ (n + 1) := ⟨em κ.1, em_K κ.2⟩
theorem emK_cont : Continuous (emK : MaximalCompactGL ℂ n → MaximalCompactGL ℂ (n + 1)) :=
  (em_cont.comp continuous_subtype_val).subtype_mk _
theorem emK_mul (a b : MaximalCompactGL ℂ n) : emK (a * b) = emK a * emK b := Subtype.ext (em_mul _ _)
def qq (n : ℕ) (p : MaximalCompactGL ℂ (n + 1) × G ℂ n) : Fin n × Fin (n + 1) → ℂ := fun a => hy p.2 0 p.1.1 a.1 a.2
theorem qq_eq (p : MaximalCompactGL ℂ (n + 1) × G ℂ n) (a) : qq n p a = (p.2.val * Rm n * p.1.1.val) a.1 a.2 := by
  rw [qq, hy_eq]
theorem qq_cont : Continuous (qq n) := by
  refine continuous_pi fun a => ?_
  simp only [qq_eq]
  have h1 : Continuous fun p : MaximalCompactGL ℂ (n + 1) × G ℂ n => p.2.val := Units.continuous_val.comp continuous_snd
  have h2 : Continuous fun p : MaximalCompactGL ℂ (n + 1) × G ℂ n => p.1.1.val :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
  exact ((h1.matrix_mul continuous_const).matrix_mul h2).matrix_elem _ _
theorem qq_inv (κ : MaximalCompactGL ℂ n) (k : MaximalCompactGL ℂ (n + 1)) (x : G ℂ n) : qq n (emK κ * k, x * κ.1⁻¹) = qq n (k, x) := by
  funext a
  rw [qq_eq, qq_eq]
  show ((x * κ.1⁻¹).val * Rm n * (em κ.1 * k.1).val) a.1 a.2 = _
  have : (x * κ.1⁻¹).val * Rm n * (em κ.1 * k.1).val = x.val * Rm n * k.1.val := by
    rw [Units.val_mul, Units.val_mul, em_val, Matrix.mul_assoc _ (Rm n), ← Matrix.mul_assoc (Rm n), parts_lemma52]
    have hk : (κ.1⁻¹).val * κ.1.val = 1 := by rw [← Units.val_mul]; simp
    calc _ = x.val * ((κ.1⁻¹).val * κ.1.val) * Rm n * k.1.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk, Matrix.mul_one]
  rw [this]
theorem fib_tendsto (C : MaximalCompactGL ℂ (n + 1) × G ℂ n → ℂ) (hC : Continuous C)
    (h1 : ∀ (κ : MaximalCompactGL ℂ n) k x, C (emK κ * k, x * κ.1⁻¹) = C (k, x))
    (h2 : ∀ w : MaximalCompactGL ℂ (n + 1), Rm n * w.1.val = Rm n → ∀ k x, C (w * k, x) = C (k, x)) (k₀ : MaximalCompactGL ℂ (n + 1)) :
    Tendsto C (comap (qq n) (𝓝 (qq n (k₀, 1)))) (𝓝 (C (k₀, 1))) := by
  rw [tendsto_iff_ultrafilter]
  intro F hF
  have hq : Tendsto (qq n) F (𝓝 (qq n (k₀, 1))) := tendsto_iff_comap.2 hF
  set ki := (F.map Prod.fst).lim with hki
  have hk : Tendsto (Prod.fst : MaximalCompactGL ℂ (n + 1) × G ℂ n → MaximalCompactGL ℂ (n + 1)) F (𝓝 ki) := (F.map Prod.fst).le_nhds_lim
  have cv : Continuous fun k : MaximalCompactGL ℂ (n + 1) => k.1.val := Units.continuous_val.comp continuous_subtype_val
  have hkH : Tendsto (fun p : MaximalCompactGL ℂ (n + 1) × G ℂ n => p.1.1.valᴴ) F (𝓝 ki.1.valᴴ) :=
    (cv.matrix_conjTranspose.tendsto ki).comp hk
  have hY : Tendsto (fun p : MaximalCompactGL ℂ (n + 1) × G ℂ n => p.2.val * Rm n * p.1.1.val) F (𝓝 (Rm n * k₀.1.val)) := by
    have cf : Continuous fun y : Fin n × Fin (n + 1) → ℂ => (of fun i j => y (i, j) : Matrix _ _ ℂ) :=
      continuous_matrix fun i j => continuous_apply _
    have h3 : Tendsto (fun p => (of fun i j => qq n p (i, j) : Matrix _ _ ℂ)) F (𝓝 (of fun i j => qq n (k₀, 1) (i, j))) :=
      (cf.tendsto _).comp hq
    have e1 : ∀ p, (of fun i j => qq n p (i, j) : Matrix _ _ ℂ) = p.2.val * Rm n * p.1.1.val := fun p => by
      ext i j; rw [of_apply, qq_eq]
    simp only [e1] at h3
    simpa using h3
  set M := Rm n * k₀.1.val * ki.1.valᴴ with hMd
  have hM : Tendsto (fun p : MaximalCompactGL ℂ (n + 1) × G ℂ n => p.2.val * Rm n) F (𝓝 M) := by
    have cm : Continuous fun z : Matrix (Fin n) (Fin (n + 1)) ℂ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => z.1 * z.2 :=
      continuous_fst.matrix_mul continuous_snd
    refine ((cm.tendsto _).comp (hY.prodMk_nhds hkH)).congr fun p => ?_
    show p.2.val * Rm n * p.1.1.val * p.1.1.valᴴ = p.2.val * Rm n
    rw [Matrix.mul_assoc, K_H' p.1.2, Matrix.mul_one]
  set m := M * (Rm n)ᵀ with hmd
  have hx : Tendsto (fun p : MaximalCompactGL ℂ (n + 1) × G ℂ n => p.2.val) F (𝓝 m) := by
    have cm : Continuous fun z : Matrix (Fin n) (Fin (n + 1)) ℂ => z * (Rm n)ᵀ := continuous_id.matrix_mul continuous_const
    refine ((cm.tendsto _).comp hM).congr fun p => ?_
    show p.2.val * Rm n * (Rm n)ᵀ = p.2.val
    rw [Matrix.mul_assoc, parts_lemma51, Matrix.mul_one]
  have hMm : M = m * Rm n := by
    have cm : Continuous fun z : Matrix (Fin n) (Fin n) ℂ => z * Rm n := continuous_id.matrix_mul continuous_const
    exact tendsto_nhds_unique hM ((cm.tendsto _).comp hx)
  have hMM : M * Mᴴ = 1 := by
    rw [hMd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, parts_lemma50]
    calc _ = Rm n * k₀.1.val * (ki.1.valᴴ * ki.1.val) * (k₀.1.valᴴ * (Rm n)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Rm n * (k₀.1.val * k₀.1.valᴴ) * (Rm n)ᵀ := by rw [K_H ki.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [K_H' k₀.2, Matrix.mul_one, parts_lemma51]
  have hun : m * mᴴ = 1 := by
    rw [hMm, conjTranspose_mul, parts_lemma50] at hMM
    calc m * mᴴ = m * (Rm n * (Rm n)ᵀ) * mᴴ := by rw [parts_lemma51, Matrix.mul_one]
      _ = 1 := by rw [← hMM]; simp only [Matrix.mul_assoc]
  have hun' : mᴴ * m = 1 := mul_eq_one_comm.1 hun
  let κ : G ℂ n := ⟨m, mᴴ, hun, hun'⟩
  have hκ : κ ∈ MaximalCompactGL ℂ n := Loc.mem_unitaryMaximalCompact.2 hun'
  have hxG : Tendsto (Prod.snd : MaximalCompactGL ℂ (n + 1) × G ℂ n → G ℂ n) F (𝓝 κ) := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.tendsto_nhds_iff.2 hx
  let κ' : MaximalCompactGL ℂ n := ⟨κ, hκ⟩
  let w : MaximalCompactGL ℂ (n + 1) := (emK κ')⁻¹ * (k₀ * ki⁻¹)
  have hw : Rm n * w.1.val = Rm n := by
    have e1 : w.1.val = (em κ⁻¹).val * (k₀.1.val * ki.1.valᴴ) := by
      rw [em_inv, ← K_inv ki.2]; rfl
    rw [e1, em_val, ← Matrix.mul_assoc, parts_lemma52, Matrix.mul_assoc, ← Matrix.mul_assoc (Rm n), ← hMd, hMm, ← Matrix.mul_assoc]
    have : (κ⁻¹).val * m = 1 := hun'
    rw [this, Matrix.one_mul]
  have e : k₀ = emK κ' * (w * ki) := by simp [w, mul_assoc]
  have e2 : C (k₀, 1) = C (ki, κ) := by
    calc C (k₀, 1) = C (emK κ' * (w * ki), κ * κ'.1⁻¹) := by rw [← e]; simp [κ']
      _ = C (w * ki, κ) := h1 κ' _ _
      _ = C (ki, κ) := h2 w hw _ _
  rw [e2]
  exact (hC.tendsto (ki, κ)).comp (hk.prodMk_nhds hxG)
theorem bump {A : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] (ν : Measure A) [ν.IsOpenPosMeasure]
    {ι : Type} [Fintype ι] (q : A → ι → ℂ) (hq : Continuous q) (C : A → ℂ) (hC : Continuous C)
    (hint : ∀ Θ : (ι → ℂ) → ℂ, Continuous Θ → HasCompactSupport Θ → Integrable (fun a => Θ (q a) * C a) ν)
    (h0 : ∀ Θ : (ι → ℂ) → ℂ, Continuous Θ → HasCompactSupport Θ → ∫ a, Θ (q a) * C a ∂ν = 0) (a₀ : A)
    (ht : Tendsto C (comap q (𝓝 (q a₀))) (𝓝 (C a₀))) : C a₀ = 0 := by
  by_contra hne
  set C₀ := C a₀ with hC₀
  let D : A → ℝ := fun a => (conj C₀ * C a).re
  have cD : Continuous fun z : ℂ => (conj C₀ * z).re := Complex.continuous_re.comp (continuous_const.mul continuous_id)
  have hD : Continuous D := cD.comp hC
  have hD0 : 0 < D a₀ := by
    have : D a₀ = ‖C₀‖ ^ 2 := by
      simp only [D, ← hC₀, Complex.conj_mul']
      norm_cast
    rw [this]
    have := norm_pos_iff.2 hne
    positivity
  have htD : Tendsto D (comap q (𝓝 (q a₀))) (𝓝 (D a₀)) := (cD.tendsto _).comp ht
  have hev := htD.eventually (lt_mem_nhds hD0)
  rw [eventually_comap] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let T : (ι → ℂ) → ℝ := fun y => max 0 (r - dist y (q a₀))
  have hT : Continuous T := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  let Θ : (ι → ℂ) → ℂ := fun y => (T y : ℂ)
  have hΘ : Continuous Θ := Complex.continuous_ofReal.comp hT
  have hs : HasCompactSupport Θ := HasCompactSupport.intro (isCompact_closedBall (q a₀) r) fun y hy => by
    have : r - dist y (q a₀) ≤ 0 := by
      have : r < dist y (q a₀) := by simpa [Metric.mem_closedBall] using hy
      linarith
    simp [Θ, T, max_eq_left this]
  have hi := hint Θ hΘ hs
  have hz := h0 Θ hΘ hs
  let g : A → ℝ := fun a => T (q a) * D a
  have hg0 : ∀ a, 0 ≤ g a := fun a => by
    by_cases h : dist (q a) (q a₀) < r
    · exact mul_nonneg (le_max_left _ _) (hball h a rfl).le
    · have : r - dist (q a) (q a₀) ≤ 0 := by linarith [not_lt.1 h]
      simp [g, T, max_eq_left this]
  have hge : ∀ a, g a = (conj C₀ * (Θ (q a) * C a)).re := fun a => by
    simp only [g, D, Θ]
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hi2 := hi.const_mul (conj C₀)
  have hgi : Integrable g ν := hi2.re.congr (ae_of_all _ fun a => (hge a).symm)
  have hgz : ∫ a, g a ∂ν = 0 := by
    have h1 : ∫ a, g a ∂ν = Complex.reCLM (∫ a, conj C₀ * (Θ (q a) * C a) ∂ν) := by
      rw [← ContinuousLinearMap.integral_comp_comm _ hi2]
      exact integral_congr_ae (ae_of_all _ hge)
    rw [h1, integral_const_mul, hz]; simp
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).1 hgz
  have hgc : Continuous g := (hT.comp hq).mul hD
  have hg : g = 0 := (Continuous.ae_eq_iff_eq ν hgc continuous_const).1 hae
  have : g a₀ = r * D a₀ := by simp [g, T, hr.le]
  have h3 := congrFun hg a₀
  rw [this] at h3
  have := mul_pos hr hD0
  simp only [Pi.zero_apply] at h3
  linarith
end CyclicBaseChange.I.NRAISp
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.NRAISp
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open AutomorphicRepresentationsGL.Loc (complexCharHom chC_mul contDiffOn_complexCharHom)
variable {n m : ℕ}
instance sc3 : SecondCountableTopology (G ℂ n) := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.secondCountableTopology
instance hp3 : IsProbabilityMeasure (hm (MaximalCompactGL ℂ n)) := isProbabilityMeasure_hm _
instance hh3 : (hm (MaximalCompactGL ℂ n)).IsHaarMeasure := hm_isHaarMeasure _
instance sf3 : SFinite (μG ℂ n) := by
  have : SigmaFinite (μG ℂ n) := Measure.IsHaarMeasure.sigmaFinite _
  infer_instance
theorem parts_lemma86 (k : MaximalCompactGL ℂ n) : Measure.map (· * k) (hm (MaximalCompactGL ℂ n)) = hm (MaximalCompactGL ℂ n) := by
  have : IsProbabilityMeasure (Measure.map (· * k) (hm (MaximalCompactGL ℂ n))) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
theorem int_right (F : MaximalCompactGL ℂ n → ℂ) (hF : Continuous F) (k : MaximalCompactGL ℂ n) : ∫ κ, F (κ * k) ∂hm _ = ∫ κ, F κ ∂hm _ := by
  conv_rhs => rw [← parts_lemma86 k]
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
theorem dt_mul (a b : G ℂ m) : dt (a * b) = dt a * dt b := by simp [dt, Units.val_mul, det_mul]
theorem chC_mul' (k u) (x y : ℂ) : chC k u (x * y) = chC k u x * chC k u y := map_mul (complexCharHom k u) x y
theorem chC_one (k u) : chC k u 1 = 1 := map_one (complexCharHom k u)
theorem chC_cancel (k u) {x : ℂ} (h : x ≠ 0) : chC k u x * chC (-k) (-u) x = 1 := by
  rw [chC_mul _ _ _ _ h, add_neg_cancel, add_neg_cancel]; simp [chC]
theorem parts_lemma61 (k u) : Continuous fun g : G ℂ m => chC k u (dt g) :=
  ((contDiffOn_complexCharHom k u).continuousOn (s := {x | x ≠ 0})).comp_continuous (Continuous.matrix_det Units.continuous_val) fun g => g.det_ne_zero
theorem ab_cont' (s : ℂ) : Continuous fun g : G ℂ m => ab (dt g) s :=
  (Complex.continuous_ofReal.comp (Continuous.matrix_det Units.continuous_val).norm).cpow continuous_const fun g : G ℂ m =>
    Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 g.det_ne_zero)
theorem ab_K {k : G ℂ m} (hk : k ∈ MaximalCompactGL ℂ m) (s : ℂ) : ab (dt k) s = 1 := by
  simp [ab, dt, ArchimedeanWhittakerTheory.Jac.K_det hk]
abbrev AA (n : ℕ) := MaximalCompactGL ℂ (n + 1) × G ℂ n
abbrev nu (n : ℕ) : Measure (AA n) := (hm (MaximalCompactGL ℂ (n + 1))).prod (μG ℂ n)
def cc (l0 : ℤ) (μ0 : ℂ) (f : Fn n) (h : Fn (n + 1)) (p : AA n) : ℂ :=
  chC l0 μ0 (dt p.1.1) * (f p.2⁻¹ * (chC l0 μ0 (dt p.2) * ab (dt p.2) ((n + 1) / 2))) * h p.1.1
def Ta (κ : MaximalCompactGL ℂ n) (p : AA n) : AA n := (emK κ * p.1, p.2 * κ.1⁻¹)
def Cb (l0 : ℤ) (μ0 : ℂ) (f : Fn n) (h : Fn (n + 1)) (p : AA n) : ℂ := ∫ κ, cc l0 μ0 f h (Ta κ p) ∂hm _
section
variable {l0 : ℤ} {μ0 : ℂ} {f : Fn n} {h : Fn (n + 1)}
theorem cc_cont (hf : Continuous f) (hh : Continuous h) : Continuous (cc l0 μ0 f h) := by
  have a1 : Continuous fun p : AA n => p.1.1 := continuous_subtype_val.comp continuous_fst
  have a2 : Continuous fun p : AA n => p.2 := continuous_snd
  exact (((parts_lemma61 l0 μ0).comp a1).mul ((hf.comp a2.inv).mul (((parts_lemma61 l0 μ0).comp a2).mul
    ((ab_cont' _).comp a2)))).mul (hh.comp a1)
theorem parts_lemma54 : Continuous fun z : MaximalCompactGL ℂ n × AA n => Ta z.1 z.2 := by
  unfold Ta
  have a1 : Continuous fun z : MaximalCompactGL ℂ n × AA n => z.1 := continuous_fst
  have a2 : Continuous fun z : MaximalCompactGL ℂ n × AA n => z.2.1 := continuous_fst.comp continuous_snd
  have a3 : Continuous fun z : MaximalCompactGL ℂ n × AA n => z.2.2 := continuous_snd.comp continuous_snd
  exact ((emK_cont.comp a1).mul a2).prodMk (a3.mul (continuous_subtype_val.comp a1).inv)
theorem parts_lemma10 (hf : Continuous f) (hh : Continuous h) : Continuous (Cb l0 μ0 f h) := by
  have : Continuous (Function.uncurry fun (p : AA n) (κ : MaximalCompactGL ℂ n) => cc l0 μ0 f h (Ta κ p)) :=
    (cc_cont hf hh).comp (Continuous.comp (g := fun z : MaximalCompactGL ℂ n × AA n => Ta z.1 z.2) (f := fun z : AA n × MaximalCompactGL ℂ n => (z.2, z.1)) parts_lemma54 continuous_swap)
  have h2 := continuous_parametric_integral_of_continuous (μ := hm (MaximalCompactGL ℂ n)) this (isCompact_univ)
  simp only [Measure.restrict_univ] at h2
  exact h2
theorem parts_lemma11 (hf : Continuous f) (hh : Continuous h) (κ₀ : MaximalCompactGL ℂ n) (k : MaximalCompactGL ℂ (n + 1)) (x : G ℂ n) :
    Cb l0 μ0 f h (emK κ₀ * k, x * κ₀.1⁻¹) = Cb l0 μ0 f h (k, x) := by
  unfold Cb
  have c1 : Continuous fun κ : MaximalCompactGL ℂ n => cc l0 μ0 f h (Ta κ (k, x)) :=
    (cc_cont hf hh).comp (Continuous.comp (g := fun z : MaximalCompactGL ℂ n × AA n => Ta z.1 z.2) (f := fun κ : MaximalCompactGL ℂ n => (κ, ((k, x) : AA n))) parts_lemma54 (continuous_id.prodMk continuous_const))
  rw [← int_right _ c1 κ₀]
  refine integral_congr_ae (ae_of_all _ fun κ => ?_)
  show cc l0 μ0 f h (Ta κ _) = cc l0 μ0 f h (Ta (κ * κ₀) _)
  simp only [Ta, emK_mul, mul_assoc, Subgroup.coe_mul, _root_.mul_inv_rev]
theorem cc_D (hθ : ∀ w : MaximalCompactGL ℂ (n + 1), Rm n * w.1.val = Rm n → ∀ g, h (w.1 * g) = chC (-l0) (-μ0) (dt w.1) * h g)
    (w : MaximalCompactGL ℂ (n + 1)) (hw : Rm n * w.1.val = Rm n) (k : MaximalCompactGL ℂ (n + 1)) (x : G ℂ n) :
    cc l0 μ0 f h (w * k, x) = cc l0 μ0 f h (k, x) := by
  simp only [cc, Subgroup.coe_mul]
  rw [dt_mul, chC_mul', hθ w hw]
  have := chC_cancel l0 μ0 (x := dt w.1) (w.1.det_ne_zero)
  linear_combination (chC l0 μ0 (dt k.1) * (f x⁻¹ * (chC l0 μ0 (dt x) * ab (dt x) ((n + 1) / 2))) * h k.1) * this
theorem parts_lemma9 (hθ : ∀ w : MaximalCompactGL ℂ (n + 1), Rm n * w.1.val = Rm n → ∀ g, h (w.1 * g) = chC (-l0) (-μ0) (dt w.1) * h g)
    (w : MaximalCompactGL ℂ (n + 1)) (hw : Rm n * w.1.val = Rm n) (k : MaximalCompactGL ℂ (n + 1)) (x : G ℂ n) :
    Cb l0 μ0 f h (w * k, x) = Cb l0 μ0 f h (k, x) := by
  unfold Cb
  refine integral_congr_ae (ae_of_all _ fun κ => ?_)
  show cc l0 μ0 f h (Ta κ _) = cc l0 μ0 f h (Ta κ _)
  have hw' : Rm n * (emK κ * w * (emK κ)⁻¹).1.val = Rm n := by
    have e1 : (emK κ * w * (emK κ)⁻¹).1.val = (em κ.1).val * (w.1.val * (em κ.1⁻¹).val) := by
      rw [em_inv]; simp [emK, Units.val_mul, Matrix.mul_assoc]
    rw [e1, em_val, ← Matrix.mul_assoc, parts_lemma52, Matrix.mul_assoc, ← Matrix.mul_assoc (Rm n), hw, em_val, parts_lemma52,
      ← Matrix.mul_assoc, ← Units.val_mul]
    simp
  have := cc_D (f := f) hθ _ hw' (emK κ * k) (x * κ.1⁻¹)
  simp only [Ta]
  rw [← this]
  congr 2
  simp [mul_assoc]
end
end CyclicBaseChange.I.NRAISp
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.NRAISp
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
variable {n m : ℕ}
theorem avg (hR : (μG ℂ n).IsMulRightInvariant) (Ψ c : AA n → ℂ) (hc : Continuous c) (hΨ : ∀ κ p, Ψ (Ta κ p) = Ψ p)
    (hi : Integrable (fun a => Ψ a * c a) (nu n)) :
    Integrable (fun a => Ψ a * ∫ κ, c (Ta κ a) ∂hm _) (nu n) ∧
      ∫ a, Ψ a * (∫ κ, c (Ta κ a) ∂hm _) ∂nu n = ∫ a, Ψ a * c a ∂nu n := by
  let Tm : MaximalCompactGL ℂ n × AA n → MaximalCompactGL ℂ n × AA n := fun z => (z.1, Ta z.1 z.2)
  have hTc : Continuous fun z : MaximalCompactGL ℂ n × AA n => Ta z.1 z.2 := parts_lemma54
  have mp : ∀ κ : MaximalCompactGL ℂ n, MeasurePreserving (Ta κ) (nu n) (nu n) := fun κ =>
    (measurePreserving_mul_left (hm (MaximalCompactGL ℂ (n + 1))) (emK κ)).prod (measurePreserving_mul_right (μG ℂ n) κ.1⁻¹)
  have hT : MeasurePreserving Tm ((hm (MaximalCompactGL ℂ n)).prod (nu n)) ((hm (MaximalCompactGL ℂ n)).prod (nu n)) :=
    (MeasurePreserving.id _).skew_product (g := fun κ a => Ta κ a) hTc.measurable (ae_of_all _ fun κ => (mp κ).map_eq)
  let G2 : MaximalCompactGL ℂ n × AA n → ℂ := fun z => Ψ z.2 * c z.2
  have i1 : Integrable G2 ((hm (MaximalCompactGL ℂ n)).prod (nu n)) := hi.comp_snd _
  have i2 : Integrable (G2 ∘ Tm) ((hm (MaximalCompactGL ℂ n)).prod (nu n)) := hT.integrable_comp_of_integrable i1
  have e2 : ∀ z, (G2 ∘ Tm) z = Ψ z.2 * c (Ta z.1 z.2) := fun z => by simp [G2, Tm, hΨ]
  have e3 : ∀ a, Ψ a * ∫ κ, c (Ta κ a) ∂hm _ = ∫ κ, (G2 ∘ Tm) (κ, a) ∂hm _ := fun a => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun κ => (e2 (κ, a)).symm)
  constructor
  · simp only [e3]
    exact i2.swap.integral_prod_left
  · simp only [e3]
    have e5 : ∫ z, (G2 ∘ Tm) z ∂((hm (MaximalCompactGL ℂ n)).prod (nu n)) = ∫ z, G2 z ∂((hm (MaximalCompactGL ℂ n)).prod (nu n)) := by
      conv_rhs => rw [← hT.map_eq]
      exact (integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact i1.aestronglyMeasurable)).symm
    rw [integral_integral_swap (f := fun a κ => (G2 ∘ Tm) (κ, a)) i2.swap, ← integral_prod _ i2, e5, integral_prod _ i1]
    simp [G2]
section
variable {l0 : ℤ} {μ0 : ℂ} {f : Fn n} {h : Fn (n + 1)}
theorem sum_qq (p : AA n) : ∑ i, ‖qq n p i‖ ^ 2 = ∑ i, ∑ j, ‖hy p.2 0 (1 : G ℂ (n + 1)) i j‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [qq, hy_eq, Units.val_one, Matrix.mul_one]
  exact frob _ _ (K_H p.1.2)
theorem int_gauss (hf : Continuous f) (hh : Continuous h)
    (hg : ∀ a > (0 : ℝ), Integrable (fun x : G ℂ n => (Real.exp (-(a * ∑ i, ∑ j, ‖hy x 0 (1 : G ℂ (n + 1)) i j‖ ^ 2)) : ℂ) *
      f x⁻¹ * (chC l0 μ0 (dt x) * ab (dt x) ((n + 1) / 2))) (μG ℂ n)) (a : ℝ) (ha : 0 < a) :
    Integrable (fun p => cc l0 μ0 f h p * (Real.exp (-(a * ∑ i, ‖qq n p i‖ ^ 2)) : ℝ)) (nu n) := by
  have c1 : Continuous fun k : MaximalCompactGL ℂ (n + 1) => chC l0 μ0 (dt k.1) * h k.1 :=
    ((parts_lemma61 l0 μ0).comp continuous_subtype_val).mul (hh.comp continuous_subtype_val)
  have i1 : Integrable (fun k : MaximalCompactGL ℂ (n + 1) => chC l0 μ0 (dt k.1) * h k.1) (hm _) :=
    c1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (i1.mul_prod (hg a ha)).congr (ae_of_all _ fun p => ?_)
  simp only [cc, sum_qq]
  ring
theorem int_theta (hf : Continuous f) (hh : Continuous h)
    (hg : ∀ a > (0 : ℝ), Integrable (fun p => cc l0 μ0 f h p * (Real.exp (-(a * ∑ i, ‖qq n p i‖ ^ 2)) : ℝ)) (nu n))
    (Θ : (Fin n × Fin (n + 1) → ℂ) → ℂ) (hΘ : PG1 Θ) (hc : Continuous Θ) :
    Integrable (fun p => Θ (qq n p) * cc l0 μ0 f h p) (nu n) := by
  obtain ⟨P, hP⟩ := hΘ
  obtain ⟨C, hC⟩ := ev_bd P Real.pi Real.pi_pos
  refine Integrable.mono' ((hg _ Real.pi_pos).norm.const_mul C)
    ((hc.comp qq_cont).mul (cc_cont hf hh)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have e : ‖Θ (qq n p)‖ ≤ C * Real.exp (-(Real.pi * ∑ i, ‖qq n p i‖ ^ 2)) := by
    rw [hP, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := hC (qq n p)
    simp only [N2] at h1
    set S := ∑ i, ‖qq n p i‖ ^ 2
    calc _ ≤ C * Real.exp (Real.pi * S) * Real.exp (-(2 * Real.pi * S)) := by gcongr
      _ = C * Real.exp (-(Real.pi * S)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ C * Real.exp (-(Real.pi * ∑ i, ‖qq n p i‖ ^ 2)) * ‖cc l0 μ0 f h p‖ := by gcongr
    _ = _ := by ring
theorem pr_eq (hi : ∀ Θ : (Fin n × Fin (n + 1) → ℂ) → ℂ, PG1 Θ → Integrable (fun p => Θ (qq n p) * cc l0 μ0 f h p) (nu n))
    (Θ : (Fin n × Fin (n + 1) → ℂ) → ℂ) (hΘ : PG1 Θ) :
    pr (GodementSection (chC l0 μ0) f fun x : Fin n → Fin (n + 1) → ℂ => Θ fun a => x a.1 a.2) h =
      ∫ p, Θ (qq n p) * cc l0 μ0 f h p ∂nu n := by
  rw [integral_prod _ (hi Θ hΘ)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  show GodementSection _ f _ k.1 * h k.1 = _
  simp only [GodementSection, ab_K k.2, mul_one, cc, qq]
  rw [mul_right_comm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have : qq n (k, x) = fun a => hy x 0 k.1 a.1 a.2 := rfl
  simp only [this]
  ring
theorem van (hR : (μG ℂ n).IsMulRightInvariant) (hP : PGF) (hf : Continuous f) (hh : Continuous h)
    (hθ : ∀ w : MaximalCompactGL ℂ (n + 1), Rm n * w.1.val = Rm n → ∀ g, h (w.1 * g) = chC (-l0) (-μ0) (dt w.1) * h g)
    (hg : ∀ a > (0 : ℝ), Integrable (fun x : G ℂ n => (Real.exp (-(a * ∑ i, ∑ j, ‖hy x 0 (1 : G ℂ (n + 1)) i j‖ ^ 2)) : ℂ) *
      f x⁻¹ * (chC l0 μ0 (dt x) * ab (dt x) ((n + 1) / 2))) (μG ℂ n))
    (hz : ∀ Φ, PG Φ → pr (GodementSection (chC l0 μ0) f Φ) h = 0) (k₀ : MaximalCompactGL ℂ (n + 1)) :
    ∫ κ : MaximalCompactGL ℂ n, f κ.1 * h (em κ.1 * k₀.1) ∂hm _ = 0 := by
  have hg' := int_gauss (l0 := l0) (μ0 := μ0) hf hh hg
  have hi : ∀ Θ : (Fin n × Fin (n + 1) → ℂ) → ℂ, PG1 Θ → Integrable (fun p => Θ (qq n p) * cc l0 μ0 f h p) (nu n) := fun Θ hΘ => by
    obtain ⟨T, hT⟩ := hP.1 _ Θ hΘ
    exact int_theta hf hh hg' Θ hΘ (hT ▸ T.continuous)
  have h0 : ∀ Θ : (Fin n × Fin (n + 1) → ℂ) → ℂ, PG1 Θ → ∫ p, Θ (qq n p) * cc l0 μ0 f h p ∂nu n = 0 := fun Θ hΘ => by
    rw [← pr_eq hi Θ hΘ]
    exact hz _ ⟨Θ, hΘ, fun _ => rfl⟩
  have h1 := parts_lemma111 (Fin n × Fin (n + 1)) (AA n) (nu n) (qq n) (cc l0 μ0 f h) qq_cont.measurable hg' h0
  have hcc := cc_cont (l0 := l0) (μ0 := μ0) hf hh
  have hint : ∀ Θ : (Fin n × Fin (n + 1) → ℂ) → ℂ, Continuous Θ → HasCompactSupport Θ →
      Integrable (fun a => Θ (qq n a) * cc l0 μ0 f h a) (nu n) := fun Θ hc hs => by
    let ψ : (Fin n × Fin (n + 1) → ℂ) → ℂ := fun y => Θ y * (Real.exp (N2 y) : ℝ)
    have hψc : Continuous ψ := hc.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp N2_cont))
    have hψs : HasCompactSupport ψ := hs.mul_right
    obtain ⟨B, hB⟩ := hψc.bounded_above_of_compact_support hψs
    refine (bdd_int (fun p => ψ (qq n p)) B (hψc.comp qq_cont).measurable (fun x => hB _) _ (hg' 1 one_pos)).congr
      (ae_of_all _ fun p => ?_)
    have e : (Real.exp (N2 (qq n p)) : ℂ) * (Real.exp (-(1 * ∑ i, ‖qq n p i‖ ^ 2)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp [N2]
    show ψ (qq n p) * (cc l0 μ0 f h p * (Real.exp (-(1 * ∑ i, ‖qq n p i‖ ^ 2)) : ℝ)) = Θ (qq n p) * cc l0 μ0 f h p
    simp only [ψ]
    linear_combination (Θ (qq n p) * cc l0 μ0 f h p) * e
  have A := fun (Θ : (Fin n × Fin (n + 1) → ℂ) → ℂ) (hc : Continuous Θ) (hs : HasCompactSupport Θ) =>
    avg hR (fun a => Θ (qq n a)) (cc l0 μ0 f h) hcc (fun κ p => by
      show Θ (qq n (emK κ * p.1, p.2 * κ.1⁻¹)) = Θ (qq n p)
      rw [qq_inv]) (hint Θ hc hs)
  have h3 : Cb l0 μ0 f h (k₀, 1) = 0 := bump (nu n) (qq n) qq_cont (Cb l0 μ0 f h) (parts_lemma10 hf hh)
    (fun Θ c s => (A Θ c s).1) (fun Θ c s => ((A Θ c s).2).trans (h1 Θ c s)) (k₀, 1)
    (fib_tendsto _ (parts_lemma10 hf hh) (parts_lemma11 hf hh) (parts_lemma9 (f := f) hθ) k₀)
  have e : ∀ κ : MaximalCompactGL ℂ n, cc l0 μ0 f h (Ta κ (k₀, 1)) = chC l0 μ0 (dt k₀.1) * (f κ.1 * h (em κ.1 * k₀.1)) := by
    intro κ
    have d1 : dt (em κ.1) = dt κ.1 := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det _ _
    have d2 : chC l0 μ0 (dt κ.1) * chC l0 μ0 (dt κ.1⁻¹) = 1 := by
      rw [← chC_mul', ← dt_mul, mul_inv_cancel]; simp [dt, chC_one]
    show chC l0 μ0 (dt (em κ.1 * k₀.1)) * (f (1 * κ.1⁻¹)⁻¹ * (chC l0 μ0 (dt (1 * κ.1⁻¹)) * ab (dt (1 * κ.1⁻¹)) ((n + 1) / 2))) *
      h (em κ.1 * k₀.1) = _
    rw [one_mul, inv_inv, dt_mul, d1, chC_mul', ab_K (inv_mem κ.2)]
    linear_combination (chC l0 μ0 (dt k₀.1) * f κ.1 * h (em κ.1 * k₀.1)) * d2
  have e2 : Cb l0 μ0 f h (k₀, 1) = chC l0 μ0 (dt k₀.1) * ∫ κ : MaximalCompactGL ℂ n, f κ.1 * h (em κ.1 * k₀.1) ∂hm _ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ e)
  rw [e2] at h3
  have hne : chC l0 μ0 (dt k₀.1) ≠ 0 := fun h0 => by
    have := chC_cancel l0 μ0 (x := dt k₀.1) k₀.1.det_ne_zero
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  exact (mul_eq_zero.1 h3).resolve_left hne
end
end CyclicBaseChange.I.NRAISp
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
namespace NRAIPg
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Pf (q : (ι → ℂ) → ℂ) : Prop := ∃ p, ∀ x, q x = ev p x
def co (a : ι × Bool) (x : ι → ℂ) : ℂ := if a.2 then conj (x a.1) else x a.1
def ga (x : ι → ℂ) : ℂ := (Real.exp (-(2 * Real.pi * ∑ i, ‖x i‖ ^ 2)) : ℝ)
theorem ev_add (p q : MvPolynomial (ι × Bool) ℂ) (x) : ev (p + q) x = ev p x + ev q x := by simp [ev]
theorem ev_mul (p q : MvPolynomial (ι × Bool) ℂ) (x) : ev (p * q) x = ev p x * ev q x := by simp [ev]
theorem ev_C (c : ℂ) (x : ι → ℂ) : ev (MvPolynomial.C c) x = c := by simp [ev]
theorem ev_X (a : ι × Bool) (x : ι → ℂ) : ev (MvPolynomial.X a) x = co a x := by simp [ev, co]
theorem Pf.const (c : ℂ) : Pf (fun _ : ι → ℂ => c) := ⟨MvPolynomial.C c, fun x => (ev_C c x).symm⟩
theorem Pf.add {q r : (ι → ℂ) → ℂ} (hq : Pf q) (hr : Pf r) : Pf fun x => q x + r x := by
  obtain ⟨p, hp⟩ := hq; obtain ⟨p', hp'⟩ := hr
  exact ⟨p + p', fun x => by rw [ev_add, ← hp, ← hp']⟩
theorem Pf.mul {q r : (ι → ℂ) → ℂ} (hq : Pf q) (hr : Pf r) : Pf fun x => q x * r x := by
  obtain ⟨p, hp⟩ := hq; obtain ⟨p', hp'⟩ := hr
  exact ⟨p * p', fun x => by rw [ev_mul, ← hp, ← hp']⟩
theorem Pf.co (a : ι × Bool) : Pf (co a) := ⟨MvPolynomial.X a, fun x => (ev_X a x).symm⟩
theorem Pf.sum {α : Type} (s : Finset α) {q : α → (ι → ℂ) → ℂ} (h : ∀ a, Pf (q a)) : Pf fun x => ∑ a ∈ s, q a x := by
  induction s using Finset.induction_on with
  | empty => simpa using Pf.const (ι := ι) 0
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih
theorem Pf.pull {q : (ι → ℂ) → ℂ} (hq : Pf q) (A : (κ → ℂ) → ι → ℂ) (hA : ∀ a, Pf fun z => NRAIPg.co a (A z)) :
    Pf fun z => q (A z) := by
  obtain ⟨p, hp⟩ := hq
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simpa [ev_C] using Pf.const (ι := κ) c
  | add p r h1 h2 => simpa [ev_add] using h1.add h2
  | mul_X p a h => simpa [ev_mul, ev_X] using h.mul (hA a)
theorem pg1_iff {Θ : (ι → ℂ) → ℂ} : PG1 Θ ↔ ∃ q, Pf q ∧ ∀ x, Θ x = q x * ga x :=
  ⟨fun ⟨p, h⟩ => ⟨ev p, ⟨p, fun _ => rfl⟩, h⟩, fun ⟨q, ⟨p, hp⟩, h⟩ => ⟨p, fun x => by rw [h, hp]; rfl⟩⟩
theorem pg_add {Θ Θ' : (ι → ℂ) → ℂ} (h : PG1 Θ) (h' : PG1 Θ') : PG1 fun x => Θ x + Θ' x := by
  obtain ⟨q, hq, e⟩ := pg1_iff.1 h; obtain ⟨q', hq', e'⟩ := pg1_iff.1 h'
  exact pg1_iff.2 ⟨_, hq.add hq', fun x => by rw [e, e']; ring⟩
theorem parts_lemma116 {Θ q : (ι → ℂ) → ℂ} (hq : Pf q) (h : PG1 Θ) : PG1 fun x => q x * Θ x := by
  obtain ⟨r, hr, e⟩ := pg1_iff.1 h
  exact pg1_iff.2 ⟨_, hq.mul hr, fun x => by rw [e]; ring⟩
theorem pg_smul {Θ : (ι → ℂ) → ℂ} (c : ℂ) (h : PG1 Θ) : PG1 fun x => c * Θ x := parts_lemma116 (Pf.const c) h
theorem parts_lemma118 : PG1 fun _ : ι → ℂ => (0 : ℂ) := pg1_iff.2 ⟨_, Pf.const 0, fun x => by simp⟩
theorem pg_sum {α : Type} (s : Finset α) {q : α → (ι → ℂ) → ℂ} (h : ∀ a, PG1 (q a)) : PG1 fun x => ∑ a ∈ s, q a x := by
  induction s using Finset.induction_on with
  | empty => simpa using parts_lemma118 (ι := ι)
  | insert a s ha ih => simpa [Finset.sum_insert ha] using pg_add (h a) ih
theorem parts_lemma115 : PG1 (ga : (ι → ℂ) → ℂ) := pg1_iff.2 ⟨_, Pf.const 1, fun x => by simp⟩
def cl (a : ι × Bool) : (ι → ℂ) →L[ℝ] ℂ :=
  if a.2 then (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj a.1) else ContinuousLinearMap.proj a.1
theorem cl_apply (a : ι × Bool) (x : ι → ℂ) : cl a x = co a x := by
  rcases a with ⟨i, _ | _⟩ <;> simp [cl, co]
theorem ev_deriv (p : MvPolynomial (ι × Bool) ℂ) : ∃ D : ι × Bool → MvPolynomial (ι × Bool) ℂ, ∀ x,
    ∃ L : (ι → ℂ) →L[ℝ] ℂ, HasFDerivAt (ev p) L x ∧ ∀ v, L v = ∑ a, ev (D a) x * co a v := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun x => ⟨0, ?_, fun v => ?_⟩⟩
    · have e : (ev (MvPolynomial.C c) : (ι → ℂ) → ℂ) = fun _ => c := funext fun x => ev_C c x
      rw [e]; exact hasFDerivAt_const c x
    · simp [ev]
  | add p r h1 h2 =>
    obtain ⟨D, hD⟩ := h1; obtain ⟨D', hD'⟩ := h2
    refine ⟨D + D', fun x => ?_⟩
    obtain ⟨L, hL, eL⟩ := hD x; obtain ⟨L', hL', eL'⟩ := hD' x
    have e : (ev (p + r) : (ι → ℂ) → ℂ) = ev p + ev r := funext fun x => ev_add _ _ _
    refine ⟨L + L', e ▸ hL.add hL', fun v => ?_⟩
    simp only [ContinuousLinearMap.add_apply, eL, eL', Pi.add_apply, ev_add, add_mul, Finset.sum_add_distrib]
  | mul_X p b h =>
    obtain ⟨D, hD⟩ := h
    refine ⟨fun a => D a * MvPolynomial.X b + if a = b then p else 0, fun x => ?_⟩
    obtain ⟨L, hL, eL⟩ := hD x
    have hb : HasFDerivAt (NRAIPg.co b) (cl b) x := by
      have : (NRAIPg.co b : (ι → ℂ) → ℂ) = cl b := funext fun x => (cl_apply b x).symm
      rw [this]; exact (cl b).hasFDerivAt
    have e : (ev (p * MvPolynomial.X b) : (ι → ℂ) → ℂ) = ev p * NRAIPg.co b := funext fun x => by simp [ev_mul, ev_X]
    refine ⟨_, e ▸ hL.mul hb, fun v => ?_⟩
    have e2 : ∀ a, ev (D a * MvPolynomial.X b + if a = b then p else 0) x * NRAIPg.co a v =
        NRAIPg.co b x * (ev (D a) x * NRAIPg.co a v) + (if a = b then ev p x * NRAIPg.co a v else 0) := fun a => by
      rw [ev_add, ev_mul, ev_X, add_mul, mul_comm (ev (D a) x), mul_assoc]; congr 1
      split_ifs with h
      · rfl
      · simp [ev]
    simp only [e2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
    simp [eL, cl_apply, add_comm]
theorem ga_eq : ∃ e : (ι → ℂ) → ℂ, Pf e ∧ ∀ x, ga x = Complex.exp (e x) := by
  refine ⟨fun x => -(2 * Real.pi) * ∑ i, NRAIPg.co (i, false) x * NRAIPg.co (i, true) x,
    (Pf.const _).mul (Pf.sum _ fun i => (Pf.co _).mul (Pf.co _)), fun x => ?_⟩
  simp only [ga, co, Complex.ofReal_exp]
  congr 1
  simp [Complex.mul_conj']
theorem parts_lemma114 {Θ : (ι → ℂ) → ℂ} (h : PG1 Θ) : ∃ D : ι × Bool → (ι → ℂ) → ℂ, (∀ a, PG1 (D a)) ∧
    ∀ x, ∃ L : (ι → ℂ) →L[ℝ] ℂ, HasFDerivAt Θ L x ∧ ∀ v, L v = ∑ a, D a x * co a v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨D, hD⟩ := ev_deriv p
  obtain ⟨e, ⟨g, hg⟩, he⟩ := ga_eq (ι := ι)
  obtain ⟨D', hD'⟩ := ev_deriv g
  have e3 : ∀ x, Complex.exp (ev g x) = ga x := fun x => by rw [← hg x, ← he x]
  have hΘ : Θ = (ev p) * fun x => Complex.exp (ev g x) := funext fun x => by
    simp only [Pi.mul_apply, e3]; exact hp x
  refine ⟨fun a x => (ev (D a) x + ev p x * ev (D' a) x) * ga x, fun a => pg1_iff.2 ⟨_, Pf.add (⟨_, fun _ => rfl⟩ : Pf (ev (D a)))
    (Pf.mul (⟨_, fun _ => rfl⟩ : Pf (ev p)) ⟨_, fun _ => rfl⟩), fun _ => rfl⟩, fun x => ?_⟩
  obtain ⟨L, hL, eL⟩ := hD x; obtain ⟨L', hL', eL'⟩ := hD' x
  refine ⟨_, hΘ ▸ hL.mul hL'.cexp, fun v => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, eL, eL', e3, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring
def Ec (a : ι × Bool) : ℂ →L[ℝ] ((ι → ℂ) →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ (ι → ℂ) ℂ ℂ).flip (cl a) ∘L (ContinuousLinearMap.mul ℝ ℂ)
theorem Ec_apply (a : ι × Bool) (z : ℂ) (v) : Ec a z v = z * co a v := by simp [Ec, cl_apply]
theorem fderiv_eq {Θ : (ι → ℂ) → ℂ} {D : ι × Bool → (ι → ℂ) → ℂ}
    (h : ∀ x, ∃ L : (ι → ℂ) →L[ℝ] ℂ, HasFDerivAt Θ L x ∧ ∀ v, L v = ∑ a, D a x * co a v) :
    fderiv ℝ Θ = fun x => ∑ a, Ec a (D a x) := funext fun x => by
  obtain ⟨L, h1, h2⟩ := h x
  rw [h1.fderiv]; ext1 v
  simp [h2, Ec_apply]
theorem pg_cd (n : ℕ) : ∀ Θ : (ι → ℂ) → ℂ, PG1 Θ → ContDiff ℝ n Θ := by
  induction n with
  | zero =>
    intro Θ h
    obtain ⟨D, hD, hL⟩ := parts_lemma114 h
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hL x).elim fun L h => h.1.continuousAt)
  | succ n ih =>
    intro Θ h
    obtain ⟨D, hD, hL⟩ := parts_lemma114 h
    have c : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [c, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hL x).elim fun L h => h.1.differentiableAt, by simp, ?_⟩
    rw [fderiv_eq hL]
    exact ContDiff.sum fun a _ => (Ec a).contDiff.comp (ih _ (hD a))
theorem ga_norm (x : ι → ℂ) : ‖ga x‖ = Real.exp (-(2 * Real.pi * ∑ i, ‖x i‖ ^ 2)) := by
  rw [ga, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
theorem parts_lemma79 (k : ℕ) : ∃ C : ℝ, ∀ x : ι → ℂ, ‖x‖ ^ k * ‖ga x‖ ≤ C := by
  refine ⟨k.factorial * Real.exp 1, fun x => ?_⟩
  rw [ga_norm]
  set S := ∑ i, ‖x i‖ ^ 2 with hS
  have S0 : 0 ≤ S := by positivity
  have h1 : ‖x‖ ≤ Real.sqrt S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  have h2 : ‖x‖ ≤ 1 + S := by
    have := Real.sq_sqrt S0
    nlinarith [sq_nonneg (Real.sqrt S - 1)]
  have h3 : (1 + S) ^ k / k.factorial ≤ Real.exp (1 + S) := Real.pow_div_factorial_le_exp _ (by positivity) k
  have f0 : (0 : ℝ) < k.factorial := by positivity
  have h4 : ‖x‖ ^ k ≤ k.factorial * Real.exp (1 + S) := by
    calc ‖x‖ ^ k ≤ (1 + S) ^ k := by gcongr
      _ ≤ _ := by rwa [div_le_iff₀' f0] at h3
  have h5 : Real.exp (-(2 * Real.pi * S)) ≤ Real.exp (-S) := by
    apply Real.exp_le_exp.2
    nlinarith [Real.pi_gt_three]
  calc _ ≤ (k.factorial * Real.exp (1 + S)) * Real.exp (-S) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
theorem co_norm (a : ι × Bool) (x : ι → ℂ) : ‖co a x‖ ≤ ‖x‖ := by
  rcases a with ⟨i, _ | _⟩ <;> simpa [co] using norm_le_pi_norm x i
theorem ev_decay (p : MvPolynomial (ι × Bool) ℂ) : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ι → ℂ, ‖x‖ ^ k * ‖ev p x * ga x‖ ≤ C := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro k; obtain ⟨C, h⟩ := parts_lemma79 (ι := ι) k
    refine ⟨‖c‖ * C, fun x => ?_⟩
    rw [ev_C, norm_mul]
    calc _ = ‖c‖ * (‖x‖ ^ k * ‖ga x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)
  | add p r h1 h2 =>
    intro k; obtain ⟨C, h⟩ := h1 k; obtain ⟨C', h'⟩ := h2 k
    refine ⟨C + C', fun x => ?_⟩
    rw [ev_add, add_mul]
    calc _ ≤ ‖x‖ ^ k * (‖ev p x * ga x‖ + ‖ev r x * ga x‖) := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add (h x) (h' x)
  | mul_X p a h =>
    intro k; obtain ⟨C, h⟩ := h (k + 1)
    refine ⟨C, fun x => le_trans ?_ (h x)⟩
    rw [ev_mul, ev_X, pow_succ]
    calc ‖x‖ ^ k * ‖ev p x * co a x * ga x‖ = ‖x‖ ^ k * ‖co a x‖ * ‖ev p x * ga x‖ := by simp only [norm_mul]; ring
      _ ≤ ‖x‖ ^ k * ‖x‖ * ‖ev p x * ga x‖ := by gcongr; exact co_norm a x
theorem parts_lemma113 (n : ℕ) : ∀ Θ : (ι → ℂ) → ℂ, PG1 Θ → ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n Θ x‖ ≤ C := by
  induction n with
  | zero =>
    rintro Θ ⟨p, hp⟩ k
    obtain ⟨C, h⟩ := ev_decay p k
    exact ⟨C, fun x => by rw [norm_iteratedFDeriv_zero, hp x]; exact h x⟩
  | succ n ih =>
    intro Θ h k
    obtain ⟨D, hD, hL⟩ := parts_lemma114 h
    choose C hC using fun a => ih (D a) (hD a) k
    refine ⟨∑ a : ι × Bool, ‖Ec a‖ * C a, fun x => ?_⟩
    have cd : ∀ a, ContDiff ℝ n (fun x => Ec a (D a x)) := fun a => (Ec a).contDiff.comp (pg_cd n _ (hD a))
    have e1 : iteratedFDeriv ℝ n (fun x => ∑ a, Ec a (D a x)) x = ∑ a, iteratedFDeriv ℝ n (fun x => Ec a (D a x)) x :=
      iteratedFDeriv_fun_sum_apply fun a _ => (cd a).contDiffAt
    rw [← norm_iteratedFDeriv_fderiv, fderiv_eq hL, e1]
    calc _ ≤ ‖x‖ ^ k * ∑ a, ‖iteratedFDeriv ℝ n (fun x => Ec a (D a x)) x‖ := by gcongr; exact norm_sum_le _ _
      _ = ∑ a, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => Ec a (D a x)) x‖ := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun a _ => ?_
    have := (Ec a).norm_iteratedFDeriv_comp_left (f := D a) (x := x) (n := n) (N := n) (pg_cd n _ (hD a)).contDiffAt le_rfl
    calc _ ≤ ‖x‖ ^ k * (‖Ec a‖ * ‖iteratedFDeriv ℝ n (D a) x‖) := by gcongr; exact this
      _ = ‖Ec a‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (D a) x‖) := by ring
      _ ≤ _ := by gcongr; exact hC a x
theorem parts_lemma117 {Θ : (ι → ℂ) → ℂ} (h : PG1 Θ) : ∃ T : SchwartzMap (ι → ℂ) ℂ, ⇑T = Θ :=
  ⟨⟨Θ, contDiff_infty.2 fun n => pg_cd n Θ h, fun k n => parts_lemma113 n Θ h k⟩, rfl⟩
end NRAIPg
end CyclicBaseChange.I
end
end
section
open MeasureTheory Filter Topology Set
open scoped Nat
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
namespace NRAIPg
theorem interp {a P Q θ : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ P) (h2 : a ≤ Q) (t0 : 0 < θ) (t1 : θ < 1) : a ≤ P ^ (1 - θ) * Q ^ θ := by
  calc a = a ^ ((1 - θ) + θ) := by simp
    _ = a ^ (1 - θ) * a ^ θ := Real.rpow_add_of_nonneg h0 (by linarith) t0.le
    _ ≤ _ := by
      gcongr
      exact Real.rpow_nonneg (h0.trans h1) _
theorem three {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) {ε θ A A' : ℝ} (hε : 0 < ε) (t0 : 0 < θ) (t1 : θ < 1)
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (small : 4 * ε ^ θ ≤ 1 / 2)
    (h1 : ∀ z ∈ Metric.sphere c ε, ‖f z‖ ≤ A) (h2 : ∀ z ∈ Metric.sphere c 1, ‖f z‖ ≤ A') (z : ℂ) (hz : ‖z - c‖ ≤ 4 * ε) :
    ‖f z‖ ≤ 2 * (A ^ (1 - θ) * A' ^ θ) := by
  have hs := Complex.hasSum_taylorSeries_of_entire hf c z
  set K := A ^ (1 - θ) * A' ^ θ with hK
  have K0 : 0 ≤ K := by positivity
  have dc : ∀ R : ℝ, DiffContOnCl ℂ f (Metric.ball c R) := fun R => hf.diffContOnCl
  have bd : ∀ n : ℕ, ‖((n ! : ℂ))⁻¹ • (z - c) ^ n • iteratedDeriv n f c‖ ≤ K * (1 / 2) ^ n := fun n => by
    have f0 : (0 : ℝ) < n ! := by positivity
    have c1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hε (dc ε) h1
    have c2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos (dc 1) h2
    set a : ℝ := ‖iteratedDeriv n f c‖ / n ! with ha
    have a0 : 0 ≤ a := by positivity
    have a1 : a ≤ A / ε ^ n := by
      rw [ha, div_le_iff₀ f0]
      calc _ ≤ _ := c1
        _ = _ := by ring
    have a2 : a ≤ A' := by
      rw [ha, div_le_iff₀ f0]
      calc _ ≤ _ := c2
        _ = _ := by simp [mul_comm]
    have a3 := interp a0 a1 a2 t0 t1
    have e1 : (A / ε ^ n) ^ (1 - θ) = A ^ (1 - θ) / (ε ^ (1 - θ)) ^ n := by
      rw [Real.div_rpow hA (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le, mul_comm]
    have pe : 0 < ε ^ (1 - θ) := by positivity
    have e2 : 4 * ε = (4 * ε ^ θ) * ε ^ (1 - θ) := by
      rw [mul_assoc, ← Real.rpow_add hε]; simp
    have e3 : ‖((n ! : ℂ))⁻¹ • (z - c) ^ n • iteratedDeriv n f c‖ = a * ‖z - c‖ ^ n := by
      simp only [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, ha]
      field_simp
    rw [e3]
    calc a * ‖z - c‖ ^ n ≤ (K / (ε ^ (1 - θ)) ^ n) * (4 * ε) ^ n := by
          have : a ≤ K / (ε ^ (1 - θ)) ^ n := by
            rw [hK, mul_comm (A ^ (1 - θ)), mul_div_assoc, mul_comm, ← e1]
            exact a3
          gcongr
      _ = K * (4 * ε ^ θ) ^ n := by rw [e2, mul_pow]; field_simp
      _ ≤ _ := by gcongr
  have g : HasSum (fun n : ℕ => K * (1 / 2 : ℝ) ^ n) (K * 2) := hasSum_geometric_two.mul_left K
  have := tsum_of_norm_bounded g bd
  rw [hs.tsum_eq] at this
  linarith
theorem young {M H a r ρ θ : ℝ} (hM : 0 ≤ M) (hH : 1 ≤ H) (t0 : 0 < θ) (t1 : θ < 1) (ha : a * (1 - θ) = (r + ρ) * θ) :
    M ^ (1 - θ) * (H ^ r) ^ θ ≤ M * H ^ a + H ^ (-ρ) := by
  have H0 : 0 < H := by linarith
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ) (w₂ := θ) (by linarith) t0.le
    (p₁ := M * H ^ a) (p₂ := H ^ (-ρ)) (by positivity) (by positivity) (by ring)
  have e : (M * H ^ a) ^ (1 - θ) * (H ^ (-ρ)) ^ θ = M ^ (1 - θ) * (H ^ r) ^ θ := by
    rw [Real.mul_rpow hM (by positivity), ← Real.rpow_mul H0.le, ← Real.rpow_mul H0.le, ← Real.rpow_mul H0.le, mul_assoc, ← Real.rpow_add H0]
    congr 2; linarith
  rw [e] at this
  have p1 : 0 ≤ M * H ^ a := by positivity
  have p2 : 0 ≤ H ^ (-ρ) := by positivity
  nlinarith
theorem rp_le {D lo hi x : ℝ} (hD : 0 < D) (h1 : lo ≤ x) (h2 : x ≤ hi) : D ^ x ≤ D ^ lo + D ^ hi := by
  rcases le_total D 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hD h h1
    have : 0 ≤ D ^ hi := by positivity
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    have : 0 ≤ D ^ lo := by positivity
    linarith
end NRAIPg
end CyclicBaseChange.I
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
namespace NRAIPg
theorem consts (η rr : ℝ) (hη : 0 < η) (hr : 0 ≤ rr) : ∃ θ ε a : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < ε ∧ 6 * ε ≤ η ∧ ε ≤ 1 / 4 ∧
    4 * ε ^ θ ≤ 1 / 2 ∧ a * (1 - θ) = rr * θ ∧ a ≤ η ∧ 0 ≤ a := by
  set θ := min (1 / 2) (η / (2 * (rr + 1))) with hθ
  have p : 0 < η / (2 * (rr + 1)) := by positivity
  have t0 : 0 < θ := lt_min (by norm_num) p
  have t1 : θ ≤ 1 / 2 := min_le_left _ _
  have t2 : θ ≤ η / (2 * (rr + 1)) := min_le_right _ _
  set ε := min (min (η / 6) (1 / 4)) ((1 / 8 : ℝ) ^ (1 / θ)) with hε
  have q : (0 : ℝ) < (1 / 8 : ℝ) ^ (1 / θ) := by positivity
  have e0 : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) q
  have e1 : ε ≤ η / 6 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ (1 / 8 : ℝ) ^ (1 / θ) := min_le_right _ _
  have e4 : ε ^ θ ≤ 1 / 8 := by
    calc ε ^ θ ≤ ((1 / 8 : ℝ) ^ (1 / θ)) ^ θ := by gcongr
      _ = 1 / 8 := by rw [← Real.rpow_mul (by norm_num)]; field_simp; simp
  have d0 : 0 < 1 - θ := by linarith
  refine ⟨θ, ε, rr * θ / (1 - θ), t0, by linarith, e0, by linarith, e2, by linarith, by field_simp, ?_, by positivity⟩
  rw [div_le_iff₀ d0]
  have h3 : θ * (2 * (rr + 1)) ≤ η := by rwa [le_div_iff₀ (by positivity)] at t2
  nlinarith
section main
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {κ : Y → ℂ} {D H : Y → ℝ} {I : Y → ℂ → ℂ} {B : ℝ → Y → ℝ≥0∞}
theorem I_bd {η ρ' C ε θ a : ℝ} {r : ℕ} (hρ : 0 ≤ ρ') {y : Y} (t0 : 0 < θ) (t1 : θ < 1) (e0 : 0 < ε) (e6 : 6 * ε ≤ η) (e4 : ε ≤ 1 / 4)
    (sm : 4 * ε ^ θ ≤ 1 / 2) (ha : a * (1 - θ) = ((r : ℝ) + ρ') * θ) (hη : a ≤ η)
    (hy : 0 < D y ∧ 1 ≤ H y ∧ Differentiable ℂ (I y) ∧ (∀ s : ℂ, ‖s‖ ≤ 2 → ‖I y s‖ ≤ C * H y ^ r) ∧
      ∀ (a b : ℝ) (s : ℂ), 1 / 2 < a → a ≤ s.re → s.re ≤ b → b ≤ 1 / 2 + η → ‖s‖ ≤ 2 → ‖I y s‖ₑ ≤ B a y + B b y)
    (f1 : B (1 / 2 + ε) y ≠ ∞) (f2 : B (1 / 2 + 3 * ε) y ≠ ∞) (s : ℂ) (hs : ‖s - (1 / 2 + 2 * ε : ℂ)‖ ≤ 4 * ε) :
    ‖I y s‖ ≤ 2 * |C| ^ θ * (((B (1 / 2 + ε) y).toReal + (B (1 / 2 + 3 * ε) y).toReal) * H y ^ η + H y ^ (-ρ')) := by
  obtain ⟨D0, H1, hd, hC, hB⟩ := hy
  set c : ℂ := (1 / 2 + 2 * ε : ℂ) with hc
  set M := (B (1 / 2 + ε) y).toReal + (B (1 / 2 + 3 * ε) y).toReal with hM
  have M0 : 0 ≤ M := by positivity
  have H0 : 0 < H y := by linarith
  have cn : ‖c‖ ≤ 1 / 2 + 2 * ε := by
    have : c = ((1 / 2 + 2 * ε : ℝ) : ℂ) := by simp [hc]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have cre : c.re = 1 / 2 + 2 * ε := by simp [hc]
  have s1 : ∀ z ∈ Metric.sphere c ε, ‖I y z‖ ≤ M := fun z hz => by
    have d : ‖z - c‖ = ε := by simpa [dist_eq_norm] using hz
    have r1 := Complex.abs_re_le_norm (z - c)
    rw [d, Complex.sub_re, cre, abs_le] at r1
    have n1 : ‖z‖ ≤ 2 := by
      calc ‖z‖ = ‖(z - c) + c‖ := by simp
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    have := hB (1 / 2 + ε) (1 / 2 + 3 * ε) z (by linarith) (by linarith) (by linarith) (by linarith) n1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩) this
    rwa [toReal_enorm, ENNReal.toReal_add f1 f2] at h2
  have s2 : ∀ z ∈ Metric.sphere c 1, ‖I y z‖ ≤ |C| * H y ^ r := fun z hz => by
    have d : ‖z - c‖ = 1 := by simpa [dist_eq_norm] using hz
    have n1 : ‖z‖ ≤ 2 := by
      calc ‖z‖ = ‖(z - c) + c‖ := by simp
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    calc _ ≤ C * H y ^ r := hC z n1
      _ ≤ _ := by gcongr; exact le_abs_self C
  have m := three hd c e0 t0 t1 M0 (by positivity) sm s1 s2 s hs
  have rc : (H y ^ r) = H y ^ (r : ℝ) := (Real.rpow_natCast _ _).symm
  have y1 := young (r := r) (ρ := ρ') M0 H1 t0 t1 ha
  have hH : H y ^ a ≤ H y ^ η := Real.rpow_le_rpow_of_exponent_le H1 hη
  have y2 : M ^ (1 - θ) * (H y ^ (r : ℝ)) ^ θ ≤ M * H y ^ η + H y ^ (-ρ') := by
    refine y1.trans ?_
    gcongr
  rw [Real.mul_rpow (abs_nonneg C) (by positivity), rc] at m
  have cp : 0 ≤ |C| ^ θ := by positivity
  calc _ ≤ _ := m
    _ = 2 * |C| ^ θ * (M ^ (1 - θ) * (H y ^ (r : ℝ)) ^ θ) := by ring
    _ ≤ _ := by gcongr
end main
end NRAIPg
end CyclicBaseChange.I
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
namespace NRAIPg
theorem tc : TC := by
  intro Y _ ν κ D H I B η ρ' C r hκ hD hH hB hI hη hρ hy hint
  obtain ⟨θ, ε, a, t0, t1, e0, e6, e4, sm, ha, haη, a0⟩ := consts η ((r : ℝ) + ρ') hη (by positivity)
  let G : Y → ℂ → ℂ := fun y s => κ y * (D y : ℂ) ^ s * I y s
  let T : ℝ → ℝ → Y → ℝ := fun σ σ' y => ‖κ y‖ * D y ^ σ' * H y ^ η * (B σ y).toReal
  let W : ℝ → Y → ℝ := fun σ' y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')
  have D0 : ∀ y, 0 < D y := fun y => (hy y).1
  have H0 : ∀ y, 0 < H y := fun y => by linarith [(hy y).2.1]
  have hσ : ∀ σ σ' : ℝ, 1 / 2 < σ → σ ≤ 1 / 2 + η → |σ' - 1 / 2| ≤ η → Integrable (T σ σ') ν ∧ ∀ᵐ y ∂ν, κ y ≠ 0 → B σ y ≠ ∞ := by
    intro σ σ' h1 h2 h3
    have h := (hint σ σ' h1 h2 h3).1
    have m : Measurable fun y => ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * B σ y :=
      (((hκ.norm.mul (hD.pow_const σ')).mul (hH.pow_const η)).ennreal_ofReal).mul (hB σ)
    refine ⟨(integrable_toReal_of_lintegral_ne_top m.aemeasurable h.ne).congr (.of_forall fun y => ?_), ?_⟩
    · have := D0 y; have := H0 y
      simp only [T, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (by positivity)]
    · refine (ae_lt_top m h.ne).mono fun y hlt hk hinf => ?_
      have := D0 y; have := H0 y
      have p : 0 < ‖κ y‖ * D y ^ σ' * H y ^ η := by have := norm_pos_iff.2 hk; positivity
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.2 p).ne'] at hlt
      exact lt_irrefl _ hlt
  have hw : ∀ σ' : ℝ, |σ' - 1 / 2| ≤ η → Integrable (W σ') ν := fun σ' h3 =>
    (hint (1 / 2 + ε) σ' (by linarith) (by linarith) h3).2
  have l1 : |(1 / 2 - 2 * ε) - 1 / 2| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
  have l2 : |(1 / 2 + 6 * ε) - 1 / 2| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
  have a1 := hσ (1 / 2 + ε) (1 / 2 - 2 * ε) (by linarith) (by linarith) l1
  have a2 := hσ (1 / 2 + 3 * ε) (1 / 2 - 2 * ε) (by linarith) (by linarith) l1
  have a3 := hσ (1 / 2 + ε) (1 / 2 + 6 * ε) (by linarith) (by linarith) l2
  have a4 := hσ (1 / 2 + 3 * ε) (1 / 2 + 6 * ε) (by linarith) (by linarith) l2
  let bd : Y → ℝ := fun y => 2 * |C| ^ θ * (T (1 / 2 + ε) (1 / 2 - 2 * ε) y + T (1 / 2 + 3 * ε) (1 / 2 - 2 * ε) y +
    T (1 / 2 + ε) (1 / 2 + 6 * ε) y + T (1 / 2 + 3 * ε) (1 / 2 + 6 * ε) y + W (1 / 2 - 2 * ε) y + W (1 / 2 + 6 * ε) y)
  have bdI : Integrable bd ν := (((((a1.1.add a2.1).add a3.1).add a4.1).add (hw _ l1)).add (hw _ l2)).const_mul _
  have bd0 : ∀ y, 0 ≤ bd y := fun y => by
    have := D0 y; have := H0 y
    simp only [bd, T, W]; positivity
  set c : ℂ := (1 / 2 + 2 * ε : ℂ) with hc
  have cre : c.re = 1 / 2 + 2 * ε := by simp [hc]
  have good : ∀ᵐ y ∂ν, ∀ s : ℂ, ‖s - c‖ ≤ 4 * ε → ‖G y s‖ ≤ bd y := by
    filter_upwards [a1.2, a2.2] with y g1 g2 s hs
    by_cases k : κ y = 0
    · simpa [G, k] using bd0 y
    · have i1 := I_bd hρ t0 t1 e0 e6 e4 sm ha haη (hy y) (g1 k) (g2 k) s hs
      have r1 := Complex.abs_re_le_norm (s - c)
      rw [Complex.sub_re, cre, abs_le] at r1
      have r2 := rp_le (D0 y) (lo := 1 / 2 - 2 * ε) (hi := 1 / 2 + 6 * ε) (x := s.re) (by linarith [r1.1]) (by linarith [r1.2])
      have e : ‖G y s‖ = ‖κ y‖ * D y ^ s.re * ‖I y s‖ := by
        simp only [G, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (D0 y)]
      have := D0 y; have := H0 y
      rw [e]
      calc _ ≤ ‖κ y‖ * (D y ^ (1 / 2 - 2 * ε) + D y ^ (1 / 2 + 6 * ε)) * (2 * |C| ^ θ * (((B (1 / 2 + ε) y).toReal +
            (B (1 / 2 + 3 * ε) y).toReal) * H y ^ η + H y ^ (-ρ'))) := by gcongr
        _ = bd y := by simp only [bd, T, W]; ring
  have Gd : ∀ y, Differentiable ℂ (G y) := fun y => by
    have n : (D y : ℂ) ≠ 0 := by exact_mod_cast (D0 y).ne'
    exact ((differentiable_const _).mul (differentiable_id.const_cpow (Or.inl n))).mul (hy y).2.2.1
  have Gm : ∀ s, Measurable fun y => G y s := fun s =>
    (hκ.mul ((Complex.measurable_ofReal.comp hD).pow_const s)).mul (hI s)
  have gi : ∀ s : ℂ, ‖s - c‖ ≤ 4 * ε → Integrable (fun y => G y s) ν := fun s hs =>
    bdI.mono' (Gm s).aestronglyMeasurable (good.mono fun y h => h s hs)
  have inb : ∀ s ∈ Metric.ball c (3 * ε), ‖s - c‖ < 3 * ε := fun s hs => by simpa [dist_eq_norm] using hs
  refine ⟨ε, e0, fun s₀ h₀ => ?_, fun s hs => gi s (by linarith [inb s hs])⟩
  have dm : AEStronglyMeasurable (fun y => deriv (G y) s₀) ν := by
    refine Measurable.aestronglyMeasurable (measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) y => (1 / ((n : ℂ) + 1))⁻¹ • (G y (s₀ + 1 / ((n : ℂ) + 1)) - G y s₀))
      (fun n => ((Gm (s₀ + 1 / ((n : ℂ) + 1))).sub (Gm s₀)).const_smul ((1 / ((n : ℂ) + 1))⁻¹)) (tendsto_pi_nhds.2 fun y => ?_))
    have t : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
        have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simpa using this⟩
    exact (hasDerivAt_iff_tendsto_slope_zero.1 (Gd y s₀).hasDerivAt).comp t
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun s y => G y s) (F' := fun s y => deriv (G y) s)
    (x₀ := s₀) (s := Metric.ball s₀ (ε / 2)) (bound := fun y => bd y / (ε / 2)) (Metric.ball_mem_nhds _ (by positivity))
    (.of_forall fun s => (Gm s).aestronglyMeasurable) (gi s₀ (by linarith [inb s₀ h₀])) dm
    (good.mono fun y hg s hs => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos e0) (Gd y).diffContOnCl fun z hz => hg z (by
      have d1 : ‖z - s‖ = ε / 2 := by simpa [dist_eq_norm] using hz
      have d2 : ‖s - s₀‖ < ε / 2 := by simpa [dist_eq_norm] using hs
      have d3 := inb s₀ h₀
      calc ‖z - c‖ = ‖(z - s) + (s - s₀) + (s₀ - c)‖ := by congr 1; ring
        _ ≤ ‖z - s‖ + ‖s - s₀‖ + ‖s₀ - c‖ := norm_add₃_le
        _ ≤ _ := by linarith))
    (bdI.div_const _) (.of_forall fun y s _ => (Gd y s).hasDerivAt)
  exact h.2.differentiableAt.differentiableWithinAt
end NRAIPg
end CyclicBaseChange.I
end
end
