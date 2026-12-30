import Gln.Functoriality.TensorProducts.Padding.Statement
import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.MellinIntegrals
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TemperedBlocks
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
abbrev Fn (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := G 𝕜 n → ℂ
section defs
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
structure LF (C : CF 𝕜) where
  ng : C.I → C.I
  iL : C.I → ℂ → ℂ
  ng_involutive : ∀ i, ng (ng i) = i
  inv : ∀ i u, (fun x => (C.ch i u x)⁻¹) = C.ch (ng i) (-u)
  ent : ∀ i, Differentiable ℂ (iL i)
  nz : ∀ i (s : ℂ), 0 < s.re → iL i s ≠ 0
  nzi : ∀ i (s : ℂ), s.im ≠ 0 → iL i s ≠ 0
  gr : ∀ i (R : ℝ), ∃ B : ℝ, ∀ s : ℂ, |s.re| ≤ R → ‖iL i s‖ ≤ B * Real.exp (B * |s.im|)
  gam : ∀ i j, ∃ ε : ℂ, ε ≠ 0 ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 → C.gam (i + j) s * iL (ng i + ng j) (1 - s) = ε * iL (i + j) s
abbrev PP (C : CF 𝕜) := C.I × ℂ
variable {C : CF 𝕜}
def LF.du (L : LF C) (p : PP C) : PP C := (L.ng p.1, -p.2)
def LF.aa (L : LF C) (M M' : Multiset (PP C)) (s : ℂ) : ℂ :=
  (M.map fun p => (M'.map fun q => L.iL (p.1 + q.1) (s + p.2 + q.2)).prod).prod
def LF.bb (L : LF C) (M M' : Multiset (PP C)) (s : ℂ) : ℂ := L.aa (M.map L.du) (M'.map L.du) (1 - s)
inductive Tow (C : CF 𝕜) (b : Bool) : (n : ℕ) → Multiset (PP C) → Fn 𝕜 n → Prop
  | nil (c : ℂ) : Tow C b 0 0 fun _ => c
  | cons {n M W} (p : PP C) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : Tow C b n M W → Tow C b (n + 1) (p ::ₘ M) (God b (C.ch p.1 p.2) W Φ)
  | add {n M W W'} : Tow C b n M W → Tow C b n M W' → Tow C b n M (W + W')
def HasFullRankSupport (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ X, Φ X ≠ 0 → ε ≤ ‖(of fun a c : Fin n => X a c.castSucc).det‖
structure Fam {Y : Type} [TopologicalSpace Y] (b : Bool) (V : Y → Fn 𝕜 n) : Prop where
  ne : ∀ y, IsUnipotentEquivariant b (V y)
  cont : Continuous (Function.uncurry V)
  bd : ∀ S : Set Y, IsCompact S → ∃ β : ℝ, 0 ≤ β ∧ ∀ N, ∃ B : ℝ, ∀ y ∈ S, ∀ g, ‖V y g‖ ≤ B * gg β N g
def inducingCharacterOnLine (C : CF 𝕜) (p : Fin n → PP C) (d : Fin n → ℝ) (τ : ℂ) (a : Fin n) : 𝕜 → ℂ :=
  C.ch (p a.rev).1 ((p a.rev).2 + τ * (d a.rev : ℝ))
structure WhittakerPairFamily₂ (C : CF 𝕜) (b : Bool) (p : Fin n → PP C) (d : Fin n → ℝ) (f V : ℂ → Fn 𝕜 n) : Prop where
  sec : ∀ τ, IsLowerBorelSection (inducingCharacterOnLine C p d τ) (f τ)
  fc : Continuous (Function.uncurry f)
  fh : ∀ g, Differentiable ℂ (f · g)
  fam : Fam b V
  vh : ∀ g, Differentiable ℂ (V · g)
  jac : ∃ τ₀ : ℝ, ∀ τ : ℂ, τ₀ < τ.re → V τ = LowerBorelJacquetIntegral b (f τ)
def IsTowerPairFamilyValue (C : CF 𝕜) (b : Bool) (n : ℕ) (ℓ : List (PP C)) (W : Fn 𝕜 n) : Prop := Tow C b n ℓ W ∧
  ∃ (p : Fin n → PP C) (d : Fin n → ℝ) (f V : ℂ → Fn 𝕜 n), List.ofFn p = ℓ ∧ StrictAnti d ∧ WhittakerPairFamily₂ C b p d f V ∧ V 0 = W
def RightConvolution₅ (κ W : Fn 𝕜 n) (g : G 𝕜 n) : ℂ := ∫ x, κ x * W (g * x) ∂μG 𝕜 n
def Pol (s₀ : ℂ) (t : ℤ) (Z : ℂ → ℂ) : Prop := ∃ (x : ℝ) (a E : ℂ → ℂ) (p q : ℕ), Differentiable ℂ a ∧ Differentiable ℂ E ∧
  (∀ s : ℂ, x < s.re → E s = Z s * a s) ∧ analyticOrderAt a s₀ = p ∧ analyticOrderAt E s₀ = q ∧ (q : ℤ) + t ≤ p
inductive PairHasPoleOrder (s₀ : ℂ) (t : ℤ) : {n m : ℕ} → Fn 𝕜 n → Fn 𝕜 m → Prop
  | a {n : ℕ} (W : Fn 𝕜 (n + 1)) (w : Fn 𝕜 n) : Pol s₀ t (AdjacentRankRankinSelbergIntegral · W w) → PairHasPoleOrder s₀ t W w
  | b {n : ℕ} (W w : Fn 𝕜 n) (Θ : SchwartzMap (Fin n → 𝕜) ℂ) : Pol s₀ t (EqualRankRankinSelbergIntegral · W w Θ) → PairHasPoleOrder s₀ t W w
  | a' {n : ℕ} (W : Fn 𝕜 n) (w : Fn 𝕜 (n + 1)) : Pol s₀ t (AdjacentRankRankinSelbergIntegral · w W) → PairHasPoleOrder s₀ t W w
structure BlockSystem (L : LF C) where
  β : Type
  lay : β → List (PP C)
  cen : β → ℝ
  du : β → β
  po : β → β → ℂ → ℕ
  len : ∀ X, (lay X).length = 1 ∨ (lay X).length = 2
  layers_dual : ∀ X, lay (du X) = (lay X).reverse.map L.du
  centre_dual_eq_neg : ∀ X, cen (du X) = -cen X
  dualDual₂ : ∀ X, du (du X) = X
  p1 : ∀ X Y (s : ℂ), po X Y s ≠ 0 → s.re + cen X + cen Y ≤ 0
  p2 : ∀ X Y (s : ℂ), (po (du X) (du Y) (1 - s) : ℕ∞) + analyticOrderAt (L.aa (lay X) (lay Y)) s =
    po X Y s + analyticOrderAt (L.bb (lay X) (lay Y)) s
variable {L : LF C}
def BlockSystem.tot (S : BlockSystem L) (A B : List S.β) (s : ℂ) : ℕ := (A.map fun X => (B.map fun Y => S.po X Y s).sum).sum
def BlockSystem.IsLanglandsOrdered (S : BlockSystem L) (A : List S.β) : Prop := A.Pairwise (fun X Y => S.cen Y ≤ S.cen X) ∧ ∀ X ∈ A, |S.cen X| < 1 / 2
end defs
def AllL (P : ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜), LF C → Prop) : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (L : LF C), P 𝕜 C L
def TowerClosure₂ : Prop := AllL fun 𝕜 _ C L => ∀ b n M (W : Fn 𝕜 n), Tow C b n M W →
  (∀ α : ℝ, 0 ≤ α → (∀ p ∈ M, |p.2.re| ≤ α) → WhittakerWithSharpGauge b α W) ∧ (∀ c : ℂ, Tow C b n M (c • W)) ∧ (∀ x, Tow C b n M (rt x W)) ∧
  Tow C (!b) n (M.map L.du) (contragredientWhittaker W) ∧ M.card = n
def TowerFunctionalEquation : Prop := AllL fun 𝕜 _ C L => ∀ b n M M',
  (∃ (κ : ℂ) (x : ℝ), κ ≠ 0 ∧ ∀ (W : Fn 𝕜 (n + 1)) (w : Fn 𝕜 n), Tow C b (n + 1) M W → Tow C (!b) n M' w →
    ∃ E, IsEntireGluing x (fun s => AdjacentRankRankinSelbergIntegral s W w * L.aa M M' s) (fun s => AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker w) * (κ * L.bb M M' s)) E) ∧
  ∃ (κ : ℂ) (x : ℝ), κ ≠ 0 ∧ ∀ (W w : Fn 𝕜 n) (Θ : SchwartzMap (Fin n → 𝕜) ℂ), Tow C true n M W → Tow C false n M' w →
    ∃ E, IsEntireGluing x (fun s => EqualRankRankinSelbergIntegral s W w Θ * L.aa M M' s) (fun s => EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker w) (ft true Θ) * (κ * L.bb M M' s)) E
def FamilyClosure : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (b : Bool) (Y : Type) [TopologicalSpace Y] [LocallyCompactSpace Y]
  [FirstCountableTopology Y] (V : Y → Fn 𝕜 n), Fam b V →
  (∀ i (u : Y → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)), Continuous u → Fam b fun y => God b (C.ch i (u y)) (V y) Φ) ∧
  (∀ x : Y → G 𝕜 n, Continuous x → Fam b fun y => rt (x y) (V y)) ∧ Fam (!b) (fun y => contragredientWhittaker (V y)) ∧
  (∀ (i : C.I) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (γ : ℂ → Y) (u : ℂ → ℂ), Continuous γ → Differentiable ℂ u → (∀ g, Differentiable ℂ fun τ => V (γ τ) g) →
    ∀ g, Differentiable ℂ fun τ => God b (C.ch i (u τ)) (V (γ τ)) Φ g) ∧
  ∀ [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [SFinite ν] (κ : Y → ℂ),
    Continuous κ → HasCompactSupport κ → (∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge b α fun g => ∫ y, κ y * V y g ∂ν) ∧
    ∀ i u (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) g, God b (C.ch i u) (fun h => ∫ y, κ y * V y h ∂ν) Φ g = ∫ y, κ y * God b (C.ch i u) (V y) Φ g ∂ν
def ContinuationParameterContinuity : Prop := ∀ (Y : Type) [TopologicalSpace Y] (x : ℝ) (A B E : Y → ℂ → ℂ), (∀ y, IsEntireGluing x (A y) (B y) (E y)) →
  ContinuousOn (Function.uncurry A) {p | x < p.2.re} → ContinuousOn (Function.uncurry B) {p | p.2.re < -x} →
  (∀ X : ℝ, x < X → ∀ y₀, ∃ C : ℝ, ∀ᶠ y in 𝓝 y₀, ∀ s : ℂ, s.re = X →
    ‖A y s‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖B y (-s)‖ ≤ C * Real.exp (C * |s.im|)) → Continuous (Function.uncurry E)
def Peel : Prop := AllL fun 𝕜 _ C L => ∀ b n m M M' (W : Fn 𝕜 n) (w : Fn 𝕜 m) s₀ t, Tow C b n M W → Tow C (!b) m M' w → n ≤ m →
  PairHasPoleOrder s₀ t W w → ∀ p : PP C, ∃ Φ : SchwartzMatrixSpace 𝕜 n (n + 1), HasFullRankSupport Φ ∧ PairHasPoleOrder s₀ t (God b (C.ch p.1 p.2) W Φ) w
def DualTowerPoleOrders : Prop := AllL fun 𝕜 _ C L => ∀ b n m M M' (W : Fn 𝕜 n) (w : Fn 𝕜 m) s₀ t (p p' : ℕ), Tow C b n M W → Tow C (!b) m M' w →
  analyticOrderAt (L.aa M M') s₀ = p → analyticOrderAt (L.bb M M') s₀ = p' → PairHasPoleOrder s₀ t W w → PairHasPoleOrder (1 - s₀) (t + p' - p) (contragredientWhittaker W) (contragredientWhittaker w)
def PairFamilyClosureProperties : Prop := AllL fun 𝕜 _ C L => ∀ b, (∀ p d, WhittakerPairFamily₂ C b (n := 0) p d (fun _ _ => 1) fun _ _ => 1) ∧
  ∀ n (p : Fin n → PP C) d f V, StrictAnti d → WhittakerPairFamily₂ C b p d f V →
    (∀ (p₀ : PP C) (d₀ : ℝ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)), HasFullRankSupport Φ → (∀ a, d a < d₀) → WhittakerPairFamily₂ C b (Fin.cons p₀ p) (Fin.cons d₀ d)
      (fun τ => GodementSection (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ) fun τ => God b (C.ch p₀.1 (p₀.2 + τ * d₀)) (V τ) Φ) ∧
    WhittakerPairFamily₂ C (!b) (fun a => L.du (p a.rev)) (fun a => -d a.rev) (fun τ => contragredientWhittaker (f τ)) (fun τ => contragredientWhittaker (V τ)) ∧
    (∀ x, WhittakerPairFamily₂ C b p d (fun τ => rt x (f τ)) fun τ => rt x (V τ)) ∧ (∀ c : ℂ, WhittakerPairFamily₂ C b p d (fun τ => c • f τ) fun τ => c • V τ) ∧
    ∀ f' V', WhittakerPairFamily₂ C b p d f' V' → WhittakerPairFamily₂ C b p d (fun τ => f τ + f' τ) fun τ => V τ + V' τ
def TowersNotOrthogonalToDual : Prop := AllL fun 𝕜 _ C L => ∀ b n (p : Fin n → PP C) (d : Fin n → ℝ) (D : Fn 𝕜 n), StrictAnti d →
  IsLowerBorelSection (fun a x => (inducingCharacterOnLine C p d 0 a x)⁻¹) D → D ≠ 0 → ∃ f V, WhittakerPairFamily₂ C b p d f V ∧ Tow C b n (List.ofFn p) (V 0) ∧
    ∫ k : MaximalCompactGL 𝕜 n, D k * f 0 k ∂hm _ ≠ 0
def LocalTheoremPadded : Prop := AllL fun 𝕜 _ C L => ∀ (S : BlockSystem L) (A B : List S.β) (m d : ℕ) (q : ℕ → PP C) (s₀ : ℂ), S.IsLanglandsOrdered A → S.IsLanglandsOrdered B →
  (A.flatMap S.lay).length = m + d + 1 → (B.flatMap S.lay).length = m → (∀ j, ∀ p ∈ A.flatMap S.lay, (s₀ + p.2 + (q j).2).im ≠ 0) →
  ∃ (W : Fn 𝕜 (m + d + 1)) (w : Fn 𝕜 m) (Φ : Tw 𝕜), IsTowerPairFamilyValue C true _ (A.flatMap S.lay) W ∧ IsTowerPairFamilyValue C false _ (B.flatMap S.lay) w ∧
    Pol s₀ (S.tot A B s₀) (AdjacentRankRankinSelbergIntegral · W (characterPadding C q w (fun j => Φ j) d))
structure LocalRelationHypotheses {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (C : CF 𝕜) (b : Bool) (p : Fin n → PP C) (d : Fin n → ℝ)
    (𝒞 : Submodule ℂ ((ℂ → Fn 𝕜 n) × (ℂ → Fn 𝕜 n))) (lam : Fn 𝕜 n → G 𝕜 n → ℂ) : Prop where
  anti : StrictAnti d
  pf : ∀ φ ∈ 𝒞, WhittakerPairFamily₂ C b p d φ.1 φ.2 ∧ Continuous (lam (φ.2 0))
  lin : ∀ φ ∈ 𝒞, ∀ φ' ∈ 𝒞, ∀ (c : ℂ) x, lam (φ.2 0 + c • φ'.2 0) x = lam (φ.2 0) x + c * lam (φ'.2 0) x
  one : ∃ φ ∈ 𝒞, lam (φ.2 0) 1 ≠ 0
  nz : ∀ D : Fn 𝕜 n, IsLowerBorelSection (fun a x => (inducingCharacterOnLine C p d 0 a x)⁻¹) D → D ≠ 0 → ∃ φ ∈ 𝒞, ∫ k : MaximalCompactGL 𝕜 n, D k * φ.1 0 k ∂hm _ ≠ 0
def LkO {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (𝒞 : Submodule ℂ ((ℂ → Fn 𝕜 n) × (ℂ → Fn 𝕜 n))) (lam : Fn 𝕜 n → G 𝕜 n → ℂ) (W : Fn 𝕜 n) : Prop :=
  ∃ φ ∈ 𝒞, ∃ κ : Fn 𝕜 n, Continuous κ ∧ HasCompactSupport κ ∧ ∫ x, κ x * lam (φ.2 0) x ∂μG 𝕜 n ≠ 0 ∧ W = RightConvolution₅ κ (φ.2 0)
def oth {m : ℕ} (k : Fin m → ℕ) (i : Fin m) : Fin m :=
  if h : 0 < k i ∧ i.val + 1 < m then ⟨i.val + 1, h.2⟩ else ArchimedeanWhittakerTheory.R.st k i
def wr {m : ℕ} (e k : Fin m → ℕ) (c : Fin m → ℂ) (i : Fin m) : ℕ × ℂ := (e (oth k i), c (ArchimedeanWhittakerTheory.R.st k i) - ArchimedeanWhittakerTheory.R.off k i)
open RankinSelbergTheory ArchimedeanWhittakerTheory.R CyclicBaseChange.C in
def LinkT : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (b : Bool) (CR : CF ℝ) (eR : ℕ → CR.I)
  (CC : CF ℂ) (eC : ℤ → CC.I), 0 < n → π.Unitary → (∀ i u, CR.ch (eR i) u = chR i u) → (∀ i u, CC.ch (eC i) u = chC i u) →
  ∃ (e : RP K → Fin n → ℕ) (l : CP K → Fin n → ℤ) (k : RP K → Fin n → ℕ) (c : ArchimedeanWhittakerTheory.Par K n), IsDiscreteSeriesBlockData k ∧ BlockParityCondition e k ∧ Ord k c ∧ HasSmallRealParts (1 / 2) k c ∧
    (∀ v, π.parR v = blockRealParameter (e v) (k v) (c.1 v)) ∧ (∀ v, π.parC v = prC (l v) (c.2 v)) ∧
    ∀ (dR : RP K → Fin n → ℝ) (𝒞R : RP K → Submodule ℂ ((ℂ → Fn ℝ n) × (ℂ → Fn ℝ n))) (lamR : RP K → Fn ℝ n → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ)
      (dC : CP K → Fin n → ℝ) (𝒞C : CP K → Submodule ℂ ((ℂ → Fn ℂ n) × (ℂ → Fn ℂ n))) (lamC : CP K → Fn ℂ n → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ),
      (∀ v, LocalRelationHypotheses CR b (fun i => (eR (wr (e v) (k v) (c.1 v) i).1, (wr (e v) (k v) (c.1 v) i).2)) (dR v) (𝒞R v) (lamR v)) →
      (∀ v, LocalRelationHypotheses CC b (fun i => (eC (l v i), c.2 v i)) (dC v) (𝒞C v) (lamC v)) →
      ∃ W W', (∀ v, LkO (𝒞R v) (lamR v) (W v)) ∧ (∀ v, LkO (𝒞C v) (lamC v) (W' v)) ∧ Fac b π (archimedeanPureTensor W W')
open CyclicBaseChange.C in
def RealBlockData : Prop := ∃ (C : CF ℝ) (eR : ℕ → C.I) (L : LF C) (S : BlockSystem L), (∀ i u, C.ch (eR i) u = chR i u) ∧
  ∃ bl : ∀ {m : ℕ}, (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℂ) → List S.β, ∀ (m : ℕ) (e k : Fin m → ℕ) (c : Fin m → ℂ), UnitaryWhittaker.GammaStripBound.HasDisjointPairBlocksAt k →
    (∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → (e i + e j + k i + 1) % 2 = 0) →
    (bl e k c).flatMap S.lay = List.ofFn (fun i => (eR (wr e k c i).1, (wr e k c i).2)) ∧
    ((Antitone fun i => (c (ArchimedeanWhittakerTheory.R.st k i)).re) → (∀ i, |(c (ArchimedeanWhittakerTheory.R.st k i)).re| < 1 / 2) → S.IsLanglandsOrdered (bl e k c)) ∧
    ∀ (m' : ℕ) (e' k' : Fin m' → ℕ) (c' : Fin m' → ℂ), UnitaryWhittaker.GammaStripBound.HasDisjointPairBlocksAt k' →
      (∀ i j : Fin m', 0 < k' i → j.val = i.val + 1 → (e' i + e' j + k' i + 1) % 2 = 0) →
      ∀ s, analyticOrderAt (iLR (blockRealParameter e k c) (blockRealParameter e' k' c')) s = S.tot (bl e k c) (bl e' k' c') s
open CyclicBaseChange.C in
def ComplexBlockData : Prop := ∃ (C : CF ℂ) (eC : ℤ → C.I) (L : LF C) (S : BlockSystem L), (∀ i u, C.ch (eC i) u = chC i u) ∧
  ∃ bl : ∀ {m : ℕ}, (Fin m → ℤ) → (Fin m → ℂ) → List S.β, ∀ (m : ℕ) (l : Fin m → ℤ) (z : Fin m → ℂ),
    (bl l z).flatMap S.lay = List.ofFn (fun i => (eC (l i), z i)) ∧
    ((Antitone fun i => (z i).re) → (∀ i, |(z i).re| < 1 / 2) → S.IsLanglandsOrdered (bl l z)) ∧
    ∀ (m' : ℕ) (l' : Fin m' → ℤ) (z' : Fin m' → ℂ) s, analyticOrderAt (iLC (prC l z) (prC l' z')) s = S.tot (bl l z) (bl l' z') s
end FontaineMazurTheory.Z
