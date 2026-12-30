import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R
section
variable (e : El) {K J : Type} [Finite K] [Finite J]
def El.R2 (x : X K) (u : K) : Set (G (MM K)) := e.w '' (profinitePathMap (fb x u) '' ProfiniteFundamentalGroup (fb0 x u))
def El.pr {S : Type} [TopologicalSpace S] (a : C(S, X K)) (b : C(S, X J)) (p : G S) : G (MM K) × G (MM J) := (e.w (profinitePathMap a p), e.w (profinitePathMap b p))
def El.AuxiliaryPairRelation (x : X K) (y : X J) (Γ : Set (G (MM K) × G (MM J))) : Set (G (MM K) × G (MM J)) :=
  {q | q.1 ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ q.2 ∈ ProfiniteFundamentalGroup (e.Wm J y) ∧ profinitePathMap (fg .inl) q.1 = profinitePathMap (fg .inl) q.2 ∧ ∀ g ∈ Γ, q * g * q⁻¹ ∈ Γ ∧ q⁻¹ * g * q ∈ Γ}
def t2 (B : Fam) (c q : G (MM K) × G (MM J)) : G (MM K) × G (MM J) := (tr B c.1 c.1 q.1, tr B c.2 c.2 q.2)
def m2 (B : Fam) (c q : G (MM K) × G (MM J)) : G (MM K) × G (MM J) := (mv B c.1 q.1 q.1, mv B c.2 q.2 q.2)
def El.Inv (n : ℕ) (a : C(X Unit, X K)) : Prop := (∀ z z', (a z).1.1 = z.1.1 ∧ (z.1.2 = z'.1.2 → (a z).1.2 = (a z').1.2)) ∧
  ∀ z z' g t, IsCongruentDeckData n g t → IsDeckRelated z z' g 1 t → e.Wm K (a z') = e.Wm K (a z)
end
def FixedUniformizationData.T {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] (x : X K) (c : G (MM K)) : Prop := f.E x c ∧ ∀ y ∈ f.ModuliLoopsAtRest x, tr B c c y ∈ f.ModuliLoopsAtRest x
abbrev i1 : C(X Unit, X Unit) := ContinuousMap.id _
def ProfiniteCompactness : Prop := ∀ (A C Q : Type) [Group A] [TopologicalSpace A] [IsProfiniteGroup A] [TopologicalSpace C] (S : Set C) (F : Q → C → A) (N : Set A),
  IsCompact S → (∀ q, Continuous (F q)) → IsClosed N → (∀ U : OpenNormalSubgroup A, ∃ c ∈ S, ∀ q, ∃ y ∈ N, y⁻¹ * F q c ∈ U) →
  ∃ c ∈ S, ∀ q, F q c ∈ N
def E0 : Prop := ∀ (e : El) (K : Type) [Finite K] (x x' : X K),
  (x.1.1 = x'.1.1 → ∀ p ∈ P x x', profinitePathMap (fg .inl) (e.w p) = 1) ∧ (∀ z : X Unit, e.w '' ProfiniteFundamentalGroup z = e.R2 z () ∧ profinitePathMap (fb z ()) '' ProfiniteFundamentalGroup (fb0 z ()) = ProfiniteFundamentalGroup z) ∧
  ∀ (K' : Type) [Finite K'] (j : K' ↪ K), ∃ s : C(X K, X K'), (∀ z, Sub j z (s z)) ∧ (fg (sb j)).comp (e.Wm K) = (e.Wm K').comp s
def E1 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (x : X K), IsCompact {c | f.E x c} ∧ ∀ c, f.E x c →
  (∀ x', x'.1.1 = I → ∀ p ∈ P x x', ∀ p' ∈ P x x', f.E x' (mv B c (f.w p) (f.w p'))) ∧
  (∀ (K' : Type) [Finite K'] (j : K' ↪ K) x' c', Sub j x x' → c' ∈ ProfiniteFundamentalGroup (f.Wm K' x') → GaugeLiesOver B (sb j) (f.Wm K x) c c' → f.E x' c') ∧
  (∀ u, Set.BijOn (tr B c c) (f.R2 x u) (f.R2 x u)) ∧ (∀ c', f.E x c' → profinitePathMap (fg .inl) (c' * c⁻¹) = 1) ∧
  ∀ u c', f.E x c' → IsPointPushingLoop (f.Wm K x) (.inr u) (c' * c⁻¹) → c' * c⁻¹ ∈ f.R2 x u
def N1 : Prop := ∀ (e : El) (K J S : Type) [Finite K] [Finite J] [TopologicalSpace S] (a : C(S, X K)) (b : C(S, X J)) (s : S),
  (∀ z, (a z).1.1 = (b z).1.1) → IsClosed (e.AuxiliaryPairRelation (a s) (b s) (e.pr a b '' ProfiniteFundamentalGroup s)) ∧ e.pr a b '' ProfiniteFundamentalGroup s ⊆ e.AuxiliaryPairRelation (a s) (b s) (e.pr a b '' ProfiniteFundamentalGroup s) ∧
  ((∀ y, (1, y) ∈ e.pr a b '' ProfiniteFundamentalGroup s → y = 1) →
    (∀ y ∈ ProfiniteFundamentalGroup (e.Wm J (b s)), profinitePathMap (fg .inl) y = 1 → (∀ q ∈ e.pr a b '' ProfiniteFundamentalGroup s, Commute y q.2) → y = 1) →
    ∀ q ∈ e.AuxiliaryPairRelation (a s) (b s) (e.pr a b '' ProfiniteFundamentalGroup s), ∀ q' ∈ e.AuxiliaryPairRelation (a s) (b s) (e.pr a b '' ProfiniteFundamentalGroup s), q.1 = q'.1 → q = q')
def LiftingLoopSubgroup : Prop := ∀ (e : El) (K Y : Type) [Finite K] [TopologicalSpace Y] (x : X K) (u : K) (ψ : C(MovingPointFibre x u, Y)) (n : ℕ), 0 < n →
  (∀ y y' : MovingPointFibre x u, Lat (2 * n) (y.1.1.2 u - y'.1.1.2 u) → ψ y = ψ y') → ∀ r ∈ ProfiniteFundamentalGroup (fb0 x u), e.w (profinitePathMap (fb x u) r) = 1 → profinitePathMap ψ r = 1
def MeridianAtTwoTorsion : Prop := ∀ (e : El) (K : Type) [Finite K] (c : K → V) (ρ : K → ℝ) (i : K) (k : Fin 3), Lat 2 (c i - ep k) → ρ i ≠ 0 →
  IsAdmissibleTuple (fun j : {j // j ≠ i} => c j) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ : C(unitInterval, X K),
    (∀ s, (γ s).1.1 = I ∧ ∀ j, (γ s).1.2 j = c j + ρ j • rot (2 * Real.pi * s) (dg ε)) →
    ∃ T, IsClusterTwist {.inr i, .inl k} (e.Wm K (γ 0)) T ∧ e.w (curveClass₂ γ) = T ^ 2
def AffineFamilyLabelCondition : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] (x : X K) (u : K) (b : C(MovingPointFibre x u, X J)) (c : J → V) (ρ : J → ℝ) (rk : J → ℕ),
  x.1.1 = I → (∀ y, (b y).1.1 = I ∧ ∀ j, (b y).1.2 j = c j + ρ j • y.1.1.2 u) → Function.Injective rk →
  (∀ i, ρ i ≠ 0 ∧ ∀ k : Fin 3, k ≠ 0 → ∃ v, c i + ρ i • v = ep k ∧ IsAdmissibleTuple fun j : {j // rk j < rk i} => c j + ρ j • v) →
  ∀ y ∈ ProfiniteFundamentalGroup (e.Wm J (b (fb0 x u))), profinitePathMap (fg .inl) y = 1 → (∀ r ∈ ProfiniteFundamentalGroup (fb0 x u), Commute y (e.w (profinitePathMap b r))) → y = 1
def Den {K : Type} (n : ℕ) (ρ : K → ℚ) : Prop := 0 < n ∧ ∀ i, ∃ a : ℤ, ρ i * n = a
def UniformizationBaseFact : Prop := ∀ (e : El) (K : Type) [Finite K] (ρ : K ↪ ℚ), Adm ρ → (∃ φ, IsRationalMultipleMap ρ φ) ∧ (∃ n, Den n ρ) ∧
  ∀ φ n, IsRationalMultipleMap ρ φ → Den n ρ → e.Inv (3 * n) φ ∧ e.Inv (3 * n) i1
def DiscreteLoopModuloOpen : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] (a : C(X Unit, X K)) (b : C(X Unit, X J)) (n q : ℕ) (x : X Unit)
  (U : OpenNormalSubgroup (G (MM K) × G (MM J))), 0 < n → e.Inv n a → e.Inv n b → q.Prime → 2 * n * U.toSubgroup.index < q →
  (∀ k, ∃ c : ℤ, ¬ (q : ℤ) ∣ c ∧ x.1.2 () k = c / q) → ∀ r ∈ ProfiniteFundamentalGroup x, ∃ γ y, e.IsModuliLoopAtRest γ (a x) y.1 ∧ e.IsModuliLoopAtRest γ (b x) y.2 ∧ y⁻¹ * e.pr a b r ∈ U
def RestLoopsTwoTuples : Prop := ∀ m B (f : FixedUniformizationData m B) (K J : Type) [Finite K] [Finite J] (x : X K) (y : X J) c (N : Set (G (MM K) × G (MM J))),
  (∀ i n, ∃ q : ℚ, x.1.2 i n = q) → (∀ i n, ∃ q : ℚ, y.1.2 i n = q) → f.T x c.1 → f.T y c.2 → IsClosed N →
  (∀ γ q, f.IsModuliLoopAtRest γ x q.1 → f.IsModuliLoopAtRest γ y q.2 → q ∈ N) → ∀ γ q, f.IsModuliLoopAtRest γ x q.1 → f.IsModuliLoopAtRest γ y q.2 → t2 B c q ∈ N
def DeckMapNormalisation1 : Prop := ∀ (e : El) (K : Type) [Finite K] (ρ : K ↪ ℚ) φ n, Adm ρ → IsRationalMultipleMap ρ φ → Den n ρ → ∀ᶠ q : ℕ in atTop, q.Prime →
  ∀ x : X Unit, x.1.2 () = dg (2 * n / q) → ∀ γ y, e.IsModuliLoopAtRest γ x y.1 → e.IsModuliLoopAtRest γ (φ x) y.2 → y ∈ e.AuxiliaryPairRelation x (φ x) (e.pr i1 φ '' ProfiniteFundamentalGroup x)
def OpenSubgroupApproximation1 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (ρ : K ↪ ℚ) φ n (U : OpenNormalSubgroup (G (MM Unit) × G (MM K))),
  Adm ρ → IsRationalMultipleMap ρ φ → Den n ρ → ∀ᶠ q : ℕ in atTop, q.Prime → ∀ x : X Unit, x.1.2 () = dg (2 * n / q) → ∀ c, f.T x c.1 → f.T (φ x) c.2 →
    ∀ p ∈ P x f.xs, ∀ r ∈ ProfiniteFundamentalGroup f.xs, ∃ y ∈ f.AuxiliaryPairRelation f.xs (φ f.xs) (f.pr i1 φ '' ProfiniteFundamentalGroup f.xs), y⁻¹ * t2 B (m2 B c (f.pr i1 φ p)) (f.pr i1 φ r) ∈ U
def UniformizationAuxiliaryFact : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (ρ : K ↪ ℚ) φ c, Adm ρ → IsRationalMultipleMap ρ φ → f.E f.xs c.1 → f.E (φ f.xs) c.2 →
  (∀ r ∈ ProfiniteFundamentalGroup f.xs, t2 B c (f.pr i1 φ r) ∈ f.AuxiliaryPairRelation f.xs (φ f.xs) (f.pr i1 φ '' ProfiniteFundamentalGroup f.xs)) →
  ∃ r ∈ ProfiniteFundamentalGroup f.xs, c.1 = f.w r * f.ct ∧ f.SectionGaugeCondition φ ((f.w (profinitePathMap φ r))⁻¹ * c.2)
def PS : Prop := ∀ m B (f : FixedUniformizationData m B) (K K' : Type) [Finite K] [Finite K'] (j : K' ↪ K) (ρ : K ↪ ℚ) φ φ' c c', Adm ρ → IsRationalMultipleMap ρ φ →
  IsRationalMultipleMap (j.trans ρ) φ' → f.SectionGaugeCondition φ c → f.SectionGaugeCondition φ' c' → GaugeLiesOver B (sb j) (f.Wm K (φ f.xs)) c c'
structure RationalFamilyMaps (K J : Type) where
  ρ : Option K ↪ ℚ
  α : J → ℚ
  β : J → ℚ
  η : J ↪ ℚ
  ω : C(RationalTupleSpace ρ, X Unit)
  χ : C(RationalTupleSpace ρ, X (Option K))
  Ψ : C(RationalTupleSpace ρ, X J)
  ψ : ∀ z : RationalTupleSpace ρ, C(MovingPointFibre z.1.2 none, X J)
  n : ℕ
  two : Two ρ α β η
  den : Den n ρ ∧ Den n α ∧ Den n β
  h : ∀ z, ω z = z.1.1 ∧ χ z = z.1.2 ∧ IsPs α β z.1.1 z.1.2 (ψ z) ∧ Ψ z = ψ z (fb0 _ _)
def RationalFamilyMaps.RationalFamilyAuxRelation {K J : Type} [Finite K] [Finite J] (a : RationalFamilyMaps K J) (e : El) (z : RationalTupleSpace a.ρ) := e.AuxiliaryPairRelation z.1.2 (a.Ψ z) (e.FibreMapGraph _ (a.ψ z))
def RationalFamilyMaps.RationalFamilyCondition {K J : Type} (a : RationalFamilyMaps K J) (q q' : ℕ) (z : RationalTupleSpace a.ρ) : Prop :=
  z.1.1.1.1 = I ∧ z.1.1.1.2 () = dg (2 * a.n / q) ∧ z.1.2.1.2 none = v0 + dg (2 * a.n / q')
def Y0 : Prop := ∀ (K J : Type) [Finite K] [Finite J] (ρ : Option K ↪ ℚ) (α β : J → ℚ) (η : J ↪ ℚ), Two ρ α β η →
  PathConnectedSpace (RationalTupleSpace ρ) ∧ ∃ a : RationalFamilyMaps K J, a.ρ = ρ ∧ a.α = α ∧ a.β = β ∧ a.η = η
def Y1 : Prop := ∀ (K : Type) [Finite K] (ρ : Option K ↪ ℚ) (k : ∀ z : RationalTupleSpace ρ, C(MovingPointFibre z.1.2 none, RationalTupleSpace ρ)), (∀ z y, (k z y).1 = (z.1.1, y.1)) →
  ∀ z z' : RationalTupleSpace ρ, ∀ p ∈ P z z', ∀ r ∈ ProfiniteFundamentalGroup (fb0 z.1.2 none), ∃ r' ∈ ProfiniteFundamentalGroup (fb0 z'.1.2 none), p * profinitePathMap (k z) r * p⁻¹ = profinitePathMap (k z') r'
def Y2 : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] (a : RationalFamilyMaps K J), ∃ z, ∀ y ∈ ProfiniteFundamentalGroup (e.Wm J (a.Ψ z)),
  profinitePathMap (fg .inl) y = 1 → (∀ q ∈ e.FibreMapGraph _ (a.ψ z), Commute y q.2) → y = 1
def MovingPointDivisionMap : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] (a : RationalFamilyMaps K J), ∀ᶠ q : ℕ in atTop, q.Prime → ∀ᶠ q' : ℕ in atTop, q'.Prime →
  ∃ (κ : C(X Unit, RationalTupleSpace a.ρ)) (x : X Unit), a.RationalFamilyCondition q q' (κ x) ∧ e.Inv (3 * q * a.n) (a.χ.comp κ) ∧ e.Inv (3 * q * a.n) (a.Ψ.comp κ) ∧
    (∀ k, ∃ c : ℤ, ¬ (q' : ℤ) ∣ c ∧ x.1.2 () k = c / q') ∧ e.pr (a.χ.comp κ) (a.Ψ.comp κ) '' ProfiniteFundamentalGroup x = e.FibreMapGraph _ (a.ψ (κ x))
def DeckMapNormalisation2 : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] [Nonempty J] (a : RationalFamilyMaps K J), ∀ᶠ q : ℕ in atTop, q.Prime → ∀ᶠ q' : ℕ in atTop, q'.Prime →
  ∀ z, a.RationalFamilyCondition q q' z → ∀ γ y, e.IsModuliLoopAtRest γ z.1.2 y.1 → e.IsModuliLoopAtRest γ (a.Ψ z) y.2 → y ∈ a.RationalFamilyAuxRelation e z
def OpenSubgroupApproximation2 : Prop := ∀ m B (f : FixedUniformizationData m B) (K J : Type) [Finite K] [Finite J] [Nonempty J] (a : RationalFamilyMaps K J) (z0 : RationalTupleSpace a.ρ)
  (U : OpenNormalSubgroup (G (MM (Option K)) × G (MM J))), z0.1.1 = f.xs → ∀ᶠ q : ℕ in atTop, q.Prime → ∀ᶠ q' : ℕ in atTop, q'.Prime →
  ∃ z, a.RationalFamilyCondition q q' z ∧ ∀ c, f.T z.1.2 c.1 → f.T (a.Ψ z) c.2 → ∀ p ∈ P z z0, ∀ r ∈ f.FibreMapGraph _ (a.ψ z0),
    ∃ y ∈ a.RationalFamilyAuxRelation f.toEl z0, y⁻¹ * t2 B (m2 B c (f.pr a.χ a.Ψ p)) r ∈ U
def ApproximationLimit : Prop := ∀ m B (f : FixedUniformizationData m B) (K J : Type) [Finite K] [Finite J] [Nonempty J] (a : RationalFamilyMaps K J) (z0 : RationalTupleSpace a.ρ) φ0, z0.1.1 = f.xs →
  IsRationalMultipleMap (Function.Embedding.some.trans a.ρ) φ0 → ∃ c d, f.E f.xs c.1 ∧ f.E (φ0 f.xs) c.2 ∧ f.E z0.1.2 d.1 ∧ f.E (a.Ψ z0) d.2 ∧
    GaugeLiesOver B (sb .some) (f.Wm _ z0.1.2) d.1 c.2 ∧ (∀ r ∈ ProfiniteFundamentalGroup f.xs, t2 B c (f.pr i1 φ0 r) ∈ f.AuxiliaryPairRelation f.xs (φ0 f.xs) (f.pr i1 φ0 '' ProfiniteFundamentalGroup f.xs)) ∧
    ∀ r ∈ f.FibreMapGraph _ (a.ψ z0), t2 B d r ∈ a.RationalFamilyAuxRelation f.toEl z0
def cm (c : ℂ) (v : V) : V := ![(c * zz Complex.I v).im, (c * zz Complex.I v).re]
def BU : Prop := ∀ (e : El) (K Z : Type) [Finite K] [TopologicalSpace Z] [CompactSpace Z] (u : C(Z, PlaneConfiguration K)), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
  ∃ (a : C(Z, X K)) (H : C(unitInterval × Z, M K)), (∀ z, (a z).1.1 = I ∧ ∀ i, (a z).1.2 i = v0 + cm ((u z).1 i) (dg ε)) ∧
    Rep H fun w i => if w.1 = 0 then (u w.2).1 i else e.W I (v0 + cm ((u w.2).1 i) (dg (w.1 * ε)))
def Ray (e : El) {K : Type} (ρ : K ↪ ℚ) (ε : ℝ) (δ : G (M K)) : Prop :=
  Cv (fun s i => if s = 1 then (ρ i : ℂ) else e.W I (v0 + (ρ i : ℝ) • dg ((1 - s) * ε))) δ
def FixedUniformizationData.RationalTupleGaugeCondition {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] (ρ : K ↪ ℚ) (d : G (M K)) : Prop := ∃ φ c d0 δ, IsRationalMultipleMap ρ φ ∧ f.SectionGaugeCondition φ c ∧
  d0 ∈ ProfiniteFundamentalGroup (fg .inr (f.Wm K (φ f.xs))) ∧ GaugeLiesOver B .inr (f.Wm K (φ f.xs)) c d0 ∧ Ray f.toEl ρ (1 / 2) δ ∧ d = mv B d0 δ δ
def S1 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (ρ : K ↪ ℚ), Adm ρ → (∃ d, f.RationalTupleGaugeCondition ρ d) ∧ ∀ d, f.RationalTupleGaugeCondition ρ d → d ∈ ProfiniteFundamentalGroup (pt q0 ρ) ∧
  ∀ (K' : Type) [Finite K'] (j : K' ↪ K) d', f.RationalTupleGaugeCondition (j.trans ρ) d' → GaugeLiesOver B j (pt q0 ρ) d d'
def S2 : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] [Nontrivial K] (a : RationalFamilyMaps K J) (z : RationalTupleSpace a.ρ) φ δ δ'
  (l : C(PuncturedLine (cf q0 (Function.Embedding.some.trans a.ρ)), M J)) (x : PuncturedLine (cf q0 (Function.Embedding.some.trans a.ρ))),
  IsRationalMultipleMap a.ρ φ → z.1.2 = φ z.1.1 → z.1.1.1.1 = I → z.1.1.1.2 () = dg (1 / 2) → Ray e a.ρ (1 / 2) δ → Ray e a.η (1 / 2) δ' →
  Rep l (fun w j => a.α j * w.1 + a.β j) → x.1 = q0 (a.ρ none) → ∃ t ∈ ProfiniteFundamentalGroup z.1.1, (∃ T, e.IsHalfTurnLoop 1 z.1.1 T ∧ e.w t = T ^ 2) ∧
    IsClusterTwist (Set.range Sum.inr) (e.Wm _ z.1.2) (e.w (profinitePathMap φ t)) ∧ ∀ r ∈ ProfiniteFundamentalGroup x, ∃ q ∈ e.FibreMapGraph _ (a.ψ z), Commute q.1 (e.w (profinitePathMap φ t)) ∧
      δ * profinitePathMap (fg .inr) q.1 * δ⁻¹ = profinitePathMap (inc _) r ∧ δ' * profinitePathMap (fg .inr) q.2 * δ'⁻¹ = profinitePathMap l r
def L1 : Prop := BaseFacts → ProfiniteCompactness ∧ E0
def L2 : Prop := BaseFacts → ForgetTransportLiftCompatibility → E0 → E1 ∧ N1
def L3 : Prop := BaseFacts → LiftingLoopSubgroup
def L4 : Prop := BaseFacts → MeridianAtTwoTorsion
def L5 : Prop := BaseFacts → E0 → MeridianAtTwoTorsion → AffineFamilyLabelCondition
def L6 : Prop := BaseFacts → E0 → LiftingLoopSubgroup → AffineFamilyLabelCondition → UniformizationBaseFact → UniformizationStatementC
def L7 : Prop := BaseFacts → IteratedPathPower → SectionsOverOpenSubgroups → DiscreteLoopModuloOpen ∧ RestLoopsTwoTuples
def L8 : Prop := BaseFacts → E0 → DeckMapNormalisation1
def L9 : Prop := BaseFacts → E0 → N1 → UniformizationBaseFact → DiscreteLoopModuloOpen → RestLoopsTwoTuples → DeckMapNormalisation1 → OpenSubgroupApproximation1
def UniformizationLemma10 : Prop := BaseFacts → E0 → E1 → N1 → UniformizationStatementC → UniformizationAuxiliaryFact
def UniformizationLemma11 : Prop := BaseFacts → ProfiniteCompactness → E0 → E1 → N1 → UniformizationBaseFact → UniformizationStatementC → UniformizationStatementB → OpenSubgroupApproximation1 → UniformizationAuxiliaryFact → UniformizationStatementD ∧ PS
def UniformizationLemma12 : Prop := BaseFacts → UniformizationBaseFact → Y0 ∧ Y1
def UniformizationLemma13 : Prop := BaseFacts → UniformizationBaseFact → Y0 → AffineFamilyLabelCondition → Y2
def UniformizationLemma14 : Prop := BaseFacts → E0 → LiftingLoopSubgroup → Y0 → Y1 → Y2 → GraphTransport₂
def UniformizationLemma15 : Prop := BaseFacts → E0 → UniformizationBaseFact → MovingPointDivisionMap
def UniformizationLemma16 : Prop := BaseFacts → E0 → GraphTransport₂ → DeckMapNormalisation2
def UniformizationLemma17 : Prop := BaseFacts → E0 → N1 → GraphTransport₂ → DiscreteLoopModuloOpen → RestLoopsTwoTuples → MovingPointDivisionMap → DeckMapNormalisation2 → OpenSubgroupApproximation2
def UniformizationLemma18 : Prop := BaseFacts → ProfiniteCompactness → E0 → E1 → N1 → Y0 → UniformizationStatementB → OpenSubgroupApproximation1 → OpenSubgroupApproximation2 → ApproximationLimit
def UniformizationLemma19 : Prop := BaseFacts → E0 → E1 → N1 → UniformizationBaseFact → Y0 → GraphTransport₂ → UniformizationStatementD → PS → UniformizationAuxiliaryFact → ApproximationLimit → UniformizationStatementE
def UniformizationLemma20 : Prop := BaseFacts → E0 → UniformizationBaseFact → UniformizationStatementD → PS → BU → S1
def UniformizationLemma21 : Prop := BaseFacts → E0 → GraphTransport₂ → BU → S2
def UniformizationLemma22 : Prop := BaseFacts → E0 → E1 → ForgetTransportLiftCompatibility → Y0 → ForgetOuterInjectiveOnFixed → GraphTransport₂ → UniformizationStatementE → S1 → S2 → RationalSections
theorem rationalSections_of_uniformizationLemmas (l : BaseFacts) (k : ForgetTransportLiftCompatibility) (w : IteratedPathPower) (j : SectionsOverOpenSubgroups) (t : UniformizationStatementB) (v : ForgetOuterInjectiveOnFixed) (p0 : UniformizationBaseFact) (bu : BU) (h1 : L1) (h2 : L2) (h3 : L3) (h4 : L4) (h5 : L5)
    (h6 : L6) (h7 : L7) (h8 : L8) (h9 : L9) (h10 : UniformizationLemma10) (h11 : UniformizationLemma11) (h12 : UniformizationLemma12) (h13 : UniformizationLemma13) (h14 : UniformizationLemma14) (h15 : UniformizationLemma15) (h16 : UniformizationLemma16)
    (h17 : UniformizationLemma17) (h18 : UniformizationLemma18) (h19 : UniformizationLemma19) (h20 : UniformizationLemma20) (h21 : UniformizationLemma21) (h22 : UniformizationLemma22) : RationalSections := by
  obtain ⟨c7, e0⟩ := h1 l; obtain ⟨e1, n1⟩ := h2 l k e0; have cv := h3 l; have za := h5 l e0 (h4 l)
  have rz := h6 l e0 cv za p0; obtain ⟨wk, jk⟩ := h7 l w j; have a1 := h9 l e0 n1 p0 wk jk (h8 l e0)
  have f1 := h10 l e0 e1 n1 rz; obtain ⟨rp, ps⟩ := h11 l c7 e0 e1 n1 p0 rz t a1 f1; obtain ⟨y0, y1⟩ := h12 l p0
  have ry := h14 l e0 cv y0 y1 (h13 l p0 y0 za); have a2 := h17 l e0 n1 ry wk jk (h15 l e0 p0) (h16 l e0 ry)
  exact h22 l e0 e1 k y0 v ry (h19 l e0 e1 n1 p0 y0 ry rp ps f1 (h18 l c7 e0 e1 n1 y0 t a1 a2)) (h20 l e0 p0 rp ps bu) (h21 l e0 ry bu)
end R
end PadicSections.GrothendieckTeichmullerTheory
