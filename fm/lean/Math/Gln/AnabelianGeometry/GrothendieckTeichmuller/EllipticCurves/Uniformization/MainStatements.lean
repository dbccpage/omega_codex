import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R
instance instFactPrimeValNat_anabelianGeometry (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
abbrev ProfiniteIntegerRing₂ : Type := (p : Nat.Primes) → ℤ_[p]
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ProfiniteIntegerRing₂
abbrev M3 : Type := Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ProfiniteIntegerRing₂
def aff (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂) : M3 := fromBlocks g 0 (of fun _ => t) 1
def IsAdmissibleTuple {K : Type} (A : K → V) : Prop :=
  (∀ i, ¬ Lat 1 (A i)) ∧ ∀ i j, i ≠ j → ¬ Lat 2 (A i - A j) ∧ ¬ Lat 2 (A i + A j)
abbrev X (K : Type) : Type := {x : ℍ × (K → V) // IsAdmissibleTuple x.2}
abbrev MM (K : Type) : Type := M (Fin 3 ⊕ K)
def IsDeckRelated {K : Type} (x y : X K) (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) : Prop :=
  G2 g ∧ x.1.1 = g • y.1.1 ∧ ∀ i, y.1.2 i = ((s i : ℤ) : ℝ) • rm (x.1.2 i) g + fun k => ((2 * t i k : ℤ) : ℝ)
structure Cov (W : ℍ → V → ℂ) (Wm : ∀ (K : Type) [Finite K], C(X K, MM K)) : Prop where
  rep : ∀ (K : Type) [Finite K], Rep (Wm K) fun x => Sum.elim (fun k => W x.1.1 (ep k)) fun i => W x.1.1 (x.1.2 i)
  cov : ∀ (K : Type) [Finite K], IsCoveringMap (Wm K) ∧ Function.Surjective (Wm K) ∧ PathConnectedSpace (X K)
  fib : ∀ (K : Type) [Finite K] (x y : X K), Wm K x = Wm K y ↔ ∃ g s t, IsDeckRelated x y g s t
def PillowcaseMapIsQuotient : Prop := ∀ W, PillowcaseCoordinate W → PillowcaseLambda W → ∃ Wm, Cov W Wm
structure El where
  W : ℍ → V → ℂ
  Wm : ∀ (K : Type) [Finite K], C(X K, MM K)
  om : ∀ {K : Type} [Finite K], X K → K → G (MM K) → M3
  a4 : M (Fin 3)
  pillowcaseCoordinate₂ : PillowcaseCoordinate W
  cov : Cov W Wm
  h4 : ∀ (K : Type) [Finite K] (x : X K), x.1.1 = I → fg .inl (Wm K x) = a4
  omega_compatibility : ∀ (K : Type) [Finite K] (x : X K) i, ContinuousOn (om x i) (ProfiniteFundamentalGroup (Wm K x)) ∧
    ∀ a ∈ ProfiniteFundamentalGroup (Wm K x), ∀ b ∈ ProfiniteFundamentalGroup (Wm K x), om x i (a * b) = om x i a * om x i b
  auxiliaryActionDatum : ∀ (K : Type) [Finite K] (x y : X K) (p : Path x y) g s t i, IsDeckRelated x y g s t →
    om x i (profinitePathMap (Wm K) (cls p)) = aff ((s i : ℤ) • g.1.map Int.cast) fun k => ((2 * t i k : ℤ) : ProfiniteIntegerRing₂)
def UniformizationPathLifting : Prop := ∀ W Wm, PillowcaseCoordinate W → Cov W Wm → Nonempty El
def IsPointPushingLoop {I : Type} (a : M I) (u : I) (y : G (M I)) : Prop := y ∈ ProfiniteFundamentalGroup a ∧ profinitePathMap (fg (.subtype fun i => i ≠ u)) y = 1
def sb {K K' : Type} (j : K' ↪ K) : Fin 3 ⊕ K' ↪ Fin 3 ⊕ K := (Function.Embedding.refl _).sumMap j
def Sub {K K' : Type} (j : K' ↪ K) (x : X K) (x' : X K') : Prop := x'.1.1 = x.1.1 ∧ x'.1.2 = x.1.2 ∘ j
abbrev MovingPointFibre {K : Type} (x : X K) (u : K) : Type := {y : X K // y.1.1 = x.1.1 ∧ ∀ i ≠ u, y.1.2 i = x.1.2 i}
def fb {K : Type} (x : X K) (u : K) : C(MovingPointFibre x u, X K) := ⟨Subtype.val, continuous_subtype_val⟩
def fb0 {K : Type} (x : X K) (u : K) : MovingPointFibre x u := ⟨x, rfl, fun _ _ => rfl⟩
def rot (θ : ℝ) (v : V) : V := ![Real.cos θ * v 0 + Real.sin θ * v 1, Real.cos θ * v 1 - Real.sin θ * v 0]
def dg (q : ℝ) : V := ![q, q]
section
variable (e : El) {K : Type} [Finite K]
def El.w (p : G (X K)) : G (MM K) := profinitePathMap (e.Wm K) p
def El.IsHalfTurnLoop (n : ℕ) (x : X K) (g : G (MM K)) : Prop := ∃ γ : C(unitInterval, X K),
  (∀ s, (γ s).1.1 = I ∧ ∀ i, (γ s).1.2 i = rot (n * Real.pi * s) (x.1.2 i)) ∧ g = e.w (curveClass₂ γ)
def El.DivisionRelation (L : ℕ) (x x' : X K) : Set (G (MM K) × G (MM K)) := closure {q | ∃ (y y' : X K) (p : Path x y) (p' : Path x' y'),
  (∀ s, (p s).1.1 = (p' s).1.1 ∧ (p s).1.2 = (L : ℝ) • (p' s).1.2) ∧ e.Wm K y' = e.Wm K x' ∧ q = (e.w (cls p), e.w (cls p'))}
def El.AuxiliaryModuliSubset (x : X K) : Set (G (MM K)) := closure {q | ∃ (y : X K) (p : Path x y) (g : _) (s : _), IsDeckRelated x y g s 0 ∧
  (∀ a, ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsAdmissibleTuple (r • (p a).1.2)) ∧ q = e.w (cls p)}
def El.IsModuliLoopAtRest (γ : unitInterval → ℍ) (x : X K) (q : G (MM K)) : Prop := ∃ (y : X K) (p : Path x y),
  (∀ a, (p a).1.1 = γ a ∧ (p a).1.2 = x.1.2) ∧ e.Wm K y = e.Wm K x ∧ q = e.w (cls p)
def El.ModuliLoopsAtRest (x : X K) : Set (G (MM K)) := closure {q | ∃ γ, e.IsModuliLoopAtRest γ x q}
def El.EllipticGaugeCondition (B : Fam) (g0 : M2) (c4 : G (M (Fin 3))) (x : X K) (c : G (MM K)) : Prop :=
  x.1.1 = I ∧ c ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ GaugeLiesOver B .inl (e.Wm K x) c c4 ∧
    ∀ i, ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x), aff g0 0 * e.om x i (tr B c c y) = e.om x i y * aff g0 0
end
structure FixedUniformizationData (m : ProfiniteInt₃) (B : Fam) extends El where
  g0 : M2
  c4 : G (M (Fin 3))
  xs : X Unit
  ct : G (MM Unit)
  sys : Sys m B
  hx : xs.1.2 = fun _ => dg (1 / 2)
  hg : IsUnit g0 ∧ (∀ i j, (2 : ProfiniteIntegerRing₂) ∣ g0 i j - (1 : M2) i j) ∧ ![1, 1] ᵥ* g0 = ![1, 1]
  hc : c4 ∈ ProfiniteFundamentalGroup a4
  ht : toEl.EllipticGaugeCondition B g0 c4 xs ct ∧ ∀ T, toEl.IsHalfTurnLoop 1 xs T → tr B ct ct T = lp T m
def FixedUniformizationData.E {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] (x : X K) (c : G (MM K)) : Prop := f.toEl.EllipticGaugeCondition B f.g0 f.c4 x c
def ForgetTransportLiftCompatibility : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u : K),
  (∀ y, y ∈ e.w '' (profinitePathMap (fb x u) '' ProfiniteFundamentalGroup (fb0 x u)) ↔ IsPointPushingLoop (e.Wm K x) (.inr u) y ∧ e.om x u y = 1) ∧
  (e.om x u '' {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} = {A | ∃ (s : ℤˣ) (t : Fin 2 → ProfiniteIntegerRing₂), A = aff ((s : ℤ) • 1) (2 • t)}) ∧
  (∀ (K' : Type) [Finite K'] (j : K' ↪ K) x' i, Sub j x x' → ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x), e.om x' i (profinitePathMap (fg (sb j)) y) = e.om x (j i) y) ∧
  ∀ x', ∀ p ∈ P x x', ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x), e.om x' u (e.w p * y * (e.w p)⁻¹) = e.om x u y
def GaugeActsByMatrix : Prop := ∀ m B, Sys m B → ∀ (e : El) (x : X Unit), ∀ c ∈ ProfiniteFundamentalGroup (e.Wm _ x), ∃ g t, IsUnit g ∧ (∀ i j, (2 : ProfiniteIntegerRing₂) ∣ g i j - (1 : M2) i j) ∧
  ∀ y ∈ ProfiniteFundamentalGroup (e.Wm _ x), aff g (2 • t) * e.om x () (tr B c c y) = e.om x () y * aff g (2 • t)
def UniformizationMainFact : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K), x.1.1 = I → (∀ i, ‖x.1.2 i‖ ≤ 1 / 2) →
  (∃ T, e.IsHalfTurnLoop 1 x T) ∧ ∀ T, e.IsHalfTurnLoop 1 x T → IsClusterTwist ({.inl 1, .inl 2}ᶜ) (e.Wm K x) T ∧ e.AuxiliaryModuliSubset x = {y | y ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ Commute y T}
def UniformizationStatementA : Prop := ∀ m B, Sys m B → Nonempty El → Nonempty (FixedUniformizationData m B)
def DivisionIsGraph : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K), Odd L → x.1.1 = x'.1.1 → x.1.2 = (L : ℝ) • x'.1.2 →
  (∀ a b b', (a, b) ∈ e.DivisionRelation L x x' → (a, b') ∈ e.DivisionRelation L x x' → b = b') ∧
  (Prod.fst '' e.DivisionRelation L x x' = {y | y ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ ∀ i k, (L : ProfiniteIntegerRing₂) ∣ e.om x i y (.inr ()) (.inl k)}) ∧
  (Prod.snd '' e.DivisionRelation L x x' = ProfiniteFundamentalGroup (e.Wm K x')) ∧
  ∀ (K' : Type) [Finite K'] (j : K' ↪ K) z z', Sub j x z → Sub j x' z' →
    Prod.map (profinitePathMap (fg (sb j))) (profinitePathMap (fg (sb j))) '' e.DivisionRelation L x x' = e.DivisionRelation L z z'
def DivisionGraphFact : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (L : ℕ) (x x' : X K) c, Odd L → x.1.1 = x'.1.1 →
  x.1.2 = (L : ℝ) • x'.1.2 → f.E x c → ∃ c', f.E x' c' ∧ ∀ q ∈ f.DivisionRelation L x x', (tr B c c q.1, tr B c' c' q.2) ∈ f.DivisionRelation L x x'
def UniformizationStatementB : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (L : ℕ) (x : X K), Odd L → x.1.1 = I →
  (∀ i, ∃ a : ℤ, x.1.2 i = dg (2 * a / L)) → ∃ c, f.E x c ∧ ∀ (K' : Type) [Finite K'] (j : K' ↪ K) x' c', Sub j x x' →
    c' ∈ ProfiniteFundamentalGroup (f.Wm K' x') → GaugeLiesOver B (sb j) (f.Wm K x) c c' → f.E x' c' ∧ ∀ y ∈ f.ModuliLoopsAtRest x', tr B c' c' y ∈ f.ModuliLoopsAtRest x'
def SectionsOverOpenSubgroups : Prop := ∀ (e : El) (κ : Type) [Finite κ] (K : κ → Type) [∀ k, Finite (K k)] (x : ∀ k, X (K k)),
  (∀ k, (x k).1.1 = I ∧ ∀ i n, ∃ q : ℚ, (x k).1.2 i n = q) →
  closure {q : ∀ k, G (MM (K k)) | ∃ γ, ∀ k, e.IsModuliLoopAtRest γ (x k) (q k)} =
    {q | (∀ k, q k ∈ e.ModuliLoopsAtRest (x k)) ∧ ∀ k l, profinitePathMap (fg .inl) (q k) = profinitePathMap (fg .inl) (q l)}
def IsCongruentDeckData (n : ℕ) (g : SL(2, ℤ)) (t : Unit → Fin 2 → ℤ) : Prop :=
  (∀ i j, (2 * n : ℤ) ∣ g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) ∧ ∀ k, (n : ℤ) ∣ t () k
def IteratedPathPower : Prop := ∀ (H : Type) [Group H] [Finite H] (Φ : PathGroupoidUniversalGroup (X Unit) →* H) (n q : ℕ) (x : X Unit), 0 < n →
  (∀ (h : C(X Unit, X Unit)) g t, IsCongruentDeckData n g t → (∀ z, IsDeckRelated z (h z) g 1 t) → Φ.comp (umap h) = Φ) →
  q.Prime → 2 * n * Nat.card H < q → (∀ k, ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ x.1.2 () k = a / q) →
  ∀ r : Path x x, ∃ (y : X Unit) (p : Path x y) (g : _) (t : _), IsCongruentDeckData n g t ∧ IsDeckRelated x y g 1 t ∧ (∀ a, (p a).1.2 = x.1.2) ∧
    Φ (discretePathClass r) = Φ (discretePathClass p)
def RationalScalarCondition (q : ℚ) : Prop := ∃ n : ℤ, q⁻¹ = n
def Adm {K : Type} (ρ : K ↪ ℚ) : Prop := (∀ i, ρ i ≠ 0 ∧ RationalScalarCondition (3 * ρ i)) ∧ ∀ i j, RationalScalarCondition (ρ i - ρ j) ∧ RationalScalarCondition (3 * (ρ i + ρ j))
def v0 : V := dg (2 / 3)
def IsRationalMultipleMap {K : Type} (ρ : K ↪ ℚ) (φ : C(X Unit, X K)) : Prop :=
  ∀ x, (φ x).1.1 = x.1.1 ∧ ∀ i, (φ x).1.2 i = v0 + (ρ i : ℝ) • x.1.2 ()
def FixedUniformizationData.SectionGaugeCondition {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] (φ : C(X Unit, X K)) (c : G (MM K)) : Prop :=
  f.E (φ f.xs) c ∧ ∀ r ∈ ProfiniteFundamentalGroup f.xs, ∀ r' ∈ ProfiniteFundamentalGroup f.xs, tr B f.ct f.ct (f.w r) = f.w r' → tr B c c (f.w (profinitePathMap φ r)) = f.w (profinitePathMap φ r')
def UniformizationStatementC : Prop := ∀ (e : El) (K : Type) [Finite K] (ρ : K ↪ ℚ), Adm ρ → (∃ φ, IsRationalMultipleMap ρ φ) ∧ ∀ φ x, IsRationalMultipleMap ρ φ →
  (∀ r ∈ ProfiniteFundamentalGroup x, e.w r = 1 → e.w (profinitePathMap φ r) = 1) ∧
  ∀ z ∈ ProfiniteFundamentalGroup (e.Wm K (φ x)), profinitePathMap (fg .inl) z = 1 → (∀ r ∈ ProfiniteFundamentalGroup x, Commute z (e.w (profinitePathMap φ r))) → z = 1
def UniformizationStatementD : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (ρ : K ↪ ℚ) φ, Adm ρ → IsRationalMultipleMap ρ φ → ∃! c, f.SectionGaugeCondition φ c
structure Two {K J : Type} (ρ : Option K ↪ ℚ) (α β : J → ℚ) (η : J ↪ ℚ) : Prop where
  adm : Adm ρ ∧ Adm η
  val : ∀ j, η j = α j * ρ none + β j
  pos : ∀ j, 0 < α j ∧ ∃ i, α j * ρ (some i) + β j = 0
  two : ∀ j l, RationalScalarCondition (3 * (α j + α l)) ∧ RationalScalarCondition (α j - α l) ∧ (∃ i, (α j + α l) * ρ (some i) + (β j + β l) = 0) ∧
    (α j ≠ α l → ∃ i, (α j - α l) * ρ (some i) + (β j - β l) = 0)
def IsPs {K J : Type} (α β : J → ℚ) (w : X Unit) (x : X (Option K)) (ψ : C(MovingPointFibre x none, X J)) : Prop :=
  ∀ y, (ψ y).1.1 = x.1.1 ∧ ∀ j, (ψ y).1.2 j = v0 + (α j : ℝ) • (y.1.1.2 none - v0) + (β j : ℝ) • w.1.2 ()
abbrev RationalTupleSpace {K : Type} (ρ : Option K ↪ ℚ) : Type := {z : X Unit × X (Option K) //
  z.2.1.1 = z.1.1.1 ∧ ∀ i, z.2.1.2 (some i) = v0 + (ρ (some i) : ℝ) • z.1.1.2 ()}
def El.FibreMapGraph (e : El) {K J : Type} [Finite K] [Finite J] (x : X (Option K)) (ψ : C(MovingPointFibre x none, X J)) : Set (G (MM (Option K)) × G (MM J)) :=
  (fun r => (e.w (profinitePathMap (fb x none) r), e.w (profinitePathMap ψ r))) '' ProfiniteFundamentalGroup (fb0 x none)
def GraphTransport₂ : Prop := ∀ (e : El) (K J : Type) [Finite K] [Finite J] (ρ : Option K ↪ ℚ) (α β : J → ℚ) (η : J ↪ ℚ), Two ρ α β η →
  ∃ (χ : C(RationalTupleSpace ρ, X (Option K))) (Ψ : C(RationalTupleSpace ρ, X J)) (ψ : ∀ z : RationalTupleSpace ρ, C(MovingPointFibre z.1.2 none, X J)), PathConnectedSpace (RationalTupleSpace ρ) ∧
    (∀ z, χ z = z.1.2 ∧ IsPs α β z.1.1 z.1.2 (ψ z) ∧ Ψ z = ψ z (fb0 _ _) ∧ (∀ b, (1, b) ∈ e.FibreMapGraph _ (ψ z) → b = 1) ∧
      ∀ y ∈ ProfiniteFundamentalGroup (e.Wm J (Ψ z)), profinitePathMap (fg .inl) y = 1 → (∀ q ∈ e.FibreMapGraph _ (ψ z), Commute y q.2) → y = 1) ∧
    ∀ z z', ∀ p ∈ P z z', ∀ q ∈ e.FibreMapGraph _ (ψ z),
      (e.w (profinitePathMap χ p), e.w (profinitePathMap Ψ p)) * q * (e.w (profinitePathMap χ p), e.w (profinitePathMap Ψ p))⁻¹ ∈ e.FibreMapGraph _ (ψ z')
def ForgetOuterInjectiveOnFixed : Prop := ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial J] (j : Option J ↪ I) (a : M I) (T y : G (M I)),
  IsClusterTwist (Set.range j) a T → IsPointPushingLoop a (j none) y → Commute y T → profinitePathMap (fg j) y = 1 → y = 1
def UniformizationStatementE : Prop := ∀ m B (f : FixedUniformizationData m B) (K J : Type) [Finite K] [Finite J] (ρ : Option K ↪ ℚ) (α β : J → ℚ) (η : J ↪ ℚ) φ φ' c c',
  Two ρ α β η → IsRationalMultipleMap ρ φ → IsRationalMultipleMap η φ' → f.SectionGaugeCondition φ c → f.SectionGaugeCondition φ' c' → ∃ ψ, IsPs α β f.xs (φ f.xs) ψ ∧
    ∀ r ∈ ProfiniteFundamentalGroup (fb0 (φ f.xs) none), ∀ r' ∈ ProfiniteFundamentalGroup (fb0 (φ f.xs) none),
      tr B c c (f.w (profinitePathMap (fb _ _) r)) = f.w (profinitePathMap (fb _ _) r') → tr B c' c' (f.w (profinitePathMap ψ r)) = f.w (profinitePathMap ψ r')
abbrev q0 : ℚ →+* ℂ := algebraMap ℚ ℂ
structure IsLocalGauge (B : Fam) (s : GaugeType ℚ) : Prop where
  mem : ∀ (K : Type) [Finite K] (ρ : K ↪ ℚ), Adm ρ → s K ρ ∈ ProfiniteFundamentalGroup (pt q0 ρ)
  gaugeLiesOverOfAdmissible : ∀ (K K' : Type) [Finite K] (j : K' ↪ K) (ρ : K ↪ ℚ), Adm ρ → GaugeLiesOver B j (pt q0 ρ) (s K ρ) (s K' (j.trans ρ))
  lin : ∀ (K J : Type) [Finite K] [Finite J] [Nontrivial K] (ρ : Option K ↪ ℚ) (α β : J → ℚ) (η : J ↪ ℚ), Two ρ α β η →
    ∀ (l : C(PuncturedLine (cf q0 (Function.Embedding.some.trans ρ)), M J)) (x : PuncturedLine (cf q0 (Function.Embedding.some.trans ρ))), Rep l (fun z j => α j * z.1 + β j) → x.1 = q0 (ρ none) →
    ∀ r ∈ ProfiniteFundamentalGroup x, ∀ r' ∈ ProfiniteFundamentalGroup x, tr B (s _ ρ) (s _ ρ) (profinitePathMap (inc _) r) = profinitePathMap (inc _) r' →
      tr B (s J η) (s J η) (profinitePathMap l r) = profinitePathMap l r'
def RationalSections : Prop := ∀ m B, Nonempty (FixedUniformizationData m B) → ∃ s, IsLocalGauge B s
def UniformizationStatementF : Prop := ∀ m B, Sys m B → (∃ s, IsLocalGauge B s) → ∃ E, Good q0 q0 E B
theorem rat_of (a : WeierstrassCoordinateProperties) (b : ModularLambdaProperties) (c : PillowcaseMapIsQuotient) (o : UniformizationPathLifting) (e : UniformizationStatementA) (s : RationalSections) (g : UniformizationStatementF) : TeichmullerRationalClause := fun m B h => by
  obtain ⟨Wm, hW⟩ := c _ a (b a)
  exact g m B h (s m B (e m B h (o _ Wm a hW)))
end PadicSections.GrothendieckTeichmullerTheory.R
