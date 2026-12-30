import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem lat_smul {n : ℤ} {v : V} (L : ℕ) (h : Lat n v) : Lat n ((L : ℝ) • v) := fun k => by
  obtain ⟨m, e⟩ := h k
  exact ⟨L * m, by simp only [Pi.smul_apply, smul_eq_mul, e]; push_cast; ring⟩
theorem Ok_of_natCast_smul {K : Type} {A : K → V} (L : ℕ) (h : IsAdmissibleTuple ((L : ℝ) • A)) : IsAdmissibleTuple A :=
  ⟨fun i c => h.1 i (lat_smul L c), fun i j n =>
    ⟨fun c => (h.2 i j n).1 (by simpa [smul_sub] using lat_smul L c),
     fun c => (h.2 i j n).2 (by simpa [smul_add] using lat_smul L c)⟩⟩
def sx {K K' : Type} (j : K' ↪ K) : C(X K, X K') :=
  ⟨fun x => ⟨(x.1.1, fun i => x.1.2 (j i)),
    fun _ => x.2.1 _, fun _ _ n => x.2.2 _ _ (j.injective.ne n)⟩, by fun_prop⟩
def zv (t : Fin 2 → ℤ) : Fin 2 → ProfiniteIntegerRing₂ := fun k => (t k : ProfiniteIntegerRing₂)
def rv (t : Fin 2 → ℤ) : V := fun k => (t k : ℝ)
def oo (s : ℤˣ) (t : Fin 2 → ProfiniteIntegerRing₂) : M3 := aff ((s : ℤ) • 1) (2 • t)
def IsDivisibleVector (L : ℕ) (t : Fin 2 → ProfiniteIntegerRing₂) : Prop := ∀ k, (L : ProfiniteIntegerRing₂) ∣ t k
def M1 (g : M2) : Prop := IsUnit g ∧ ∀ i j, (2 : ProfiniteIntegerRing₂) ∣ g i j - (1 : M2) i j
def IsLatticeClassLabel {K : Type} (q : V) (w : Option (Fin 3 ⊕ K)) : Prop :=
  (w = none ∧ Pole q) ∨ ∃ k, w = some (.inl k) ∧ Lat 2 (q - ep k)
def Cusp {K : Type} (w : Option (Fin 3 ⊕ K)) : Prop := w = none ∨ ∃ k, w = some (.inl k)
def HasFreeRayToOrigin {K : Type} (z : X K) : Prop := ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsAdmissibleTuple (r • z.1.2)
section
variable (e : El) {K : Type} [Finite K]
def El.PointMovesAlone (x : X K) (u : K) (s : ℤˣ) (t : Fin 2 → ℤ) (q : G (MM K)) : Prop :=
  ∃ (y : MovingPointFibre x u) (p : Path (fb0 x u) y), y.1.1.2 u = ((s : ℤ) : ℝ) • x.1.2 u + (2 : ℝ) • rv t ∧
    q = e.w (profinitePathMap (fb x u) (cls p))
def El.IsHalfTurnCircle (n : ℕ) (u : K) (q : V) (y : X K) (g : G (MM K)) : Prop :=
  (∀ v, v ≠ q → ‖zz Complex.I (v - q)‖ ≤ ‖zz Complex.I (y.1.2 u - q)‖ →
    IsAdmissibleTuple (Function.update y.1.2 u v)) ∧
  ∃ γ : C(unitInterval, X K), (∀ s, (γ s).1.1 = y.1.1 ∧
    (γ s).1.2 = Function.update y.1.2 u (q + rot (n * Real.pi * s) (y.1.2 u - q))) ∧ g = e.w (curveClass₂ γ)
def El.IsMeridian (n : ℕ) (u : K) (q : V) (x : X K) (m : G (MM K)) : Prop :=
  ∃ (y : MovingPointFibre x u) (p : Path (fb0 x u) y) (g : G (MM K)), e.IsHalfTurnCircle n u q y.1 g ∧
    m = (e.w (profinitePathMap (fb x u) (cls p)))⁻¹ * g * e.w (profinitePathMap (fb x u) (cls p))
def El.IsTwoTorsionTwist (x : X K) (u : K) (w : Option (Fin 3 ⊕ K)) (m : G (MM K)) (q : Fin 2 → ProfiniteIntegerRing₂) : Prop :=
  Cusp w ∧ IsPairTwist (.inr u) w (e.Wm K x) m ∧ e.om x u m = oo (-1) q
def El.IsDiagonalTwist (x : X K) (u j : K) (m : G (MM K)) (d : M3) : Prop :=
  j ≠ u ∧ IsClusterTwist {.inr u, .inr j} (e.Wm K x) m ∧ ∀ z ∈ ProfiniteFundamentalGroup (e.Wm K x),
    profinitePathMap (fg (.subtype fun i => i ≠ .inr u ∧ i ≠ .inr j)) z = 1 → Commute z m →
      d * e.om x u z = e.om x j z * d
def El.FalseMeridians (L : ℕ) (x : X K) (u : K) : Set (G (MM K)) :=
  {y | (∃ w m q, e.IsTwoTorsionTwist x u w m q ∧ ¬ IsDivisibleVector L q ∧ y = m * m) ∨ ∃ j s t, e.IsDiagonalTwist x u j y (oo s t) ∧ ¬ IsDivisibleVector L t}
end
def Sc {K : Type} (L : ℕ) (x x' : X K) : Prop := Odd L ∧ x.1.1 = x'.1.1 ∧ x.1.2 = (L : ℝ) • x'.1.2

def ProfiniteRingProperties : Prop := DenseRange (Int.cast : ℤ → ProfiniteIntegerRing₂) ∧ ∀ N : ℕ, 0 < N →
  (∀ a : ProfiniteIntegerRing₂, (N : ProfiniteIntegerRing₂) * a = 0 → a = 0) ∧ IsClopen {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a} ∧
  (∀ n : ℤ, (N : ProfiniteIntegerRing₂) ∣ n ↔ (N : ℤ) ∣ n) ∧ (∀ a : ProfiniteIntegerRing₂, ∃ n : ℤ, (N : ProfiniteIntegerRing₂) ∣ a - n) ∧
  (Odd N → ∀ a : ProfiniteIntegerRing₂, (N : ProfiniteIntegerRing₂) ∣ 2 * a → (N : ProfiniteIntegerRing₂) ∣ a)
def ProfiniteRingFact : Prop := ∀ U ∈ 𝓝 (0 : ProfiniteIntegerRing₂), ∃ N : ℕ, 0 < N ∧ ∀ a, (N : ProfiniteIntegerRing₂) * a ∈ U
def SpecialLinearStatement₂ : Prop := ∀ g : M2, M1 g →
  ![1, 1] ᵥ* g ∈ closure {v | ∃ h : SL(2, ℤ), G2 h ∧ v = ![1, 1] ᵥ* (h.1.map Int.cast : M2)}
def UniformizationAuxStatement : Prop := (∀ g t h r, aff g t * aff h r = aff (g * h) (t ᵥ* h + r)) ∧ aff 1 0 = 1 ∧
  (∀ g t h r, aff g t = aff h r → g = h ∧ t = r) ∧
  ∀ g t, (∀ s r, Commute (aff g t) (oo s r)) → aff g t = 1
def InvolutionPreservingMaps : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (H : Subgroup P)
  (ω ω' : P → M3), IsClosed (H : Set P) → ContinuousOn ω H → ContinuousOn ω' H →
  (∀ a ∈ H, ∀ b ∈ H, ω (a * b) = ω a * ω b ∧ ω' (a * b) = ω' a * ω' b) →
  ω '' H = {A | ∃ s t, A = oo s t} → ω' '' H = ω '' H → (∀ a ∈ H, ω a = 1 ↔ ω' a = 1) →
  (∀ q : Fin 2 → ℤ, ∃ a ∈ H, ∃ r, ω a = oo (-1) (zv q) ∧ ω' a = oo (-1) (zv q + 2 • r)) →
  ∃ g t, M1 g ∧ ∀ a ∈ H, aff g (2 • t) * ω' a = ω a * aff g (2 • t)
def FiniteIndexRelationClosure : Prop := ∀ (P Y : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] [TopologicalSpace Y]
  (y : Y) (Γ : Subgroup (P × PathGroupoidUniversalGroup Y)), Γ.map (MonoidHom.snd _ _) ≤ T.DiscreteFundamentalGroup y →
  (Γ.map (MonoidHom.snd _ _)).relIndex (T.DiscreteFundamentalGroup y) ≠ 0 →
  ∀ a, (a, 1) ∈ closure (Prod.map id Hat.of '' (Γ : Set (P × PathGroupoidUniversalGroup Y))) → a ∈ closure {b | (b, 1) ∈ Γ}
def DeckGroupFact1 : Prop := ∀ (Y κ : Type) [TopologicalSpace Y] [Finite κ] [Nonempty κ] (y : Y)
  (A : κ → Subgroup (PathGroupoidUniversalGroup Y)), (∀ k, A k ≤ T.DiscreteFundamentalGroup y ∧ (A k).relIndex (T.DiscreteFundamentalGroup y) ≠ 0) →
  ⋂ k, closure (Hat.of '' (A k : Set (PathGroupoidUniversalGroup Y))) = closure (Hat.of '' ⋂ k, (A k : Set (PathGroupoidUniversalGroup Y)))
def DiscreteSetFilling : Prop := ∀ (Y Y' : Type) [TopologicalSpace Y] [TopologicalSpace Y'] (ζ : Y → ℂ)
  (ζ' : Y' → ℂ) (i : C(Y, Y')), IsEmbedding ζ → IsEmbedding ζ' → (∀ y, ζ' (i y) = ζ y) →
  (∀ z, ∀ᶠ w in 𝓝[≠] z, w ∈ Set.range ζ) → PathConnectedSpace Y ∧ ∀ x : Y,
  (∀ y, Set.SurjOn (umap i) (T.DiscretePathClasses x y) (T.DiscretePathClasses (i x) (i y))) ∧
  ∀ N : Subgroup (G Y), IsClosed (N : Set (G Y)) →
    (∀ q ∈ Set.range ζ', q ∉ Set.range ζ → ∀ (w : Y) (γ : Path w w) (t : Path x w),
      (∀ z, z ≠ q → ‖z - q‖ ≤ ‖ζ w - q‖ → z ∈ Set.range ζ) →
      (∀ s, ζ (γ s) = q + unitCirclePoint₂ s * (ζ w - q)) → (cls t)⁻¹ * cls γ * cls t ∈ N) →
    ∀ g ∈ P x x, profinitePathMap i g = 1 → g ∈ N
def G1 : Prop := ∀ (J : Type) [Finite J] (a : PlaneConfiguration J) (u : J) (c : ℂ) (ρ : ℝ), 3 ≤ Nat.card J →
  (∀ i, ‖a.1 i - c‖ < ρ) → {y | IsPointPushingLoop (mk a) u y} = closure {y | ∃ γ : Path a a,
    (∀ s, ‖(γ s).1 u - c‖ < ρ ∧ ∀ i ≠ u, (γ s).1 i = a.1 i) ∧ y = profinitePathMap mk (cls γ)}
def K0 : Prop := ∀ (e : El) (K : Type) [Finite K],
  (∀ g s t, G2 g → ∃ h : C(X K, X K), (∀ x, IsDeckRelated x (h x) g s t) ∧ (e.Wm K).comp h = e.Wm K) ∧
  (∀ (x y z : X K) g s t g' s' t', IsDeckRelated x y g s t → IsDeckRelated y z g' s' t' →
    IsDeckRelated x z (g * g') (s * s') fun i => (s' i : ℤ) • (t i ᵥ* g'.1) + t' i) ∧
  (∀ (x y : X K) g s t, IsDeckRelated x y g s t → IsDeckRelated y x g⁻¹ s fun i => -((s i : ℤ) • (t i ᵥ* g⁻¹.1))) ∧
  (∀ (K' : Type) [Finite K'] (j : K' ↪ K), (fg (sb j)).comp (e.Wm K) = (e.Wm K').comp (sx j)) ∧
  ∀ x : X K, (ProfiniteFundamentalGroup (e.Wm K x) : Set _) =
    closure {q | ∃ (y : X K) (p : Path x y), e.Wm K y = e.Wm K x ∧ q = e.w (cls p)}
def J0 : Prop := ∀ (e : El) (K K' : Type) [Finite K] [Finite K'] (x y : X K) (x' y' : X K'),
  x.1.1 = x'.1.1 → y.1.1 = y'.1.1 → ∀ p ∈ P x y,
  (∀ p' ∈ P x' y', profinitePathMap (fg .inl) (e.w p) = profinitePathMap (fg .inl) (e.w p')) ∧
  (x.1.1 = y.1.1 → profinitePathMap (fg .inl) (e.w p) = 1)
def K1 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u : K),
  IsEmbedding (fun y : MovingPointFibre x u => zz Complex.I (y.1.1.2 u)) ∧
  (∀ z, ∀ᶠ w in 𝓝[≠] z, w ∈ Set.range fun y : MovingPointFibre x u => zz Complex.I (y.1.1.2 u)) ∧
  ∃ (a : PlaneConfiguration {i : Fin 3 ⊕ K // i ≠ .inr u}) (l : C(MovingPointFibre x u, PuncturedLine a)) (n : C(PuncturedLine a, MM K)),
    (∀ i, a.1 i = e.W x.1.1 (Sum.elim ep x.1.2 i.1)) ∧ (∀ y, (l y).1 = e.W x.1.1 (y.1.1.2 u)) ∧
    n.comp l = (e.Wm K).comp (fb x u) ∧
    (∀ y, Set.BijOn (profinitePathMap n) (P (l y) (l y)) {g | IsPointPushingLoop (e.Wm K y.1) (.inr u) g}) ∧
    (∀ y b (γ : Path (l y) b), ∃ (y' : MovingPointFibre x u) (p : Path y y'), ∀ s, l (p s) = γ s) ∧
    ∀ y y', ∀ g ∈ T.DiscretePathClasses y y', umap l g = 1 → y = y' ∧ g = 1
def K2 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u : K),
  (∀ s t, ∃ q, e.PointMovesAlone x u s t q) ∧
  (∀ s t q, e.PointMovesAlone x u s t q → e.om x u q = oo s (zv t) ∧ e.PointMovesAlone x u s (-((s : ℤ) • t)) q⁻¹ ∧
    ∀ s' t' q', e.PointMovesAlone x u s' t' q' → e.PointMovesAlone x u (s * s') ((s' : ℤ) • t + t') (q * q')) ∧
  {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} = closure {q | ∃ s t, e.PointMovesAlone x u s t q}
def K4 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u : K), ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x),
  (∃ g t, M1 g ∧ e.om x u y = aff g (2 • t)) ∧
  (∀ i, i ≠ u → IsPointPushingLoop (e.Wm K x) (.inr i) y → e.om x u y = 1) ∧
  (∀ x' t, IsDeckRelated x x' 1 1 t → oo 1 (zv (t u)) * e.om x' u y = e.om x u y * oo 1 (zv (t u))) ∧
  (e.om x u (y * y) = 1 → ∀ m, e.om x u (lp y m) = e.om x u y)
def DeckGroupFact2 : Prop := ∀ (_ : El) (K K' : Type) [Finite K] (j : K' ↪ K) (x y : X K),
  Set.SurjOn (umap (sx j)) (T.DiscretePathClasses x y) (T.DiscretePathClasses (sx j x) (sx j y))
def C1 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u : K) (q : Fin 2 → ℤ),
  (∃ w : Option (Fin 3 ⊕ K), IsLatticeClassLabel (rv q) w) ∧ (∃ m, e.IsMeridian 1 u (rv q) x m) ∧
  (∀ m w, e.IsMeridian 1 u (rv q) x m → IsLatticeClassLabel (rv q) w → e.IsTwoTorsionTwist x u w m (zv q)) ∧
  ∀ m', e.IsMeridian 2 u (rv q) x m' → ∃ m, e.IsMeridian 1 u (rv q) x m ∧ m' = m * m
def C2 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u j : K) (s : ℤˣ) (t : Fin 2 → ℤ),
  j ≠ u → (∃ m, e.IsMeridian 2 u (((s : ℤ) : ℝ) • x.1.2 j + (2 : ℝ) • rv t) x m) ∧
  ∀ m, e.IsMeridian 2 u (((s : ℤ) : ℝ) • x.1.2 j + (2 : ℝ) • rv t) x m → IsClusterTwist {.inr u, .inr j} (e.Wm K x) m
def PointFollowsPoint : Prop := ∀ (e : El) (K K' : Type) [Finite K] [Finite K'] (k : K' ↪ K) (y : X K) (u : K)
  (j : K') (s : ℤˣ) (t : Fin 2 → ℤ) m, Set.range k = {u}ᶜ →
  e.IsHalfTurnCircle 2 u (((s : ℤ) : ℝ) • y.1.2 (k j) + (2 : ℝ) • rv t) y m → ∀ s' t' q, e.PointMovesAlone (sx k y) j s' t' q →
  ∃ z ∈ ProfiniteFundamentalGroup (e.Wm K y), Commute z m ∧ profinitePathMap (fg (sb k)) z = q ∧
    oo s (zv t) * e.om y u z = e.om y (k j) z * oo s (zv t)
def TwistNameFact1 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u j : K) (s : ℤˣ) (t : Fin 2 → ℤ) m,
  j ≠ u → e.IsMeridian 2 u (((s : ℤ) : ℝ) • x.1.2 j + (2 : ℝ) • rv t) x m → e.IsDiagonalTwist x u j m (oo s (zv t))
def TwistNamesExistUnique : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u : K) m,
  (∀ w, Cusp w → IsPairTwist (.inr u) w (e.Wm K x) m → ∃ q, e.IsTwoTorsionTwist x u w m q ∧
    ∀ q0 : Fin 2 → ℤ, IsDivisibleVector 2 (q - zv q0) ↔ IsLatticeClassLabel (rv q0) w) ∧
  ∀ j, (j ≠ u → IsClusterTwist {.inr u, .inr j} (e.Wm K x) m → ∃ s t, e.IsDiagonalTwist x u j m (oo s t)) ∧
    ∀ s t, e.IsDiagonalTwist x u j m (oo s t) → (∀ s' t', e.IsDiagonalTwist x u j m (oo s' t') → s = s' ∧ t = t') ∧
      ∀ c, IsPointPushingLoop (e.Wm K x) (.inr u) c → e.IsDiagonalTwist x u j (c⁻¹ * m * c) (oo s t * e.om x u c)
def DeckGroupFact3 : Prop := ∀ (e : El) (x : X Unit) y, (IsPointPushingLoop (e.Wm _ x) (.inr ()) y ∧ e.om x () y = 1) ↔
  y ∈ cl {z | ∃ w m q, e.IsTwoTorsionTwist x () w m q ∧ z = m * m}
def DivisionClosedGroup : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K), Sc L x x' →
  (∃ h : C(X K, X K), ∀ z, Sc L z (h z)) ∧
  (∃ Γ : Subgroup (G (MM K) × G (MM K)), e.DivisionRelation L x x' = Γ) ∧ ∀ q ∈ e.DivisionRelation L x x',
    q.1 ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ q.2 ∈ ProfiniteFundamentalGroup (e.Wm K x') ∧ profinitePathMap (fg .inl) q.1 = profinitePathMap (fg .inl) q.2 ∧
    ∀ i, aff (L • 1) 0 * e.om x i q.1 = e.om x' i q.2 * aff (L • 1) 0
def DivisionFact1 : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (u : K), Sc L x x' →
  e.DivisionRelation L x x' ∩ {q | IsPointPushingLoop (e.Wm K x) (.inr u) q.1} =
    closure {q | ∃ (y : MovingPointFibre x u) (y' : MovingPointFibre x' u) (p : Path (fb0 x u) y) (p' : Path (fb0 x' u) y'),
      (∀ s, Sc L (p s).1 (p' s).1) ∧ e.Wm K y'.1 = e.Wm K x' ∧
      q = (e.w (profinitePathMap (fb x u) (cls p)), e.w (profinitePathMap (fb x' u) (cls p')))}
def DivisionFact2 : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (u : K), Sc L x x' →
  ∀ b, IsPointPushingLoop (e.Wm K x') (.inr u) b → ∃ a, IsPointPushingLoop (e.Wm K x) (.inr u) a ∧ (a, b) ∈ e.DivisionRelation L x x'
def TwistNameFact3 : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (u : K) m, Sc L x x' →
  (∀ w q, e.IsTwoTorsionTwist x u w m q → IsDivisibleVector L q → ∃ m', (m, m') ∈ e.DivisionRelation L x x' ∧ IsPairTwist (.inr u) w (e.Wm K x') m') ∧
  (∀ j s t, e.IsDiagonalTwist x u j m (oo s t) → IsDivisibleVector L t →
    ∃ m', (m, m') ∈ e.DivisionRelation L x x' ∧ IsClusterTwist {.inr u, .inr j} (e.Wm K x') m') ∧
  (m ∈ e.FalseMeridians L x u → (m, 1) ∈ e.DivisionRelation L x x')
def TwistNameFact5 : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (u : K) y, Sc L x x' →
  ((IsPointPushingLoop (e.Wm K x) (.inr u) y ∧ (y, 1) ∈ e.DivisionRelation L x x') ↔ y ∈ cl (e.FalseMeridians L x u))
def B0 : Prop := ∀ m B, Sys m B → ∀ (J : Type) [Finite J] (a : M J), ∀ c ∈ ProfiniteFundamentalGroup a,
  Set.BijOn (tr B c c) (ProfiniteFundamentalGroup a) (ProfiniteFundamentalGroup a) ∧
  (∀ (J' : Type) (j : J' ↪ J), ∀ y ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg j) (tr B c c y) = 1 ↔ profinitePathMap (fg j) y = 1) ∧
  ∀ A y, IsClusterTwist A a y → (∃ y', IsClusterTwist A a y' ∧ tr B c c y = lp y' m) ∧
    (∃ y', IsClusterTwist A a y' ∧ tr B c c y' = lp y m) ∧ cl {lp y m} = cl {y} ∧
    cl {lp y m * lp y m} = cl {y * y}
def TwistNameFact6 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (x : X K) (u : K) c y y', f.E x c →
  tr B c c y = lp y' m →
  (∀ w q q', f.IsTwoTorsionTwist x u w y q → f.IsTwoTorsionTwist x u w y' q' → q' = q ᵥ* f.g0) ∧
  ∀ j s t, f.IsDiagonalTwist x u j y (oo s t) → IsClusterTwist {.inr u, .inr j} (f.Wm K x) y' →
    f.IsDiagonalTwist x u j y' (oo s (t ᵥ* f.g0))
def DivisionFact3 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (L : ℕ) (x x' : X K) c, Sc L x x' →
  f.E x c → ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K x),
  (tr B c c y ∈ Prod.fst '' f.DivisionRelation L x x' ↔ y ∈ Prod.fst '' f.DivisionRelation L x x') ∧
  ((tr B c c y, 1) ∈ f.DivisionRelation L x x' ↔ (y, 1) ∈ f.DivisionRelation L x x')
def DivisionFact4 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (L : ℕ) (x x' : X K) c, Sc L x x' →
  f.E x c → ∃ α : G (MM K) → G (MM K), Set.BijOn α (ProfiniteFundamentalGroup (f.Wm K x')) (ProfiniteFundamentalGroup (f.Wm K x')) ∧
    ContinuousOn α (ProfiniteFundamentalGroup (f.Wm K x')) ∧
    (∀ g ∈ ProfiniteFundamentalGroup (f.Wm K x'), ∀ h ∈ ProfiniteFundamentalGroup (f.Wm K x'), α (g * h) = α g * α h) ∧
    ∀ q ∈ f.DivisionRelation L x x', (tr B c c q.1, α q.2) ∈ f.DivisionRelation L x x'
def D0 : Prop := ∀ (K : Type) [Finite K],
  (∀ A : K → V, (∀ i, ‖zz Complex.I (A i)‖ < 1) →
    (IsAdmissibleTuple A ↔ (∀ i, A i ≠ 0) ∧ ∀ i j, i ≠ j → A i ≠ A j ∧ A i ≠ -A j)) ∧
  (∀ (x y : X K) g s, IsDeckRelated x y g s 0 → HasFreeRayToOrigin x → HasFreeRayToOrigin y) ∧
  (∀ x y : X K, HasFreeRayToOrigin x → HasFreeRayToOrigin y → ∃ p : Path x y, ∀ a, HasFreeRayToOrigin (p a)) ∧
  ∀ (K' : Type) (j : K' ↪ K) (x y : X K) (p' : Path (sx j x) (sx j y)), HasFreeRayToOrigin x → HasFreeRayToOrigin y →
    (∀ a, HasFreeRayToOrigin (p' a)) → ∃ p : Path x y, (∀ a, HasFreeRayToOrigin (p a)) ∧ umap (sx j) (discretePathClass p) = discretePathClass p'
def D1 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K), HasFreeRayToOrigin x →
  (∃ Γ : Subgroup (G (MM K)), e.AuxiliaryModuliSubset x = Γ ∧ Γ ≤ ProfiniteFundamentalGroup (e.Wm K x)) ∧
  (∀ g (s : K → ℤˣ), G2 g → ∃ y ∈ e.AuxiliaryModuliSubset x, (g = 1 → profinitePathMap (fg .inl) y = 1) ∧
    ∀ i, e.om x i y = aff ((s i : ℤ) • g.1.map Int.cast) 0) ∧
  profinitePathMap (fg .inl) '' e.AuxiliaryModuliSubset x = ProfiniteFundamentalGroup (fg .inl (e.Wm K x)) ∧
  (∀ (K' : Type) [Finite K'] (j : K' ↪ K), profinitePathMap (fg (sb j)) '' e.AuxiliaryModuliSubset x = e.AuxiliaryModuliSubset (sx j x)) ∧
  ∀ (x' : X K) (p : Path x x'), (∀ a, HasFreeRayToOrigin (p a)) →
    ∀ y, y ∈ e.AuxiliaryModuliSubset x ↔ e.w (cls p) * y * (e.w (cls p))⁻¹ ∈ e.AuxiliaryModuliSubset x'
def D2 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K), x.1.1 = I →
  (∀ i, ‖zz Complex.I (x.1.2 i)‖ < 1) → (∃! T, e.IsHalfTurnLoop 1 x T) ∧ ∀ T, e.IsHalfTurnLoop 1 x T →
  T ∈ e.AuxiliaryModuliSubset x ∧ (∀ i, e.om x i T = oo (-1) 0) ∧
  (∀ (K' : Type) [Finite K'] (j : K' ↪ K), e.IsHalfTurnLoop 1 (sx j x) (profinitePathMap (fg (sb j)) T)) ∧
  ∀ (x' : X K) (p : Path x x') T', (∀ a i, ‖zz Complex.I ((p a).1.2 i)‖ < 1) → x'.1.1 = I →
    e.IsHalfTurnLoop 1 x' T' → T' = e.w (cls p) * T * (e.w (cls p))⁻¹
def D3 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) T, x.1.1 = I →
  (∀ i, ‖zz Complex.I (x.1.2 i)‖ < 1) → e.IsHalfTurnLoop 1 x T → ∀ y ∈ e.AuxiliaryModuliSubset x, Commute y T
def D4 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) T, x.1.1 = I →
  (∀ i, ‖zz Complex.I (x.1.2 i)‖ < 1) → e.IsHalfTurnLoop 1 x T → IsClusterTwist ({.inl 1, .inl 2}ᶜ) (e.Wm K x) T
def D5 : Prop := ∀ W, PillowcaseCoordinate W → ∀ δ > 0, ∃ ρ > 0, ∀ v, ¬ Pole v → ‖W I v - W I 0‖ < ρ →
  ∃ t, ‖zz Complex.I (v - (2 : ℝ) • rv t)‖ < δ
def D6 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K) (u : K) T, x.1.1 = I →
  (∀ i, ‖zz Complex.I (x.1.2 i)‖ < 1) → e.IsHalfTurnLoop 1 x T →
  ∀ y, IsPointPushingLoop (e.Wm K x) (.inr u) y → Commute y T → y ∈ e.AuxiliaryModuliSubset x
def El.RestLoopClasses (e : El) {K : Type} [Finite K] (x : X K) : Set (G (MM K) × PathGroupoidUniversalGroup (MM Empty)) :=
  {q | ∃ (y : X K) (p : Path x y), (∀ a, (p a).1.2 = x.1.2) ∧ e.Wm K y = e.Wm K x ∧
    q = (e.w (cls p), umap ((e.Wm Empty).comp (sx ⟨Empty.elim, fun a => a.elim⟩)) (discretePathClass p))}
def J1 : Prop := ∀ (e : El) (K : Type) [Finite K] (x : X K), (∀ i n, ∃ q : ℚ, x.1.2 i n = q) →
  ∃ Γ : Subgroup (G (MM K) × PathGroupoidUniversalGroup (MM Empty)), e.RestLoopClasses x = Γ ∧ (∀ b, (b, 1) ∈ Γ → b = 1) ∧
    (Γ.map (MonoidHom.snd _ _)).relIndex
      (T.DiscreteFundamentalGroup (e.Wm Empty (sx ⟨Empty.elim, fun a => a.elim⟩ x))) ≠ 0
def T2 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (x : X K) c, f.E x c →
  (∀ x' : X K, x'.1.1 = I → ∀ p ∈ P x x', f.E x' (mv B c (f.w p) (f.w p))) ∧
  (∀ (K' : Type) [Finite K'] (j : K' ↪ K) c', c' ∈ ProfiniteFundamentalGroup (f.Wm K' (sx j x)) →
    GaugeLiesOver B (sb j) (f.Wm K x) c c' → f.E (sx j x) c') ∧
  ∀ (x' : X K) (a : K → ℤ), IsDeckRelated x x' 1 1 (fun i _ => a i) → f.E x' c
def T1 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (x : X K) (i : K), x.1.1 = I →
  ∀ c ∈ ProfiniteFundamentalGroup (f.Wm K x), GaugeLiesOver B .inl (f.Wm K x) c f.c4 → ∃ s t, ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K x),
    aff f.g0 0 * oo s t * f.om x i (tr B c c y) = f.om x i y * (aff f.g0 0 * oo s t)
def T3 : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (z : X K) T, z.1.1 = I →
  (∀ i, ‖z.1.2 i‖ ≤ 1 / 2) → f.IsHalfTurnLoop 1 z T → ∃ c, f.E z c ∧ tr B c c T = lp T m
def T4 : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (z x x1 x' : X K) t (σ : Path x' x),
  HasFreeRayToOrigin z → IsDeckRelated z x1 1 1 t → Sc L x1 x' → (∀ i, (L : ℝ) • x.1.2 i = (2 : ℝ) • rv (t i)) →
  (∀ r, (σ r).1.1 = z.1.1 ∧ (σ r).1.2 = x.1.2 + ((1 - (r : ℝ)) / L) • z.1.2) →
  e.ModuliLoopsAtRest x = {y | ∃ a ∈ e.AuxiliaryModuliSubset z, ∃ b, (a, b) ∈ e.DivisionRelation L x1 x' ∧ y = e.w (cls σ) * b * (e.w (cls σ))⁻¹}

end PadicSections.GrothendieckTeichmullerTheory.R
