import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
section
variable {I J : Type}
def rc (o : I ↪ ℝ) : PlaneConfiguration I := ⟨fun i => (o i : ℂ), fun _ _ h => o.injective (Complex.ofReal_injective h)⟩
def Itv (o : I ↪ ℝ) (A : Set I) : Prop := ∀ i ∈ A, ∀ k ∈ A, ∀ j, o i ≤ o j → o j ≤ o k → j ∈ A
def AreCompatibleSets (A B : Set I) : Prop := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
def Lam (L : List (Set I)) : Prop := ∀ A ∈ L, ∀ B ∈ L, AreCompatibleSets A B
def Frm (o : I ↪ ℝ) (a : M I) (g : Set I → G (M I)) : Prop :=
  ∃ p ∈ P (mk (rc o)) a, ∀ (A : Set I) (γ : Path (rc o) (rc o)), Turn A γ →
    g A = p * profinitePathMap mk (cls γ) * p⁻¹
def Tor (o : I ↪ ℝ) (L : List (Set I)) (a : M I) (g : Set I → G (M I)) : Prop :=
  Frm o a g ∧ Lam L ∧ ∀ A ∈ L, Itv o A
def multiTwist (L : List (Set I)) (g : Set I → G (M I)) : G (M I) := (L.map g).prod
def tor (L : List (Set I)) (g : Set I → G (M I)) : Subgroup (G (M I)) := cl (g '' {A | A ∈ L})
def dec (L : List (Set I)) (a : M I) (g : Set I → G (M I)) : Subgroup (G (M I)) :=
  ProfiniteFundamentalGroup a ⊓ Subgroup.centralizer (g '' {A | A ∈ L})
def ForgetKernel (j : J ↪ I) (a : M I) : Subgroup (G (M I)) := ProfiniteFundamentalGroup a ⊓ (profinitePathMap (fg j)).toMonoidHom.ker
def PointPushingSubgroup (u : I) (a : M I) : Subgroup (G (M I)) := ForgetKernel (Function.Embedding.subtype (· ≠ u)) a
def Sib (L : List (Set I)) (A : Set I) (i j : I) : Prop := i = j ∨ ∃ B ∈ L, B ⊂ A ∧ i ∈ B ∧ j ∈ B
def IsChildRepresentative (L : List (Set I)) (A : Set I) (k : J ↪ I) : Prop :=
  (A ∈ L ∨ A = Set.univ) ∧ (∀ j, k j ∈ A) ∧ ∀ i ∈ A, ∃! j, Sib L A i (k j)
def IsPositiveMultiTwistPower (a : M I) (A : Set I) (τ : G (M I)) : Prop :=
  ∃ o L g, ∃ k : ℕ, Tor o L a g ∧ A ∈ L ∧ 0 < k ∧ τ = multiTwist L g ^ k
def cuspCondition₂ (u : I) : Option I → Set I
  | none => {u}ᶜ
  | some p => {u, p}
def IsWindingHom {X : Type} [TopologicalSpace X] (f : X → ℂ) (w : G X →ₜ* ProfiniteInt₃) : Prop :=
  ∀ (x : X) (γ : Path x x) (θ : C(unitInterval, ℂ)) (n : ℤ), (∀ s, f (γ s) = Complex.exp (θ s)) →
    θ 1 - θ 0 = 2 * Real.pi * Complex.I * n → w (cls γ) = zi n
def IsRatioWinding (i j k l : I) (w : G (M I) →ₜ* ProfiniteInt₃) : Prop :=
  IsWindingHom (fun a : PlaneConfiguration I => (a.1 i - a.1 j) / (a.1 k - a.1 l)) (w.comp (profinitePathMap mk))
open Classical in
def cnt (L : List (Set I)) (m : Set I → ℤ) (i j : I) : ℤ :=
  (L.map fun A => if i ∈ A ∧ j ∈ A then m A else 0).sum
end
namespace ModuliFrameLemmas
def FrameProperties₂ : Prop := ∀ (I : Type) [Finite I] (o : I ↪ ℝ) (a : M I),
  (∃ g, Frm o a g) ∧ (∀ A, Itv o A ↔ ∃ γ : Path (rc o) (rc o), Turn A γ) ∧ ∀ g, Frm o a g →
  (∀ A, Itv o A → g A ∈ ProfiniteFundamentalGroup a ∧ IsClusterTwist A a (g A)) ∧
  (∀ A : Set I, A.Subsingleton ∨ A = Set.univ → g A = 1) ∧
  (∀ a', ∀ q ∈ P a a', Frm o a' fun A => q * g A * q⁻¹) ∧
  (∀ (o' : I ↪ ℝ) a' g', (∀ i j, o i < o j ↔ o' i < o' j) → Frm o' a' g' →
    ∃ q ∈ P a a', ∀ A, Itv o A → g' A = q * g A * q⁻¹) ∧
  ∀ (J : Type) (j : J ↪ I), ∃ g', Frm (j.trans o) (fg j a) g' ∧
    ∀ A, Itv o A → profinitePathMap (fg j) (g A) = g' (j ⁻¹' A)
def BraidRelationsLastPoint : Prop := ∀ (I : Type) (n : ℕ) (e : Fin (n + 1) ≃ I) (o : I ↪ ℝ) (a : M I) g,
  2 ≤ n → StrictMono (o ∘ e) → Frm o a g →
  let t : ℕ → ℕ → G (M I) := fun b c => g (e '' {k | b ≤ k.1 ∧ k.1 < c})
  let y : ℕ → G (M I) := fun i => t i (n + 1) * (t i n)⁻¹
  let x : ℕ → G (M I) := fun i => y i * (y (i + 1))⁻¹
  (∀ A B, Itv o A → Itv o B → AreCompatibleSets A B → Commute (g A) (g B)) ∧
  Free (fun i : Fin n => x i) ∧ cl (x '' Set.Iio n) = PointPushingSubgroup (e (Fin.last n)) a ∧
  (∀ b c i, b ≤ i → i < c → c ≤ n → Commute (t b c * seg x b c) (x i)) ∧
  ∀ i : Fin n, IsClusterTwist {e (Fin.last n), e i.castSucc} a (x i)
def ForgetSurjective : Prop := ∀ (I : Type) [Finite I] (a b : M I),
  (Nat.card I ≤ 2 → ProfiniteFundamentalGroup a = ⊥) ∧ ∀ (J : Type) (j : J ↪ I),
    Set.SurjOn (profinitePathMap (fg j)) (P a b) (P (fg j a) (fg j b)) ∧
    ∀ u, Set.range j = {u}ᶜ → ForgetKernel j a = PointPushingSubgroup u a
def WindingStatement : Prop := (∀ (X : Type) [TopologicalSpace X] (f : C(X, ℂ)), (∀ x, f x ≠ 0) →
    (∃ w, IsWindingHom f w) ∧ (∀ w w' x, IsWindingHom f w → IsWindingHom f w' → ∀ p ∈ ProfiniteFundamentalGroup x, w p = w' p) ∧
    ∀ (f' : C(X, ℂ)) w w' w'' x, (∀ x, f' x ≠ 0) → IsWindingHom f w → IsWindingHom f' w' → IsWindingHom (f * f') w'' →
      ∀ p ∈ ProfiniteFundamentalGroup x, w'' p = w p * w' p) ∧
  ∀ (I : Type) [Finite I] (i j k l : I), i ≠ j → k ≠ l → (∃ w, IsRatioWinding i j k l w) ∧ ∀ w, IsRatioWinding i j k l w →
    (∀ w' a, IsRatioWinding i j k l w' → ∀ p ∈ ProfiniteFundamentalGroup a, w p = w' p) ∧
    ∀ A a t, IsClusterTwist A a t → w t = zi (cnt [A] 1 i j - cnt [A] 1 k l)
def LaminarListsHaveOrders : Prop := ∀ (I : Type) [Finite I],
  (∀ L : List (Set I), Lam L → (∃ o, ∀ A ∈ L, Itv o A) ∧
    (∀ u, ∃ o : I ↪ ℝ, (∀ A ∈ L, Itv o A) ∧ ∀ i, o i ≤ o u) ∧
    ∀ A, A ∈ L ∨ A = Set.univ → ∃ (S : Set I), IsChildRepresentative L A (Function.Embedding.subtype (· ∈ S))) ∧
  ∀ v : I → I → ℤ, (∀ i j, v i j = v j i) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → min (v i j) (v j k) ≤ v i k) →
    ∃ (L : List (Set I)) (n : ℤ), Lam L ∧ (∀ i j, i ≠ j → v i j = n + cnt L 1 i j) ∧
      ∀ A : Set I, A.Nontrivial → A ≠ Set.univ →
        (A ∈ L ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k ∉ A, v i k < v i j)
def TurnTransport : Prop := ∀ (I : Type) [Finite I] (A : Set I) (b b' : PlaneConfiguration I) (q : Path b b')
    (z : C(unitInterval, ℂ)) (γ : Path b b) (γ' : Path b' b'),
  (∀ s, ∀ i ∈ A, ∀ k ∉ A, ‖(q s).1 i - z s‖ < ‖(q s).1 k - z s‖) → Turn A γ → Turn A γ' →
  cls γ' = cls q * cls γ * (cls q)⁻¹
def SeparatedClustersFrame : Prop := ∀ (I : Type) [Finite I], ∃ κ : ℝ, ∀ (o : I ↪ ℝ) (L : List (Set I)) (b : PlaneConfiguration I),
  Lam L → (∀ A ∈ L, Itv o A) →
  (∀ A ∈ L, ∀ i ∈ A, ∀ j ∈ A, ∀ k ∉ A, κ * ‖b.1 i - b.1 j‖ < ‖b.1 i - b.1 k‖) →
  ∃ g, Frm o (mk b) g ∧ (∀ A ∈ L, ∀ γ : Path b b, Turn A γ → g A = profinitePathMap mk (cls γ)) ∧
    ∀ (m : Set I → ℤ) (n : ℤ) (γ : Path b b), (∀ i j s, ‖(γ s).1 i - (γ s).1 j -
      (b.1 i - b.1 j) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (n + cnt L m i j : ℤ))‖
        ≤ ‖b.1 i - b.1 j‖ / 2) → profinitePathMap mk (cls γ) = (L.map fun A => g A ^ m A).prod
def TorusReordering : Prop := ∀ (I : Type) [Finite I] (a : M I) (o' : I ↪ ℝ),
  (∀ o L g, Tor o L a g → (∀ A ∈ L, Itv o' A) → ∃ g', Frm o' a g' ∧ ∀ A ∈ L, g' A = g A) ∧
  ∀ A t, IsClusterTwist A a t → Itv o' A → ∃ g, Frm o' a g ∧ g A = t
def IsAsymptoticToMonomials {I : Type} (a : ℂ → I → ℂ) (v : I → I → ℤ) : Prop := ∀ i j, i ≠ j → ∃ l : ℂ, l ≠ 0 ∧
  Filter.Tendsto (fun w => (a w i - a w j) / w ^ v i j) (nhdsWithin 0 {0}ᶜ) (nhds l)
def ArcLoopsArePositiveMultiTwists : Prop := ∀ (I : Type) [Finite I] (a : ℂ → I → ℂ) (v : I → I → ℤ), IsAsymptoticToMonomials a v →
  ∃ ε > 0, ∀ (w : ℂ) (b : PlaneConfiguration I) (γ : Path b b), w ≠ 0 → ‖w‖ < ε →
    (∀ s, (γ s).1 = a (w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))) →
    (∀ o L (n : ℤ), Lam L → (∀ A ∈ L, Itv o A) → (∀ i j, i ≠ j → v i j = n + cnt L 1 i j) →
      ∃ g, Tor o L (mk b) g ∧ profinitePathMap mk (cls γ) = multiTwist L g) ∧
    ∀ A : Set I, A.Nontrivial → (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k ∉ A, v i k < v i j) →
      IsPositiveMultiTwistPower (mk b) A (profinitePathMap mk (cls γ))
def MultiTwistAuxStatement : Prop := ∀ (I : Type) [Finite I] (a : M I), ∀ p ∈ ProfiniteFundamentalGroup a,
  p ∈ dr (ProfiniteFundamentalGroup a) ↔ ∀ i j k l w, i ≠ j → k ≠ l → IsRatioWinding i j k l w → w p = 1
open Classical in
def TorusEmbedsInAbelianisation : Prop := ∀ (I : Type) [Finite I] o L (a : M I) g, Tor o L a g →
  (∀ p, p ∈ tor L g ↔ ∃ m : Set I → ProfiniteInt₃, p = (L.dedup.map fun A => zp (g A) (m A)).prod) ∧
  tor L g ⊓ dr (ProfiniteFundamentalGroup a) = ⊥ ∧ ∀ m : Set I → ProfiniteInt₃, (L.map fun A => zp (g A) (m A)).prod = 1 →
    ∀ A ∈ L, A.Nontrivial → A ≠ Set.univ → m A = 1
def LastPointFixedGroup : Prop := ∀ (I : Type) [Finite I] (o : I ↪ ℝ) L (a : M I) g (u : I) (k : ℕ), Tor o L a g →
  (∀ i, o i ≤ o u) → 0 < k → ∀ p ∈ PointPushingSubgroup u a, Commute (multiTwist L g ^ k) p →
  p ∈ cl {y | ∃ B, u ∈ B ∧ Itv o B ∧ (∀ A ∈ L, AreCompatibleSets A B ∧ AreCompatibleSets A (B \ {u})) ∧
    y = g B * (g (B \ {u}))⁻¹}
def LastPointFixedGroupBase : Prop := ∀ (I : Type) [Finite I] (o : I ↪ ℝ) L (a : M I) g (u : I) (k : ℕ), Tor o L a g →
  (∀ i, o i ≤ o u) → 0 < k → ((∀ A ∈ L, u ∈ A → A = {u} ∨ A = Set.univ) ∨
    ∃ e, e ≠ u ∧ ∀ A ∈ L, A.Nontrivial → (u ∈ A ↔ e ∈ A)) →
  ∀ p ∈ PointPushingSubgroup u a, Commute (multiTwist L g ^ k) p →
  p ∈ cl {y | ∃ B, u ∈ B ∧ Itv o B ∧ (∀ A ∈ L, AreCompatibleSets A B ∧ AreCompatibleSets A (B \ {u})) ∧
    y = g B * (g (B \ {u}))⁻¹}
def CompatibleIntervalsLift : Prop := ∀ (I J : Type) [Finite I] (j : J ↪ I) (o : I ↪ ℝ) (L : List (Set I)) (B : Set J),
  Lam L → (∀ A ∈ L, Itv o A) → Itv (j.trans o) B → (∀ A ∈ L, AreCompatibleSets (j ⁻¹' A) B) →
  ∃ C, j ⁻¹' C = B ∧ Itv o C ∧ ∀ A ∈ L, AreCompatibleSets A C
def TwistStatement : Prop := ∀ (I : Type) [Finite I] o L (a : M I) g, Tor o L a g →
  dec L a g = cl (g '' {B | Itv o B ∧ ∀ A ∈ L, AreCompatibleSets A B}) ∧
  ∀ k : ℕ, 0 < k → ∀ c ∈ ProfiniteFundamentalGroup a, c * multiTwist L g ^ k * c⁻¹ ∈ tor L g → c ∈ dec L a g
def ForgetOntoCentralisers : Prop := ∀ (I J : Type) [Finite I] (j : J ↪ I) o L (a : M I) g, Tor o L a g →
  (∀ c ∈ ProfiniteFundamentalGroup (fg j a), (∀ A ∈ L, Commute c (profinitePathMap (fg j) (g A))) →
    ∃ d ∈ dec L a g, profinitePathMap (fg j) d = c) ∧
  ∀ o' g', Tor o' L a g' → (∀ A ∈ L, profinitePathMap (fg j) (g' A) = profinitePathMap (fg j) (g A)) →
    ∃ c ∈ ForgetKernel j a, ∀ A ∈ L, g' A = c * g A * c⁻¹
def FX : Prop := ∀ (I J : Type) [Finite I] o L (a : M I) g A (k : J ↪ I) (u : J), Tor o L a g →
  IsChildRepresentative L A k → (∀ i, Sib L A i (k u) → i = k u) →
  (3 ≤ Nat.card J → Set.BijOn (profinitePathMap (fg k)) (dec L a g ⊓ PointPushingSubgroup (k u) a : Subgroup _) (PointPushingSubgroup u (fg k a))) ∧
  (Nat.card J = 2 → dec L a g ⊓ PointPushingSubgroup (k u) a = cl {g A * (g (A \ {k u}))⁻¹})
def RepresentativeIndependence₂ : Prop := ∀ (I J : Type) [Finite I] o L (a : M I) g A (k k' : J ↪ I), Tor o L a g →
  IsChildRepresentative L A k → (∀ j, Sib L A (k' j) (k j)) → ∃ q ∈ P (fg k a) (fg k' a), ∀ d ∈ dec L a g,
    profinitePathMap (fg k') d = q * profinitePathMap (fg k) d * q⁻¹
def CentraliserNodeExtension : Prop := ∀ (I : Type) [Finite I] o L (a : M I) g, Tor o L a g →
  (∀ (J : Type) A (k : J ↪ I), IsChildRepresentative L A k → ∀ c ∈ ProfiniteFundamentalGroup (fg k a), ∃ d ∈ dec L a g, profinitePathMap (fg k) d = c ∧
    ∀ (J' : Type) A' (k' : J' ↪ I), IsChildRepresentative L A' k' → A' ≠ A → profinitePathMap (fg k') d = 1) ∧
  ∀ d ∈ dec L a g, d ∈ tor L g ↔
    ∀ A, A ∈ L ∨ A = Set.univ → ∃ (J : Type) (k : J ↪ I), IsChildRepresentative L A k ∧ profinitePathMap (fg k) d = 1
def CuspGroups₅ : Prop := ∀ (I : Type) [Finite I] (a : M I) (u : I) (p : Option I), p ≠ some u →
  (∀ t, IsClusterTwist (cuspCondition₂ u p) a t → t ∈ PointPushingSubgroup u a ∧ (∀ t', IsClusterTwist (cuspCondition₂ u p) a t' →
    ∃ c ∈ PointPushingSubgroup u a, t' = c * t * c⁻¹) ∧ (∀ k : ℕ, 0 < k → ∀ c ∈ PointPushingSubgroup u a,
      c * t ^ k * c⁻¹ ∈ cl {t} → c ∈ cl {t}) ∧
    ∀ q t', q ≠ some u → q ≠ p → IsClusterTwist (cuspCondition₂ u q) a t' → cl {t} ⊓ cl {t'} = ⊥) ∧
  ∀ τ, IsPositiveMultiTwistPower a (cuspCondition₂ u p) τ → ∃ t, IsClusterTwist (cuspCondition₂ u p) a t ∧ ∀ c ∈ PointPushingSubgroup u a, Commute τ c ↔ c ∈ cl {t}
def OpenFibreSubgroupTrivialCentraliser : Prop := ∀ (I : Type) [Finite I] (a : M I) (u : I) (U : Subgroup (G (M I))),
  OpenIn U (PointPushingSubgroup u a) → ∀ c ∈ ProfiniteFundamentalGroup a, (∀ s ∈ U, Commute c s) → c = 1
def ModuliFrameFact : Prop := ∀ (I : Type) [Finite I] (a : M I) (S : Set (G (M I))) (r : I → ℕ),
  Set.InjOn r {i | 0 < r i} → (∀ u, 0 < r u → ∃ p q : Option {i // r i ≤ r u},
    p ≠ q ∧ p ≠ some ⟨u, le_rfl⟩ ∧ q ≠ some ⟨u, le_rfl⟩ ∧ ∃ s ∈ S, ∃ s' ∈ S,
      IsPositiveMultiTwistPower (fg (.subtype fun i => r i ≤ r u) a) (cuspCondition₂ ⟨u, le_rfl⟩ p) (profinitePathMap (fg (.subtype fun i => r i ≤ r u)) s) ∧
      IsPositiveMultiTwistPower (fg (.subtype fun i => r i ≤ r u) a) (cuspCondition₂ ⟨u, le_rfl⟩ q) (profinitePathMap (fg (.subtype fun i => r i ≤ r u)) s')) →
  ∀ c ∈ ForgetKernel (.subtype fun i => r i = 0) a, (∀ s ∈ S, Commute c s) → c = 1
structure All : Prop where
  fr : FrameProperties₂
  sb : BraidRelationsLastPoint
  on : ForgetSurjective
  wd : WindingStatement
  ord : LaminarListsHaveOrders
  tp : TurnTransport
  sep : SeparatedClustersFrame
  ro : TorusReordering
  arc : ArcLoopsArePositiveMultiTwists
  ab : MultiTwistAuxStatement
  te : TorusEmbedsInAbelianisation
  tw : TwistStatement
  tl : ForgetOntoCentralisers
  fx : FX
  di : RepresentativeIndependence₂
  nd : CentraliserNodeExtension
  cu : CuspGroups₅
  as : OpenFibreSubgroupTrivialCentraliser
  moduliFrame : ModuliFrameFact
def Top : Prop := ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → All
def Out : Prop := All → FibreSequence → TeichmullerAuxProperty ∧ FibreGroupCentraliserTrivial ∧ TwistPowerCentraliser
end ModuliFrameLemmas
end PadicSections.GrothendieckTeichmullerTheory
end
