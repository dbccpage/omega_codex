import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

abbrev PuncturedLineFamily {Z I : Type} [TopologicalSpace Z] (τ : C(Z, PlaneConfiguration I)) : Type :=
  {w : Z × ℂ // w.2 ∉ Set.range (τ w.1).1}

section
variable {Z I : Type} [TopologicalSpace Z] (τ : C(Z, PlaneConfiguration I))

def PuncturedLineFamily.pr : C(PuncturedLineFamily τ, Z) := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

def PuncturedLineFamily.fib (z : Z) : C(PuncturedLine (τ z), PuncturedLineFamily τ) :=
  ⟨fun w => ⟨(z, w.1), w.2⟩, (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

theorem PuncturedLineFamily.up_cont : Continuous (fun (w : PuncturedLineFamily τ) (o : Option I) => o.elim w.1.2 (τ w.1.1).1) := by
  refine continuous_pi fun o => ?_
  cases o with
  | none => exact continuous_snd.comp continuous_subtype_val
  | some i => exact (continuous_apply i).comp (continuous_subtype_val.comp
      (τ.continuous.comp (PuncturedLineFamily.pr τ).continuous))

def PuncturedLineFamily.up : C(PuncturedLineFamily τ, M (Option I)) :=
  mk.comp ⟨fun w => ⟨fun o => o.elim w.1.2 (τ w.1.1).1, elim_inj (τ w.1.1) ⟨w.1.2, w.2⟩⟩,
    (PuncturedLineFamily.up_cont τ).subtype_mk _⟩
end

def fill {I J : Type} (j : J ↪ I) (a : PlaneConfiguration I) : C(PuncturedLine a, PuncturedLine (forgetConfiguration j a)) :=
  ⟨fun z => ⟨z.1, fun ⟨i, h⟩ => z.2 ⟨j i, h⟩⟩, continuous_subtype_val.subtype_mk _⟩

def IsCuspLoop {I : Type} (a : PlaneConfiguration I) (i : I) (x : PuncturedLine a) (g : G (PuncturedLine a)) : Prop :=
  ∃ (b : PuncturedLine a) (γ : Path b b), (∀ k, k ≠ i → ‖b.1 - a.1 i‖ < ‖a.1 k - a.1 i‖) ∧
    (∀ s : unitInterval, (γ s).1 =
      a.1 i + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (b.1 - a.1 i)) ∧
    ∃ t ∈ P b x, g = t * cls γ * t⁻¹

def IsO {I : Type} (a : PlaneConfiguration I) (x : PuncturedLine a) (g : G (PuncturedLine a)) : Prop :=
  ∃ (b : PuncturedLine a) (γ : Path b b), (∀ k, ‖a.1 k‖ < ‖b.1‖) ∧
    (∀ s : unitInterval, (γ s).1 = Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * b.1) ∧
    ∃ t ∈ P b x, g = t * cls γ * t⁻¹

def ConfigurationFact : Prop := ∀ (I : Type) [Finite I],
  PathConnectedSpace (PlaneConfiguration I) ∧ PathConnectedSpace (M I) ∧ ∀ a : PlaneConfiguration I, PathConnectedSpace (PuncturedLine a)

def ContinuousNormalForm : Prop := ∀ (I : Type) (i k : I), i ≠ k → ∃ ν : C(M I, PlaneConfiguration I),
  ∀ a, mk (ν a) = a ∧ (ν a).1 i = 0 ∧ (ν a).1 k = 1

def FibreSequence : Prop := ∀ (I : Type) [Finite I] [Nontrivial I] (a : PlaneConfiguration I) (x y : PuncturedLine a),
  Set.BijOn (profinitePathMap (inc a)) (P x y)
    {g | g ∈ P (inc a x) (inc a y) ∧ profinitePathMap (fg Function.Embedding.some) g = 1}

def Up : Prop := ∀ (I J : Type) [Finite I] (j : J ↪ I) (a b : M I),
  Set.SurjOn (profinitePathMap (fg j)) (P a b) (P (fg j a) (fg j b))

def FloorIsFibreProduct : Prop := ∀ (Z I : Type) [TopologicalSpace Z] [Finite I] [Nontrivial I]
  (τ : C(Z, PlaneConfiguration I)) (w w' : PuncturedLineFamily τ),
  Set.BijOn (fun p => (profinitePathMap (PuncturedLineFamily.pr τ) p, profinitePathMap (PuncturedLineFamily.up τ) p)) (P w w')
    {q | q.1 ∈ P w.1.1 w'.1.1 ∧ q.2 ∈ P (PuncturedLineFamily.up τ w) (PuncturedLineFamily.up τ w') ∧
      profinitePathMap (mk.comp τ) q.1 = profinitePathMap (fg Function.Embedding.some) q.2}

def FillingPointsSurjective : Prop := ∀ (I J : Type) [Finite I] (j : J ↪ I) (a : PlaneConfiguration I) (x y : PuncturedLine a),
  Set.SurjOn (profinitePathMap (fill j a)) (P x y) (P (fill j a x) (fill j a y)) ∧
  ∀ g ∈ ProfiniteFundamentalGroup x, profinitePathMap (fill j a) g = 1 ↔
    g ∈ (Subgroup.closure {c | ∃ i, i ∉ Set.range j ∧ IsCuspLoop a i x c}).topologicalClosure

def Fr : Prop := ∀ (n : ℕ) (a : PlaneConfiguration (Fin n)) (x : PuncturedLine a), ∃ c : Fin n → G (PuncturedLine a),
  (∀ i, c i ∈ PathClassesBetween x x ∧ IsCuspLoop a i x (c i)) ∧ IsO a x (List.ofFn c).prod ∧
  (Subgroup.closure (Set.range c) : Set (G (PuncturedLine a))) = PathClassesBetween x x ∧
  Set.BijOn (Hat.lift (FreeGroup.lift c)) Set.univ (P x x)

def TwistsAndCuspLoopsSingleClass : Prop := ∀ (I : Type) [Finite I],
  (∀ (A : Set I) (a : M I), ∃ g ∈ PathClassesBetween a a, ∀ g', IsClusterTwist A a g' ↔ ∃ c ∈ ProfiniteFundamentalGroup a, g' = c * g * c⁻¹) ∧
  ∀ (a : PlaneConfiguration I) (x : PuncturedLine a),
    (∀ i, ∃ g ∈ PathClassesBetween x x, ∀ g', IsCuspLoop a i x g' ↔ ∃ c ∈ ProfiniteFundamentalGroup x, g' = c * g * c⁻¹) ∧
    (∃ g ∈ PathClassesBetween x x, ∀ g', IsO a x g' ↔ ∃ c ∈ ProfiniteFundamentalGroup x, g' = c * g * c⁻¹) ∧
    (∀ i g, IsCuspLoop a i x g → IsClusterTwist {none, some i} (inc a x) (profinitePathMap (inc a) g)) ∧
    ∀ g, IsO a x g → IsClusterTwist (Set.range some) (inc a x) (profinitePathMap (inc a) g)⁻¹

def Cov : Prop := ∀ (Y X : Type) [TopologicalSpace Y] [TopologicalSpace X] (f : C(Y, X)),
  IsCoveringMap f → (∀ x, (f ⁻¹' {x}).Finite) → ∀ (y : Y) (x' : X), ∀ p ∈ P (f y) x',
    ∃! q : Y × G Y, f q.1 = x' ∧ q.2 ∈ P y q.1 ∧ profinitePathMap f q.2 = p

def SimpleRootsCovering : Prop := ∀ (X : Type) [TopologicalSpace X] (n : ℕ) (R : X → ℂ[X]),
  (∀ k, Continuous fun x => (R x).coeff k) → (∀ x, (R x).natDegree = n ∧ (R x).Separable) →
  IsCoveringMap (fun w : {w : X × ℂ // (R w.1).eval w.2 = 0} => w.1.1)

def TeichmullerAuxProperty : Prop := ∀ (I : Type) [Finite I] (a : M I), ∀ c ∈ ProfiniteFundamentalGroup a, (∀ g ∈ ProfiniteFundamentalGroup a, c * g = g * c) → c = 1

def FibreGroupCentraliserTrivial : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (x : PuncturedLine a), ∀ c ∈ ProfiniteFundamentalGroup (inc a x),
  (∀ g ∈ ProfiniteFundamentalGroup x, c * profinitePathMap (inc a) g = profinitePathMap (inc a) g * c) → c = 1

def TwistPowerCentraliser : Prop := ∀ (I : Type) [Finite I] (i : I) (a : M (Option I)) (t : G (M (Option I))),
  IsClusterTwist {none, some i} a t →
  (∀ n : ℕ, 0 < n → ∀ c ∈ ProfiniteFundamentalGroup a, c * t ^ n = t ^ n * c → c * t = t * c) ∧
  (∀ c ∈ ProfiniteFundamentalGroup a, c * t = t * c → profinitePathMap (fg Function.Embedding.some) c = 1 → ∃ m, c = zp t m) ∧
  ∀ g ∈ ProfiniteFundamentalGroup (fg Function.Embedding.some a), ∃ c ∈ ProfiniteFundamentalGroup a, c * t = t * c ∧
    profinitePathMap (fg Function.Embedding.some) c = g

structure Base : Prop where
  cn : ConfigurationFact
  nf : ContinuousNormalForm
  ex : FibreSequence
  up : Up
  fp : FloorIsFibreProduct
  fi : FillingPointsSurjective
  fr : Fr
  on : TwistsAndCuspLoopsSingleClass
  cv : Cov
  ro : SimpleRootsCovering
  ce : TeichmullerAuxProperty
  as : FibreGroupCentraliserTrivial
  cx : TwistPowerCentraliser

end PadicSections.GrothendieckTeichmullerTheory
