import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

section
variable (X : Type) [TopologicalSpace X]

abbrev Arr : Type := (x : X) × (y : X) × Path x y

def pRel : Set (FreeGroup (Arr X)) :=
  {r | (∃ (x y z : X) (p : Path x y) (q : Path y z),
      r = .of ⟨y, z, q⟩ * .of ⟨x, y, p⟩ * (.of ⟨x, z, p.trans q⟩)⁻¹) ∨
    ∃ (x y : X) (p q : Path x y), p.Homotopic q ∧ r = .of ⟨x, y, p⟩ * (.of ⟨x, y, q⟩)⁻¹}

def PathGroupoidUniversalGroup : Type := PresentedGroup (pRel X)
instance : Group (PathGroupoidUniversalGroup X) := inferInstanceAs (Group (PresentedGroup (pRel X)))
abbrev G : Type := Hat (PathGroupoidUniversalGroup X)
end

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def discretePathClass {x y : X} (p : Path x y) : PathGroupoidUniversalGroup X := PresentedGroup.of (rels := pRel X) ⟨x, y, p⟩

theorem ucls_path_trans {x y z : X} (p : Path x y) (q : Path y z) :
    discretePathClass (p.trans q) = discretePathClass q * discretePathClass p := by
  have h := PresentedGroup.one_of_mem (rels := pRel X) (Or.inl ⟨x, y, z, p, q, rfl⟩)
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
  exact h.symm

theorem ucls_eq_of_homotopic {x y : X} {p q : Path x y} (H : p.Homotopic q) : discretePathClass p = discretePathClass q := by
  have h := PresentedGroup.one_of_mem (rels := pRel X) (Or.inr ⟨x, y, p, q, H, rfl⟩)
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h

def PathGroupoidUniversalGroup.lift {H : Type} [Group H] (φ : ∀ x y : X, Path x y → H)
    (h1 : ∀ x y z p q, φ x z (p.trans q) = φ y z q * φ x y p)
    (h2 : ∀ x y p q, p.Homotopic q → φ x y p = φ x y q) : PathGroupoidUniversalGroup X →* H :=
  PresentedGroup.toGroup (rels := pRel X) (f := fun a => φ a.1 a.2.1 a.2.2) (by
    rintro r (⟨x, y, z, p, q, rfl⟩ | ⟨x, y, p, q, H, rfl⟩)
    · simp [h1]
    · simp [h2 x y p q H])

theorem PathGroupoidUniversalGroup.lift_apply_ucls {H : Type} [Group H] (φ : ∀ x y : X, Path x y → H) (h1 h2) {x y : X}
    (p : Path x y) : PathGroupoidUniversalGroup.lift φ h1 h2 (discretePathClass p) = φ x y p :=
  PresentedGroup.toGroup.of _

def umap (f : C(X, Y)) : PathGroupoidUniversalGroup X →* PathGroupoidUniversalGroup Y :=
  PathGroupoidUniversalGroup.lift (fun _ _ p => discretePathClass (p.map f.continuous))
    (fun _ _ _ p q => by rw [Path.map_trans, ucls_path_trans])
    (fun _ _ _ _ H => ucls_eq_of_homotopic (H.map f))

def cls {x y : X} (p : Path x y) : G X := Hat.of (discretePathClass p)

def curveClass₂ (γ : C(unitInterval, X)) : G X := cls (⟨γ, rfl, rfl⟩ : Path (γ 0) (γ 1))

def profinitePathMap (f : C(X, Y)) : G X →ₜ* G Y := Hat.lift (Hat.of.comp (umap f))

def PathClassesBetween (x y : X) : Set (G X) := Set.range (cls : Path x y → G X)
def P (x y : X) : Set (G X) := closure (PathClassesBetween x y)

def ProfiniteFundamentalGroup (x : X) : Subgroup (G X) := (Subgroup.closure (PathClassesBetween x x)).topologicalClosure
end

abbrev PlaneConfiguration (I : Type) : Type := {a : I → ℂ // Function.Injective a}

def affineSetoid (I : Type) : Setoid (PlaneConfiguration I) where
  r a b := ∃ c d : ℂ, c ≠ 0 ∧ ∀ i, b.1 i = c * a.1 i + d
  iseqv := ⟨fun _ => ⟨1, 0, one_ne_zero, fun _ => by ring⟩,
    fun ⟨c, d, h, e⟩ => ⟨c⁻¹, -(c⁻¹ * d), inv_ne_zero h, fun i => by rw [e]; field_simp; ring⟩,
    fun ⟨c, d, h, e⟩ ⟨c', d', h', e'⟩ =>
      ⟨c' * c, c' * d + d', mul_ne_zero h' h, fun i => by rw [e', e]; ring⟩⟩

abbrev M (I : Type) : Type := Quotient (affineSetoid I)

section
variable {I J : Type}

def mk : C(PlaneConfiguration I, M I) := ⟨Quotient.mk (affineSetoid I), continuous_quotient_mk'⟩

theorem continuous_forgetConfiguration_coord (j : J ↪ I) : Continuous (fun (a : PlaneConfiguration I) (i : J) => a.1 (j i)) :=
  continuous_pi fun i => (continuous_apply (j i)).comp continuous_subtype_val

def forgetConfiguration (j : J ↪ I) : C(PlaneConfiguration I, PlaneConfiguration J) :=
  ⟨fun a => ⟨fun i => a.1 (j i), a.2.comp j.injective⟩, (continuous_forgetConfiguration_coord j).subtype_mk _⟩

def fg (j : J ↪ I) : C(M I, M J) :=
  ⟨Quotient.map (forgetConfiguration j) (fun _ _ ⟨c, d, h, e⟩ => ⟨c, d, h, fun i => e (j i)⟩),
    Continuous.quotient_map' (forgetConfiguration j).continuous _⟩

abbrev PuncturedLine (a : PlaneConfiguration I) : Type := {z : ℂ // z ∉ Set.range a.1}

theorem elim_inj (a : PlaneConfiguration I) (z : PuncturedLine a) :
    Function.Injective (fun o : Option I => o.elim z.1 a.1) := by
  rintro (_ | i) (_ | k) h
  · rfl
  · exact (z.2 ⟨k, h.symm⟩).elim
  · exact (z.2 ⟨i, h⟩).elim
  · exact congrArg some (a.2 h)

theorem elim_cont (a : PlaneConfiguration I) : Continuous (fun (z : PuncturedLine a) (o : Option I) => o.elim z.1 a.1) := by
  refine continuous_pi fun o => ?_
  cases o
  · exact continuous_subtype_val
  · exact continuous_const

def lineToConf (a : PlaneConfiguration I) : C(PuncturedLine a, PlaneConfiguration (Option I)) :=
  ⟨fun z => ⟨fun o => o.elim z.1 a.1, elim_inj a z⟩, (elim_cont a).subtype_mk _⟩

def inc (a : PlaneConfiguration I) : C(PuncturedLine a, M (Option I)) := mk.comp (lineToConf a)

def Turn (A : Set I) {b : PlaneConfiguration I} (γ : Path b b) : Prop :=
  ∃ (z : ℂ) (r : ℝ), (∀ i ∈ A, ‖b.1 i - z‖ < r) ∧ (∀ i ∉ A, r < ‖b.1 i - z‖) ∧
    ∀ s : unitInterval, (∀ i ∈ A, (γ s).1 i =
      z + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (b.1 i - z)) ∧
      ∀ i ∉ A, (γ s).1 i = b.1 i

def IsClusterTwist (A : Set I) (a : M I) (g : G (M I)) : Prop :=
  ∃ (b : PlaneConfiguration I) (γ : Path b b), Turn A γ ∧ ∃ t ∈ P (mk b) a, g = t * profinitePathMap mk (cls γ) * t⁻¹

def cf {K : Type} [Field K] (ι : K →+* ℂ) (a : I ↪ K) : PlaneConfiguration I :=
  ⟨ι ∘ a, ι.injective.comp a.injective⟩
def pt {K : Type} [Field K] (ι : K →+* ℂ) (a : I ↪ K) : M I := mk (cf ι a)

def Rep {X : Type} [TopologicalSpace X] (l : C(X, M J)) (h : X → J → ℂ) : Prop :=
  ∀ x, ∃ a : PlaneConfiguration J, a.1 = h x ∧ l x = mk a
end

abbrev Fam : Type 1 := ∀ I : Type, G (M I) →ₜ* G (M I)

structure Sys (m : ProfiniteInt₃) (B : Fam) : Prop where
  bij : ∀ (I : Type) [Finite I] (a b : M I), Set.BijOn (B I) (P a b) (P a b)
  forgetAux : ∀ (I J : Type) [Finite I] (j : J ↪ I) (a : M I), ∃ c ∈ ProfiniteFundamentalGroup (fg j a), ∀ g ∈ ProfiniteFundamentalGroup a,
    profinitePathMap (fg j) (B I g) = c * B J (profinitePathMap (fg j) g) * c⁻¹
  tw : ∀ (I : Type) [Finite I] (A : Set I) (a : M I) (g : G (M I)), IsClusterTwist A a g →
    ∃ c ∈ ProfiniteFundamentalGroup a, B I g = c * lp g m * c⁻¹

def IsFamilyThenPath (B : Fam) {I : Type} (a a' : M I) (e : G (M I) → G (M I)) : Prop :=
  ∃ c ∈ P a a', ∀ g ∈ ProfiniteFundamentalGroup a, e g = c * B I g * c⁻¹

def Kept (E : Fam) {X X' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] {T : κ → Type}
    (g : ∀ k, C(X, M (T k))) (g' : ∀ k, C(X', M (T k))) (x y : X) (x' y' : X') : Prop :=
  ∀ p ∈ P x y, ∃ p' ∈ P x' y', ∀ k, E (T k) (profinitePathMap (g k) p) = profinitePathMap (g' k) p'

section
variable {K : Type} [Field K] (ι σ : K →+* ℂ) (E : Fam)

def Q (d : ℕ) : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial I] (S : I ↪ K) (h : J → K[X]),
    (∀ j, (h j).natDegree ≤ d) →
    ∀ (l : C(PuncturedLine (cf ι S), M J)) (l' : C(PuncturedLine (cf σ S), M J)),
      Rep l (fun z j => (h j).eval₂ ι z.1) → Rep l' (fun z j => (h j).eval₂ σ z.1) →
    ∀ (u v : K) (x y : PuncturedLine (cf ι S)) (x' y' : PuncturedLine (cf σ S)),
      x.1 = ι u → y.1 = ι v → x'.1 = σ u → y'.1 = σ v →
    ∀ p ∈ P x y, ∀ p' ∈ P x' y',
      E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' → E J (profinitePathMap l p) = profinitePathMap l' p'

structure Pre (B : Fam) : Prop where
  bij : ∀ (I : Type) [Finite I] (a b : I ↪ K),
    Set.BijOn (E I) (P (pt ι a) (pt ι b)) (P (pt σ a) (pt σ b))
  cl : ∀ (I : Type) [Finite I] (a : I ↪ K), IsFamilyThenPath B (pt ι a) (pt σ a) (E I)
  forgetAux : ∀ (I J : Type) [Finite I] (j : J ↪ I) (a b : I ↪ K), ∀ p ∈ P (pt ι a) (pt ι b),
    profinitePathMap (fg j) (E I p) = E J (profinitePathMap (fg j) p)

def Good (B : Fam) : Prop := Pre ι σ E B ∧ Q ι σ E 1

def Agree (E' : Fam) : Prop :=
  ∀ (I : Type) [Finite I] (a b : I ↪ K), Set.EqOn (E I) (E' I) (P (pt ι a) (pt ι b))
end

end PadicSections.GrothendieckTeichmullerTheory
