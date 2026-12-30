import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsDefs
noncomputable section
open Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.L.BerkovichSpaces
variable (p : ℕ) [Fact p.Prime]

structure Geo where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [algebra : NormedAlgebra ℂ_[p] carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]
  [closed : IsAlgClosed carrier]
attribute [instance] Geo.field Geo.algebra Geo.ultra Geo.complete Geo.closed
instance : CoeSort (Geo p) Type := ⟨Geo.carrier⟩

structure Pt (R : Type) [CommRing R] [Algebra ℂ_[p] R] where
  toFun : R → ℝ
  nonneg' : ∀ a, 0 ≤ toFun a
  mul' : ∀ a b, toFun (a * b) = toFun a * toFun b
  add' : ∀ a b, toFun (a + b) ≤ max (toFun a) (toFun b)
  const' : ∀ c, toFun (algebraMap ℂ_[p] R c) = ‖c‖

variable {p} {R S T : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [CommRing T] [Algebra ℂ_[p] T]
namespace Pt
instance : FunLike (Pt p R) R ℝ := ⟨toFun, fun x y h => by cases x; cases y; congr⟩
@[ext] theorem ext {x y : Pt p R} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
instance instTopologicalSpace : TopologicalSpace (Pt p R) := .induced (fun x => (x : R → ℝ)) inferInstance
theorem isEmbedding : IsEmbedding fun x : Pt p R => (x : R → ℝ) := ⟨⟨rfl⟩, DFunLike.coe_injective⟩
instance : T35Space (Pt p R) := isEmbedding.t35Space
@[fun_prop] theorem continuous_val (a : R) : Continuous fun x : Pt p R => x a :=
  (continuous_apply a).comp isEmbedding.continuous
variable (x : Pt p R)
theorem nonneg (a : R) : 0 ≤ x a := x.nonneg' a
theorem add_le (a b : R) : x (a + b) ≤ max (x a) (x b) := x.add' a b
@[simp] theorem const (c : ℂ_[p]) : x (algebraMap ℂ_[p] R c) = ‖c‖ := x.const' c
@[simp] theorem smul (c : ℂ_[p]) (a : R) : x (c • a) = ‖c‖ * x a := by
  rw [Algebra.smul_def, ← x.const]; exact x.mul' _ _
instance : MulRingSeminormClass (Pt p R) R ℝ where
  map_add_le_add x a b := (x.add_le a b).trans (max_le_add_of_nonneg (x.nonneg a) (x.nonneg b))
  map_zero x := by simpa only [map_zero, norm_zero] using x.const 0
  map_neg_eq_map x a := by simpa using x.smul (-1) a
  map_mul x := x.mul'
  map_one x := by simpa only [map_one, norm_one] using x.const 1

def comap (f : R →ₐ[ℂ_[p]] S) (x : Pt p S) : Pt p R :=
  ⟨fun a => x (f a), fun _ => x.nonneg _, by simp, fun a b => by rw [map_add]; exact x.add_le _ _, by simp⟩
@[simp] theorem comap_apply (f : R →ₐ[ℂ_[p]] S) (x : Pt p S) (a : R) : x.comap f a = x (f a) := rfl
@[simp] theorem comap_id : x.comap (.id _ _) = x := rfl
theorem comap_comap (f : R →ₐ[ℂ_[p]] S) (g : S →ₐ[ℂ_[p]] T) (x : Pt p T) : (x.comap g).comap f = x.comap (g.comp f) := rfl
@[fun_prop] theorem continuous_comap (f : R →ₐ[ℂ_[p]] S) : Continuous (comap f) :=
  continuous_induced_rng.2 (continuous_pi fun a => continuous_val (f a))

variable {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω]
def of (φ : R →ₐ[ℂ_[p]] Ω) : Pt p R :=
  ⟨fun a => ‖φ a‖, fun _ => norm_nonneg _, by simp, fun a b => by rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _, by simp⟩
@[simp] theorem of_apply (φ : R →ₐ[ℂ_[p]] Ω) (a : R) : of φ a = ‖φ a‖ := rfl
theorem comap_of (f : S →ₐ[ℂ_[p]] R) (φ : R →ₐ[ℂ_[p]] Ω) : (of φ).comap f = of (φ.comp f) := rfl

def DenseAt (f : R →ₐ[ℂ_[p]] S) (x : Pt p S) : Prop := ∀ (s : S), ∀ ε > 0, ∃ a b, x (f b * s - f a) < ε * x (f b)
end Pt

def IsSpace {X : Type} [TopologicalSpace X] (Z : Set X) : Prop := ∀ x ∈ Z, ∃ K ⊆ Z, IsCompact K ∧ K ∈ 𝓝[Z] x
def OpenIn {X : Type} [TopologicalSpace X] (U Z : Set X) : Prop := ∃ V, IsOpen V ∧ U = Z ∩ V
def ClosedIn {X : Type} [TopologicalSpace X] (A Z : Set X) : Prop := ∃ V, IsClosed V ∧ A = Z ∩ V

def above (f : R →ₐ[ℂ_[p]] S) (Z' : Set (Pt p S)) (V : Set (Pt p R)) : Set (Pt p S) := Z' ∩ Pt.comap f ⁻¹' V

def times (Z : Set (Pt p R)) (Z' : Set (Pt p S)) : Set (Pt p (R ⊗[ℂ_[p]] S)) :=
  {x | x.comap Algebra.TensorProduct.includeLeft ∈ Z ∧ x.comap Algebra.TensorProduct.includeRight ∈ Z'}

structure IsProper (f : R →ₐ[ℂ_[p]] S) (Z' : Set (Pt p S)) (Z : Set (Pt p R)) : Prop where
  maps : Set.MapsTo (Pt.comap f) Z' Z
  compact : ∀ V ⊆ Z, IsCompact V → IsCompact (above f Z' V)

structure IsIso (f : R →ₐ[ℂ_[p]] S) (Z' : Set (Pt p S)) (Z : Set (Pt p R)) : Prop extends IsProper f Z' Z where
  bij : Set.BijOn (Pt.comap f) Z' Z
  dense : ∀ x ∈ Z', x.DenseAt f

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
structure IsAction (ρ : Γ →* S →ₐ[ℂ_[p]] S) (Z : Set (Pt p S)) : Prop where
  stable : ∀ γ, Set.MapsTo (Pt.comap (ρ γ)) Z Z
  cont : ∀ V ⊆ Z, IsCompact V → ∀ s : S, ∀ ε > 0, ∀ᶠ γ in 𝓝 1, ∀ x ∈ V, x (ρ γ s - s) < ε

structure IsCover (ρ : Γ →* S →ₐ[ℂ_[p]] S) (f : R →ₐ[ℂ_[p]] S) (Z' : Set (Pt p S)) (Z : Set (Pt p R)) : Prop
    extends IsAction ρ Z' where
  top : IsSpace Z'
  base : IsSpace Z
  maps : Set.MapsTo (Pt.comap f) Z' Z
  fix : ∀ γ, (ρ γ).comp f = f
  proper : ∀ V ⊆ Z', IsCompact V → IsCompact {γ | ∃ x ∈ V, x.comap (ρ γ) ∈ V}
  compact : ∀ V ⊆ Z, IsCompact V → ∃ V' ⊆ Z', IsCompact V' ∧ V ⊆ Pt.comap f '' V'
  lift : ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∃ ψ : S →ₐ[ℂ_[p]] Ω, .of ψ ∈ Z' ∧ ψ.comp f = φ
  orbit : ∀ (Ω : Geo p) (ψ ψ' : S →ₐ[ℂ_[p]] Ω), .of ψ ∈ Z' → .of ψ' ∈ Z' → ψ.comp f = ψ'.comp f → ∃! γ, ψ.comp (ρ γ) = ψ'

open C.Rec
variable {ι κ X Y : Type} [Fintype ι] [Fintype κ] (D : Disc p ι X) (E : Disc p κ Y)

def holAlg : Subalgebra ℂ_[p] (X → ℂ_[p]) where
  __ := D.hol
  algebraMap_mem' c := Subring.subset_closure fun _ _ ε hε =>
    ⟨Function.const X c, Subring.subset_closure (.inl ⟨c, trivial, rfl⟩), fun x _ => by simpa using hε.le⟩

def Hol : Type := holAlg D
instance : CommRing (Hol D) := inferInstanceAs (CommRing (holAlg D))
instance : Algebra ℂ_[p] (Hol D) := inferInstanceAs (Algebra ℂ_[p] (holAlg D))

namespace Hol
def ev (x : X) : Hol D →ₐ[ℂ_[p]] ℂ_[p] := (Pi.evalAlgHom ℂ_[p] _ x).comp (holAlg D).val
theorem mem (f : Hol D) : (fun x => ev D x f) ∈ D.hol := Subtype.prop (p := (· ∈ holAlg D)) f
variable {D} in
@[ext] theorem ext {f g : Hol D} (h : ∀ x, ev D x f = ev D x g) : f = g := Subtype.ext (funext h)
open Classical in
def mk (f : X → ℂ_[p]) : Hol D := if h : f ∈ D.hol then (⟨f, h⟩ : holAlg D) else 0
variable {D} in
theorem ev_mk {f : X → ℂ_[p]} (h : f ∈ D.hol) (x : X) : ev D x (mk D f) = f x := by
  have : mk D f = (⟨f, h⟩ : holAlg D) := dif_pos h
  rw [this]; rfl
def pull [Nonempty Y] (φ : X → Y) : Hol E →ₐ[ℂ_[p]] Hol D :=
  @Classical.epsilon _ ⟨(Algebra.ofId _ _).comp (ev E (Classical.arbitrary Y))⟩ fun L => ∀ x f, ev D x (L f) = ev E (φ x) f
def coord (i : ι) (a : PInvertedNaturals p) : Hol D := mk D fun x => D.T x i a
end Hol

def ball (ρ : ℝ) : Set (Pt p (Hol D)) := {v | ∀ f B, (∀ x, D.rad x ≤ ρ → ‖Hol.ev D x f‖ ≤ B) → v f ≤ B}
def spec : Set (Pt p (Hol D)) := ⋃ ρ ∈ Set.Ioo (0 : ℝ) 1, ball D ρ
def cpt (x : X) : Pt p (Hol D) := .of (Hol.ev D x)
end ArtinSoluble.L.BerkovichSpaces
