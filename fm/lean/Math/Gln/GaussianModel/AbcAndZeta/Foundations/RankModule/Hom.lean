import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Products
import Gln.ForMathlib.LinearAlgebra.Denominator.FractionField

namespace ValuedModule

variable {R : Type} [CommRing R] {M N : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J]

section Lax

variable {O S : Type} [CommRing O] [CommRing S] {N : ValuedModule S} (τ : O →+* R) (σ : O →+* S)
  (f : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι)

structure IsLax : Prop where
  mem_hom : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι O) {A : M.Sub ι} {B : M.Sub κ},
    t.map τ ∈ A.hom B → t.map σ ∈ (f A).hom (f B)

variable {τ σ f}

theorem IsLax.of_le_infComap
    (le : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
    f (A.infComap (t.map τ) B) ≤ (f A).infComap (t.map σ) (f B)) : IsLax τ σ f where
  mem_hom t A B maps := by
    rw [(Sub.le_infComap_iff.2 ⟨le_rfl, maps⟩).antisymm (Sub.infComap_le_left ..)]
    exact (Sub.le_infComap_iff.1 (le A t B)).2

variable (h : IsLax τ σ f)
include h

open Matrix

theorem IsLax.monotone : Monotone (f (ι := ι)) := fun A B => by
  classical
  simpa [Sub.one_mem_hom_iff_le] using h.mem_hom (1 : Matrix ι ι O) (A := A) (B := B)

theorem IsLax.mapSup_le (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    (f A).mapSup (t.map σ) (f B) ≤ f (A.mapSup (t.map τ) B) :=
  Sub.mapSup_le_iff.2 ⟨h.mem_hom t (Sub.mem_hom_mapSup _ _ _), h.monotone (Sub.right_le_mapSup ..)⟩

theorem IsLax.le_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    f (A.infComap (t.map τ) B) ≤ (f A).infComap (t.map σ) (f B) :=
  Sub.le_infComap_iff.2 ⟨h.monotone (Sub.infComap_le_left ..),
    h.mem_hom t (Sub.mem_hom_infComap _ _ _)⟩

theorem IsLax.map_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, M.Sub (μ j)) :
    f (Sub.pi e A) = Sub.pi e fun j => f (A j) := by
  classical
  refine Sub.eq_pi_iff.2 fun j => (Sub.eq_pi_iff.1 (refl (Sub.pi e A)) j).imp ?inclusion ?projection
  case inclusion =>
    simpa [← submatrix_map] using h.mem_hom ((1 : Matrix ι ι O).submatrix id (e ∘ .mk j)) (A := A j)
  case projection =>
    simpa [selectionMatrix_map] using h.mem_hom (selectionMatrix O (e ∘ .mk j)) (B := A j)

theorem IsLax.map_directSum (A : M.Sub ι) (B : M.Sub κ) :
    f (A.directSum B) = (f A).directSum (f B) :=
  (h.map_pi ..).trans (congrArg _ (funext (Bool.rec rfl rfl)))

theorem IsLax.map_box (U : ι → M.Sub Unit) : f (Sub.box U) = Sub.box fun i => f (U i) :=
  h.map_pi _ U

end Lax

open MetricLattice

section Reduction

variable {O S : Type} [CommRing O] [CommRing S] [Algebra O R]

variable (M) in
structure Reduction (σ : O →+* S) (N : ValuedModule S) where
  app : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  isLax : IsLax (algebraMap O R) σ app
  val_sub : ∀ {ι} [Fintype ι] (A B : M.Sub ι), val (app A) - val (app B) = val A - val B

namespace Reduction

variable {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)

@[fun_prop] theorem continuous_app : Continuous (r.app (ι := ι)) :=
  (lipschitzWith_of_val_sub_le r.isLax.monotone (C := 1) (by simp [r.val_sub])).continuous

theorem app_box (U : ι → M.Sub Unit) : r.app (Sub.box U) = Sub.box fun i => r.app (U i) :=
  r.isLax.map_box U

theorem app_pow (U : M.Sub Unit) : r.app (U.pow ι) = (r.app U).pow ι := r.app_box _

end Reduction

end Reduction

variable (M N) in
structure Hom extends M.Reduction (.id R) N where
  app_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι R) B,
    app (A.infComap t B) = (app A).infComap t (app B)
  isLax := .of_le_infComap fun A t B => (app_infComap A t B).le

namespace Hom

variable (M) in
def id : M.Hom M where
  app A := A
  app_infComap _ _ _ := rfl
  val_sub _ _ := rfl

@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] (A : M.Sub ι), φ.app A = ψ.app A) :
    φ = ψ := by
  obtain ⟨⟨⟩⟩ := φ
  obtain ⟨⟨⟩⟩ := ψ
  congr
  exact funext₃ h

instance instMonoid : Monoid (M.Hom M) where
  one := id M
  mul φ ψ :=
    { app A := φ.app (ψ.app A)
      app_infComap A t B := by rw [ψ.app_infComap, φ.app_infComap]
      val_sub A B := by rw [φ.val_sub, ψ.val_sub] }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_app (A : M.Sub ι) : (1 : M.Hom M).app A = A := rfl

@[simp] theorem mul_app (φ ψ : M.Hom M) (A : M.Sub ι) : (φ * ψ).app A = φ.app (ψ.app A) := rfl

variable (φ : Hom M N)

theorem app_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B) :
    φ.app (A.mapSup t B) = (φ.app A).mapSup t (φ.app B) := by
  have le : (φ.app A).mapSup t (φ.app B) ≤ φ.app (A.mapSup t B) := φ.isLax.mapSup_le A t B
  refine (eq_of_le_of_val_le le ?_).symm
  linarith [φ.app_infComap A t B ▸ val_mapSup_add_val_infComap (φ.app A) t (φ.app B),
    val_mapSup_add_val_infComap A t B, φ.val_sub A (A.infComap t B), φ.val_sub (A.mapSup t B) B]

theorem app_inf (A B : M.Sub ι) : φ.app (A ⊓ B) = φ.app A ⊓ φ.app B := φ.app_infComap ..

theorem app_sup (A B : M.Sub ι) : φ.app (A ⊔ B) = φ.app A ⊔ φ.app B := φ.app_mapSup ..

theorem isometry_app : Isometry (φ.app (ι := ι)) := .of_dist_eq fun A B => by
  rw [MetricLattice.dist_eq, MetricLattice.dist_eq, ← app_sup, ← app_inf, φ.val_sub]

theorem app_le_app_iff {A B : M.Sub ι} : φ.app A ≤ φ.app B ↔ A ≤ B := by
  rw [← inf_eq_left, ← app_inf, φ.isometry_app.injective.eq_iff, inf_eq_left]

end Hom

variable (M) in
abbrev Action (G : Type) [Monoid G] := G →* M.Hom M

variable {G : Type} [Monoid G]

def Reduction.IsEquivariant {O S : Type} [CommRing O] [CommRing S] [Algebra O R] {σ : O →+* S}
    {N : ValuedModule S} (r : M.Reduction σ N) (a : M.Action G) (b : N.Action G) : Prop :=
  ∀ (g : G) {ι : Type} [Fintype ι] (A : M.Sub ι),
    r.app ((a g).app A) = (b g).app (r.app A)

end ValuedModule
