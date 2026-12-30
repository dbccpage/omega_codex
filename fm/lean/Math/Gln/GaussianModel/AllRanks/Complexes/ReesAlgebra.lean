import Gln.GaussianModel.Ramanujan.Sheaf.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Internal

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory RamanujanBound DirectSum

variable {G A τ : Type} [AddCommGroup G] [DecidableEq G] [Ring A] [SetLike τ A] [AddSubgroupClass τ A] (F : G → τ) [SetLike.GradedMonoid F]
  {G' B σ : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] (𝒜 : G' → σ) [GradedRing 𝒜]

theorem exists_ringHom (f : ∀ g, ∀ x ∈ 𝒜 g, A) (add : ∀ g x y hx hy, f g (x + y) (add_mem hx hy) = f g x hx + f g y hy) (one : ∀ h, f 0 1 h = 1)
    (mul : ∀ a b x y hx hy h, f (a + b) (x * y) h = f a x hx * f b y hy) : ∃ φ : B →+* A, ∀ g x h, φ x = f g x h :=
  let u g : 𝒜 g →+ A := .mk' (fun x => f g x.1 x.2) fun x y => add _ _ _ x.2 y.2
  let ψ := toSemiring (A := fun g => 𝒜 g) u (one _) fun x y => mul _ _ _ _ x.2 y.2 _
  ⟨ψ.comp (decomposeRingEquiv 𝒜).toRingHom, fun _ _ h => (congrArg ψ (decompose_of_mem 𝒜 h)).trans (toSemiring_of ..)⟩

def Rees : Type := ⨁ g, F g

namespace Rees

instance instRing : Ring (Rees F) := inferInstanceAs (Ring (⨁ g, F g))

def val : Rees F →+* A := coeRingHom F

def incl (g : G) : F g →+ Rees F := DirectSum.of (fun g => F g) g

def deg (g : G) : AddSubgroup (Rees F) := (incl F g).range

def of (g : G) (a : A) (h : a ∈ F g) : Rees F := incl F g ⟨a, h⟩

theorem internal : IsInternal (deg F) := by
  obtain ⟨u, e⟩ : ∃ u : Rees F →+ ⨁ g, deg F g, ∀ g x, u (incl F g x) = DirectSum.of (fun g => deg F g) g ⟨_, x, rfl⟩ :=
    ⟨toAddMonoid (β := fun g => F g) fun g => (DirectSum.of (fun g => deg F g) g).comp (incl F g).rangeRestrict, fun g x =>
      toAddMonoid_of (β := fun g => F g) (fun g => (DirectSum.of (fun g => deg F g) g).comp (incl F g).rangeRestrict) g x⟩
  refine Function.bijective_iff_has_inverse.2 ⟨u, fun x => ?_, fun x => ?_⟩
  · exact DirectSum.induction_on x (by simp) (by rintro g ⟨_, x, rfl⟩; rw [coeAddMonoidHom_of]; exact e g x) (by simp +contextual)
  · exact DFunLike.congr_fun (addHom_ext (β := fun g => F g) (f := (DirectSum.coeAddMonoidHom (deg F)).comp u) (g := .id (Rees F))
      fun g x => (congrArg _ (e g x)).trans (coeAddMonoidHom_of (deg F) ..)) x

instance : GradedRing (deg F) where
  toDecomposition := (internal F).chooseDecomposition
  one_mem := ⟨⟨1, SetLike.one_mem_graded F⟩, rfl⟩
  mul_mem := by rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨⟨_, SetLike.mul_mem_graded x.2 y.2⟩, (of_mul_of (A := fun g => F g) x y).symm⟩

variable {F} {g : G} {x y : Rees F}

theorem of_mem (g a h) : of F g a h ∈ deg F g := ⟨_, rfl⟩

@[simp] theorem val_of (g a h) : val F (of F g a h) = a := coeRingHom_of F g _

theorem val_mem (h : x ∈ deg F g) : val F x ∈ F g := by obtain ⟨⟨a, h⟩, rfl⟩ := h; exact (val_of g a h).symm ▸ h

theorem ext (hx : x ∈ deg F g) (hy : y ∈ deg F g) (e : val F x = val F y) : x = y := by
  obtain ⟨⟨⟨a, h⟩, rfl⟩, ⟨b, k⟩, rfl⟩ := And.intro hx hy
  exact congrArg _ (Subtype.ext ((val_of g a h).symm.trans (e.trans (val_of g b k))))

attribute [irreducible] val of deg

theorem central (hx : x ∈ deg F g) (c : ∀ a, Commute (val F x) a) (y : Rees F) : Commute x y :=
  Decomposition.inductionOn (deg F) (.zero_right _) (fun y => ext (SetLike.mul_mem_graded hx y.2) (add_comm _ g ▸ SetLike.mul_mem_graded y.2 hx)
    (by simpa using (c _).eq)) (fun _ _ => .add_right) y

variable (F) (d : G' →+ G) (φ : B →+* A) (h : ∀ g, ∀ x ∈ 𝒜 g, φ x ∈ F (d g))

theorem exists_lift : ∃ ψ : B →+* Rees F, ∀ g x m, ψ x = of F _ _ (h g x m) :=
  exists_ringHom 𝒜 _ (fun _ _ _ _ _ => ext (of_mem ..) (add_mem (of_mem ..) (of_mem ..)) (by simp))
    (fun _ => ext (of_mem ..) (d.map_zero.symm ▸ SetLike.one_mem_graded _) (by simp))
    fun a b _ _ _ _ _ => ext (of_mem ..) (d.map_add a b ▸ SetLike.mul_mem_graded (of_mem ..) (of_mem ..)) (by simp)

def lift : B →+* Rees F := (exists_lift F 𝒜 d φ h).choose

theorem lift_mem (g x) (m : x ∈ 𝒜 g) : lift F 𝒜 d φ h x ∈ deg F (d g) := by rw [lift, (exists_lift F 𝒜 d φ h).choose_spec g x m]; exact of_mem ..

@[simp] theorem val_lift (x) : val F (lift F 𝒜 d φ h x) = φ x :=
  Decomposition.inductionOn 𝒜 (by simp) (fun x => by rw [lift, (exists_lift F 𝒜 d φ h).choose_spec _ _ x.2, val_of]) (by simp +contextual) x

end Rees

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] [Module A M] [SMulCommClass A R M] (φ : B →+* A) (N : G' → Submodule R M)
  (h : ∀ a b, ∀ x ∈ 𝒜 (b - a), ∀ m ∈ N a, φ x • m ∈ N b)

abbrev filtMod : GrMod 𝒜 (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (N a)) (fun a b x m => ModuleCat.ofHom ((DistribSMul.toLinearMap R M (φ x)).restrict (h a b x m)))
    (fun _ _ _ _ _ _ => by ext m; exact congr($(map_add φ ..) • m.1).trans (add_smul ..)) (fun _ _ => by ext; simp) fun _ _ _ _ _ _ _ _ => by ext m; exact congr($(map_mul φ ..) • m.1).trans (mul_smul ..)

variable {𝒜 φ N h}

theorem filtMod_act {a b : G'} {x : B} (hx : x ∈ 𝒜 (b - a)) (m : N a) : ((filtMod 𝒜 φ N h).act a b x m).1 = φ x • m.1 := by rw [GrMod.mk'_act hx]; rfl

def filtMap {M' : Type} [AddCommGroup M'] [Module R M'] [Module A M'] [SMulCommClass A R M'] {N' : G' → Submodule R M'} {h'} (f : M →ₗ[R] M')
    (e : ∀ (x : A) m, f (x • m) = x • f m) (l : ∀ a, ∀ m ∈ N a, f m ∈ N' a) : filtMod 𝒜 φ N h ⟶ filtMod 𝒜 φ N' h' :=
  GrMod.homMk (fun a => ModuleCat.ofHom (f.restrict (l a))) fun a b x hx => by rw [GrMod.mk'_act hx, GrMod.mk'_act hx]; ext; exact e ..

end Grand.GradedComplexes
