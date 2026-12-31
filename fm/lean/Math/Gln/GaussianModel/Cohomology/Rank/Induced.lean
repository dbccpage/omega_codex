import Gln.GaussianModel.Cohomology.Rank.Bimodule
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology
open Function Submodule
variable {R S U L M N L' M' N' T : Type} [Ring R] [Ring S] [Ring U] [AddCommGroup T] [Module S T]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L'] [Module S L'] [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N'] (φ : R →+* S)

def rightAction : Rᵐᵒᵖ →+* Module.End S S := (RingEquiv.moduleEndSelf S).toRingHom.comp φ.op

@[simp] theorem rightAction_apply (r s) : rightAction φ r s = s * φ r.unop := rfl

abbrev Induced (φ : R →+* S) (M : Type) [AddCommGroup M] [Module R M] := Balanced M (rightAction φ)

namespace Induced
open Balanced (tmul tmul_smul)

def of : M →ₛₗ[φ] Induced φ M := ⟨⟨fun x => tmul _ x 1, by simp⟩, fun r x => by simp [tmul_smul, ← map_smul]⟩

theorem tmul_eq (x : M) (s : S) : tmul (rightAction φ) x s = s • of φ x := by simp [of, ← map_smul]

abbrev map : (M →ₗ[R] N) →+ Induced φ M →ₗ[S] Induced φ N := Balanced.map _

@[simp] theorem map_of (f : M →ₗ[R] N) (x) : map φ f (of φ x) = of φ (f x) := Balanced.map_tmul ..

variable {φ}

def lift (f : M →ₛₗ[φ] T) : Induced φ M →ₗ[S] T :=
  Balanced.lift _ (fun x => .toSpanSingleton S T (f x)) (by simp) (by simp [mul_smul])

@[simp] theorem lift_of (f : M →ₛₗ[φ] T) (x) : lift f (of φ x) = f x := by simp [lift, of]

@[ext high] theorem hom_ext {f g : Induced φ M →ₗ[S] T} (h : ∀ x, f (of φ x) = g (of φ x)) : f = g := Balanced.hom_ext (by simp [tmul_eq, h])

end Induced

variable {φ}

structure IsInduced (j : M →ₛₗ[φ] M') : Prop where
  bijective : Bijective (Induced.lift j)

theorem isInduced_of (φ : R →+* S) (M : Type) [AddCommGroup M] [Module R M] : IsInduced (Induced.of φ (M := M)) := ⟨by rw [show Induced.lift _ = .id by ext; simp]; exact bijective_id⟩

namespace IsInduced
variable {i : L →ₛₗ[φ] L'} {j : M →ₛₗ[φ] M'} {l : N →ₛₗ[φ] N'}

theorem of_universal (ex : ∀ (T : Type) [AddCommGroup T] [Module S T] (f : M →ₛₗ[φ] T), ∃ g : M' →ₗ[S] T, ∀ x, g (j x) = f x)
    (un : ∀ f g : M' →ₗ[S] M', (∀ x, f (j x) = g (j x)) → f = g) : IsInduced j :=
  let ⟨g, h⟩ := ex _ (Induced.of φ)
  have a : g ∘ₗ Induced.lift j = .id := by ext; simp [h]
  ⟨bijective_iff_has_inverse.2 ⟨g, DFunLike.congr_fun a, DFunLike.congr_fun (un (Induced.lift j ∘ₗ g) .id (by simp [h]))⟩⟩

variable (h : IsInduced j)

def equiv : Induced φ M ≃ₗ[S] M' := .ofBijective _ h.bijective

@[simp] theorem equiv_of (x) : h.equiv (Induced.of φ x) = j x := Induced.lift_of j x

def lift (f : M →ₛₗ[φ] T) : M' →ₗ[S] T := Induced.lift f ∘ₗ h.equiv.symm

@[simp] theorem lift_apply (f : M →ₛₗ[φ] T) (x) : h.lift f (j x) = f x := by rw [← h.equiv_of]; simp [lift, -equiv_of]

variable (l) in
def map (f : M →ₗ[R] N) : M' →ₗ[S] N' := h.lift (l.comp f)

@[simp] theorem map_apply (f : M →ₗ[R] N) (x) : h.map l f (j x) = l (f x) := h.lift_apply ..

include h

@[elab_as_elim] theorem induction {p : M' → Prop} (z) (smul : ∀ (s : S) x, p (s • j x)) (add : ∀ y z, p y → p z → p (y + z)) : p z := by
  obtain ⟨z, rfl⟩ := h.equiv.surjective z
  induction z using Balanced.induction with
  | tmul x s => simpa [Induced.tmul_eq] using smul s x
  | add _ _ a b => simpa using add _ _ a b

theorem hom_ext {f g : M' →ₗ[S] T} (e : ∀ x, f (j x) = g (j x)) : f = g := LinearMap.ext fun z => h.induction z (by simp [e]) (by simp +contextual)

theorem span_eq : span S (.range j) = ⊤ := eq_top_iff'.2 fun z => h.induction z (fun _ x => smul_mem _ _ (subset_span ⟨x, rfl⟩)) fun _ _ => add_mem

theorem finite [Module.Finite R M] : Module.Finite S M' := .equiv h.equiv
theorem projective [Module.Finite R M] [Module.Projective R M] : Module.Projective S M' := .of_equiv h.equiv

theorem congr (e : M ≃ₗ[R] N) (e' : M' ≃ₗ[S] N') (w : ∀ x, l (e x) = e' (j x)) : IsInduced l :=
  of_universal (fun _ _ _ f => ⟨h.map f e ∘ₗ e'.symm, e.surjective.forall.2 (by simp [w])⟩)
    fun _ _ u => (LinearMap.cancel_right (g := e'.toLinearMap) e'.surjective).1 (h.hom_ext (by simp [← w, u]))

theorem comp {V : Type} [AddCommGroup V] [Module U V] {ψ : S →+* U} {χ : R →+* U} {j' : M' →ₛₗ[ψ] V} (h' : IsInduced j') {c : M →ₛₗ[χ] V}
    (r : ∀ x, χ x = ψ (φ x)) (w : ∀ x, c x = j' (j x)) : IsInduced c := by
  refine of_universal (fun T _ _ f => ?_) fun f g e => h'.hom_ext fun z => h.induction z (by simp [← w, e]) (by simp +contextual)
  let _ := Module.compHom T ψ
  obtain ⟨g, e⟩ : ∃ g : M' →ₗ[S] T, ∀ x, g (j x) = f x := ⟨_, h.lift_apply ⟨f.toAddHom, fun a x => (f.map_smulₛₗ a x).trans (congrArg (· • f x) (r a))⟩⟩
  exact ⟨h'.lift ⟨g.toAddHom, g.map_smul⟩, fun x => by rw [w, lift_apply]; exact e x⟩

theorem ladder (k : IsInduced l) {f : M →ₗ[R] N} {f' : M' →ₗ[S] N'} (w : ∀ x, f' (j x) = l (f x)) :
    f' ∘ₗ h.equiv.toLinearMap = k.equiv.toLinearMap ∘ₗ Induced.map φ f := by ext; simp [w]

theorem surjective (k : IsInduced l) {f : M →ₗ[R] N} {f' : M' →ₗ[S] N'} (w : ∀ x, f' (j x) = l (f x)) (s : Surjective f) : Surjective f' :=
  Surjective.of_comp (g := h.equiv) (show Surjective (f' ∘ₗ h.equiv.toLinearMap) from h.ladder k w ▸ k.equiv.surjective.comp (Balanced.map_surjective _ s))

theorem injective [RegularRing R] (k : IsInduced l) {f : M →ₗ[R] N} {f' : M' →ₗ[S] N'} (w : ∀ x, f' (j x) = l (f x)) (s : Injective f) : Injective f' :=
  (h.equiv.toEquiv.injective_comp _).1
    (show Injective (f' ∘ₗ h.equiv.toLinearMap) from h.ladder k w ▸ k.equiv.injective.comp (Balanced.map_injective _ s))

omit h
variable {f : L →ₗ[R] M} {g : M →ₗ[R] N} {f' : L' →ₗ[S] M'} {g' : M' →ₗ[S] N'}

theorem right_exact (a : IsInduced i) (b : IsInduced j) (c : IsInduced l) (u : ∀ x, f' (i x) = j (f x)) (v : ∀ x, g' (j x) = l (g x)) (e : Exact f g)
    (s : Surjective g) : Exact f' g' := .of_ladder_linearEquiv_of_exact (a.ladder b u) (b.ladder c v) (Balanced.right_exact _ e s)

theorem exact [RegularRing R] (a : IsInduced i) (b : IsInduced j) (c : IsInduced l) (u : ∀ x, f' (i x) = j (f x)) (v : ∀ x, g' (j x) = l (g x)) (e : Exact f g) :
    Exact f' g' := .of_ladder_linearEquiv_of_exact (a.ladder b u) (b.ladder c v) (Balanced.map_exact _ e)

theorem of_bijective (s : Surjective φ) (b : Bijective j) : IsInduced j := by
  refine of_universal (fun T _ _ f => ?_) fun _ _ e => LinearMap.ext (b.2.forall.2 e)
  obtain ⟨g, h⟩ := b.1.hasLeftInverse
  exact ⟨⟨⟨f ∘ g, b.2.forall₂.2 (by simp only [← map_add j, comp_apply, h _]; simp)⟩, s.forall.2 fun r => b.2.forall.2 fun x =>
    show f (g _) = φ r • f (g _) by rw [← j.map_smulₛₗ, h, h, f.map_smulₛₗ]⟩, fun x => congrArg f (h x)⟩

variable (φ) in
theorem self : IsInduced φ.toSemilinearMap :=
  of_universal (fun T _ _ f => ⟨.toSpanSingleton S T (f 1), fun x => by simpa using (f.map_smulₛₗ x 1).symm⟩) fun _ _ e => by ext; simpa using e 1

theorem pi {ι : Type} [Finite ι] {M M' : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (M' i)] [∀ i, Module S (M' i)]
    {j : ∀ i, M i →ₛₗ[φ] M' i} (h : ∀ i, IsInduced (j i)) {c : (∀ i, M i) →ₛₗ[φ] ∀ i, M' i} (w : ∀ x i, c x i = j i (x i)) : IsInduced c := by
  classical
  have := Fintype.ofFinite ι
  refine of_universal (fun T _ _ f => ⟨∑ i, (h i).map f (.single R M i) ∘ₗ .proj i, by simp [w, ← map_sum, Finset.univ_sum_single]⟩)
    fun f g e => LinearMap.pi_ext' fun i => (h i).hom_ext fun x => ?_
  have : c (Pi.single i x) = Pi.single i (j i x) := funext fun n => (w ..).trans (Pi.apply_single (j ·) (by simp) i x n)
  simpa [this] using e (Pi.single i x)

end IsInduced

namespace Induced
variable {k : Type} [CommRing k] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) [Module k N] [IsScalarTower k R N]

@[simp] theorem of_smul (c : k) (x : N) : of (ψ : R →+* S) (c • x) = c • of (ψ : R →+* S) x := by
  rw [← algebraMap_smul R, LinearMap.map_smulₛₗ]; simp

theorem map_smul (c : k) (f : M →ₗ[R] N) : map (ψ : R →+* S) (c • f) = c • map (ψ : R →+* S) f := by ext; simp

variable (N) in
def mapEnd : Module.End R N →ₐ[k] Module.End S (Induced (ψ : R →+* S) N) :=
  .ofLinearMap ⟨(map _).toAddHom, map_smul ψ⟩ (Balanced.map_id _) (Balanced.map_comp _)

@[simp] theorem mapEnd_apply (f) : mapEnd N ψ f = map (ψ : R →+* S) f := rfl

end Induced

open CategoryTheory Limits
variable (φ)

@[reducible] def induce : ModuleCat.{0} R ⥤ ModuleCat.{0} S where
  obj M := .of S (Induced φ M)
  map f := ModuleCat.ofHom (Induced.map φ f.hom)
  map_id _ := ModuleCat.hom_ext (Balanced.map_id _)
  map_comp _ _ := ModuleCat.hom_ext (Balanced.map_comp ..)

instance : (induce φ).Additive := ⟨ModuleCat.hom_ext (map_add (Induced.map φ) ..)⟩

open scoped ModuleCat.Algebra in
instance {k : Type} [CommRing k] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) : (induce (ψ : R →+* S)).Linear k :=
  ⟨fun f c => ModuleCat.hom_ext ((Induced.map_smul ψ c f.hom).trans (LinearMap.ext fun x => (algebraMap_smul S c (Induced.map _ f.hom x)).symm))⟩

def induceAdj : induce φ ⊣ ModuleCat.restrictScalars φ := .mkOfHomEquiv
  { homEquiv M N := ⟨fun f => ModuleCat.semilinearMapAddEquiv φ M N (f.hom.comp (Induced.of φ)),
      fun f => ModuleCat.ofHom (Induced.lift ((ModuleCat.semilinearMapAddEquiv φ M N).symm f)),
      fun _ => ModuleCat.hom_ext (Induced.hom_ext (Induced.lift_of _)),
      fun f => ModuleCat.hom_ext (LinearMap.ext (Induced.lift_of ((ModuleCat.semilinearMapAddEquiv φ M N).symm f)))⟩
    homEquiv_naturality_left_symm f g := ModuleCat.hom_ext (Induced.hom_ext fun x => by simp)
    homEquiv_naturality_right _ _ := rfl }

instance : PreservesColimitsOfSize (induce φ) := (induceAdj φ).leftAdjoint_preservesColimits

instance [RegularRing R] : (induce φ).PreservesHomology := (induce φ).preservesHomology_of_map_exact fun T e =>
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (Balanced.map_exact _ ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 e))

instance [RegularRing R] : PreservesFiniteLimits (induce φ) := (induce φ).preservesFiniteLimits_of_preservesHomology

end GaussianCohomology
