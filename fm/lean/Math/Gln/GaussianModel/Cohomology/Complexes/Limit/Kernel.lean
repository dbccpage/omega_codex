import Gln.GaussianModel.Cohomology.Window.Defs
import Gln.GaussianModel.Cohomology.Classes.BaseChange.Sheaf
import Gln.GaussianModel.Cohomology.Classes.Sheaf.Regular

noncomputable section
namespace GaussianCohomology.Cut.Limit
open Function RamanujanBound Variety

variable {k Λ S B : Type} [Field k] [Ring Λ] [Algebra k Λ] [RegularRing Λ] [Ring S] [Algebra k S] [Ring B] [Algebra k B] {X : Variety k} {φ : Λ →ₐ[k] S}

theorem induces_range {M N M' N' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    {φ : Λ →+* S} {i : M → M'} {j : N → N'} (a : Induces φ i) (b : Induces φ j) (p : M →ₗ[Λ] N) (p' : M' →ₗ[S] N') (w : ∀ x, p' (i x) = j (p x))
    {A A'} (h : A = p.range) (h' : A' = p'.range) : ∃ l : A →ₛₗ[φ] A', IsInduced l ∧ ∀ x, (l x).1 = j x := by
  subst h h'
  obtain ⟨j, c, rfl⟩ := b.exists_lin
  let l : p.range →ₛₗ[φ] p'.range := (j.domRestrict _).codRestrict _ (by rintro ⟨_, x, rfl⟩; exact ⟨_, w x⟩)
  exact ⟨l, ⟨.of_comp (f := Subtype.val) ((isInduced_of φ _).injective c (f := p.range.subtype) (f' := p'.range.subtype ∘ₗ Induced.lift l) (by simp [l]) Subtype.val_injective),
    p'.surjective_rangeRestrict.forall.2 fun z => a.induction (fun x => ⟨Induced.of φ ⟨_, x, rfl⟩, Subtype.ext (by simp [l, w])⟩)
      (fun s _ ⟨x, e⟩ => ⟨s • x, by simp [e]⟩) (fun _ _ ⟨x, e⟩ ⟨y, f⟩ => ⟨x + y, by simp [e, f]⟩) z⟩, fun _ => rfl⟩

structure Extends (φ : Λ →ₐ[k] S) (V : WindowAlgebraModule k Λ B) (V' : WindowAlgebraModule k S B) (j : V →ₛₗ[(φ : Λ →+* S)] V') : Prop where
  induced : IsInduced j
  act (b : B) (v : V) : j (V.act b v) = V'.act b (j v)

variable (φ) in
theorem extends_ideal {ρ : B →ₐ[k] Λ} {t : Λ} (c : ∀ b, Commute t (ρ b)) : ∃ j, Extends φ (.ideal ρ t c) (.ideal (φ.comp ρ) (φ t) fun b => (c b).map φ) j := by
  obtain ⟨l, i, e⟩ := induces_range (IsInduced.self (φ : Λ →+* S)).induces (IsInduced.self _).induces (.toSpanSingleton _ _ t) (.toSpanSingleton _ _ (φ t))
    (fun x => (map_mul φ x t).symm) (LinearMap.span_singleton_eq_range ..) (LinearMap.span_singleton_eq_range ..)
  exact ⟨l, i, fun b v => Subtype.ext ((e _).trans ((map_mul φ v.1 (ρ b)).trans (congrArg (· * _) (e v).symm)))⟩

namespace Extends
variable {V : WindowAlgebraModule k Λ B} {V' : WindowAlgebraModule k S B} {j : V →ₛₗ[(φ : Λ →+* S)] V'} (h : Extends φ V V' j)
include h

omit [RegularRing Λ] in
theorem pi (m : Type) [Finite m] : Induces (φ : Λ →+* S) fun (v : m → V) i => j (v i) :=
  (IsInduced.pi (fun _ => h.induced) (c := ⟨⟨fun (v : m → V) i => j (v i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩) fun _ _ => rfl).induces

omit [RegularRing Λ] in
theorem mat {m n : Type} [Fintype m] (a : Matrix m n B) (v) : V'.mat a (fun i => j (v i)) = fun i => j (V.mat a v i) := by ext; simp [WindowAlgebraModule.mat_apply, h.act]

theorem regular {d : Test B} (r : d.Regular V) : d.Regular V' :=
  Test.regular_iff_exact.2 ((h.pi _).induced.exact (h.pi _).induced (h.pi _).induced (h.mat _) (h.mat _) (Test.regular_iff_exact.1 r))

theorem like [X.Projective] (u : FormMatrixWithCoefficients X B) : ((u.rep V).map φ).Like (u.rep V') := by
  obtain ⟨β⟩ : Nonempty (Bases X) := inferInstance
  let f : V →ₗ[k] V' := ⟨j.toAddHom, fun c v => by simpa using j.map_smulₛₗ (algebraMap k Λ c) v⟩
  let F : u.rep V →ₗ[X.A] u.rep V' := (FormMatrixWithCoefficients.along X _ f).restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, (u.along_lin (by exact h.act) x).symm⟩)
  refine ((u.rep V).isMap φ).change.like_self (.of_parts (changes_id X φ) F fun g => ?_)
  obtain ⟨l, i, e⟩ := induces_range (h.pi _) (h.pi _) _ _ (h.mat (u.part β g)) rfl rfl
  refine ⟨fun x => u.partEquiv β V' g (l ((u.partEquiv β V g).symm x)), i.induces.congr (u.partEquiv β V g).toAddMonoidHom (u.partEquiv β V' g).toAddMonoidHom
    (u.partEquiv β V g).bijective (u.partEquiv β V' g).bijective (u.partEquiv β V g).map_smul (u.partEquiv β V' g).map_smul (fun x => congrArg (u.partEquiv β V' g <| l ·) (LinearEquiv.symm_apply_apply _ x)),
    (u.partEquiv β V g).surjective.forall.2 fun x => Subtype.ext (funext fun a => ?_)⟩
  simp only [LinearEquiv.symm_apply_apply]
  rw [u.val_partEquiv, e]
  exact (congrArg (f.baseChange X.A) (u.val_partEquiv β V g x a)).trans (β.baseChange_element ..)

end Extends

theorem isSheaf_rep [X.Projective] {u : FormMatrixWithCoefficients X B} {d : Test B} (h : u.IsKernel d) {V : WindowAlgebraModule k Λ B} (s : Rep.Space Λ V) (r : d.Regular V) : (u.rep V).IsSheaf := by
  obtain ⟨β, _, p, -, f⟩ := h
  obtain ⟨_, _⟩ := s
  refine Rep.isSheaf_of_eventually p.ample ((f 0).mono fun _ f => ?_)
  rw [zero_add] at f
  have _p (m : Type) [Fintype m] : Module.Projective Λ (m → V) := .of_equiv (DFinsupp.linearEquivFunOnFintype (R := Λ))
  exact .of_good (f.good r) (.equiv (u.partEquiv β V _)) (.of_equiv (u.partEquiv β V _))

end GaussianCohomology.Cut.Limit
