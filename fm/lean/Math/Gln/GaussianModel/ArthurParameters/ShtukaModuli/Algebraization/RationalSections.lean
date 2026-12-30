import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.FormalSections
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Points.ProjectivityCriteria

noncomputable section
namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety MvPowerSeries
variable {k Z : Type} [Field k] {P : Variety k} {d : ℕ} (T : Z → Germ P d)

structure Ext where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra k A]
  deg : P.G → Submodule k A
  [graded : GradedAlgebra deg]
  ι : P.A →ₐ[k] A
  ι_mem {g : P.G} {a : P.A} : a ∈ P.deg g → ι a ∈ deg g
  val : A →ₐ[k] Z → MvPowerSeries (Fin d) k
  val_ι (a : P.A) : val (ι a) = evals T a
  eq_zero {g : P.G} {a : A} : a ∈ deg g → val a = 0 → a = 0
  val_mem {g : P.G} {a : A} : a ∈ deg g → val a ∈ rational T g

attribute [instance] Ext.ring Ext.algebra Ext.graded
attribute [simp] Ext.val_ι

open DirectSum in
theorem exists_full : ∃ E : Ext T, ∀ g, ∀ f ∈ rational T g, ∃ a ∈ E.deg g, E.val a = f := by
  let deg g := (lof k P.G (fun g => rational T g) g).range
  have : SetLike.GradedMonoid deg :=
    { one_mem := ⟨GradedMonoid.GOne.one (A := fun g => rational T g), rfl⟩
      mul_mem := by rintro g h _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, (of_mul_of (A := fun g => rational T g) a b).symm⟩ }
  let : GradedAlgebra deg := (isInternal_range_lof (k := k) fun g => rational T g).gradedAlgebra
  let u g : P.deg g →ₗ[k] rational T g := (evals T).toLinearMap.restrict fun _ h => formal_le (evals_mem T h)
  let ι := (toAlgebra k (fun g => P.deg g) (fun g => lof k P.G (fun g => rational T g) g ∘ₗ u g)
    (congrArg (of (fun g => rational T g) 0) (Subtype.ext (map_one (evals T)))) fun {g h} a b =>
      (congrArg (of (fun g => rational T g) (g + h)) (Subtype.ext (map_mul (evals T) a.1 b.1))).trans
        (of_mul_of (A := fun g => rational T g) (u g a) (u h b)).symm).comp (decomposeAlgEquiv P.deg).toAlgHom
  have e {g a} (h : a ∈ P.deg g) : ι a = of (fun g => rational T g) g (u g ⟨a, h⟩) := by
    simp [ι, decompose_of_mem _ h]
    exact toAddMonoid_of (fun g => (lof k P.G (fun g => rational T g) g ∘ₗ u g).toAddMonoidHom) g ⟨a, h⟩
  have v (g) (f : rational T g) := coeAlgHom_of (rational T) g f
  refine ⟨⟨⨁ g, rational T g, deg, ι, fun h => LinearMap.mem_range.2 ⟨_, (e h).symm⟩, coeAlgHom (rational T), fun a => ?_, ?_, ?_⟩, fun g f h => ?_⟩
  · induction a using P.O.induction with
    | mem g a h => rw [e h, v]; rfl
    | add a b x y => simp only [map_add, x, y]
  · rintro g _ ⟨f, rfl⟩ z
    rw [show f = 0 from Subtype.ext ((v ..).symm.trans z), map_zero]
  · rintro g _ ⟨f, rfl⟩
    exact Set.mem_of_eq_of_mem (v ..) f.2
  · exact ⟨_, LinearMap.mem_range_self (lof k P.G (fun g => rational T g) g) ⟨f, h⟩, v g ⟨f, h⟩⟩

namespace Ext
variable {T} (E : Ext T) {g : P.G} {a : E.A} {y z : Z}

instance : Algebra P.A E.A := E.ι.toAlgebra
instance : IsScalarTower k P.A E.A := .of_algHom E.ι
theorem smul_def (c : P.A) (a : E.A) : c • a = E.ι c * a := rfl

abbrev X : Variety k where
  G := P.G
  A := E.A
  deg := E.deg
  irr := P.irr.map E.ι.toRingHom
  irr_fg := P.irr_fg.map _
  irr_homog := P.isHomogeneous_map _ id fun _ _ => E.ι_mem

abbrev map : Map E.X P := ⟨E.ι.toRingHom, .id _, E.ι_mem, Ideal.le_radical⟩
instance : E.map.Linear := ⟨E.ι.commutes⟩

section
variable (x : E.X.Point) (I J : Ideal E.A) [hI : E.X.Homog I] [hJ : E.X.Homog J]
instance : x.ideal.IsPrime := x.isPrime
instance : E.X.Homog x.ideal := x.homog
instance : E.X.Homog ⊥ := ⟨.bot _⟩
instance : E.X.Homog (I ⊔ J) := ⟨hI.out.sup hJ.out⟩
instance : E.X.Homog (I • ⊤) := ⟨hI.out.mul (.top _)⟩
instance (n : ℕ) : E.X.Homog (I ^ n) := (show ∀ (X : Variety k) I, X.Homog I → X.Homog (I ^ n) from fun _ _ _ => inferInstance) _ _ hI
instance : E.X.O.Homog I := (show ∀ (X : Variety k) I, X.Homog I → X.O.Homog I from fun _ _ _ => inferInstance) _ _ hI
instance (s : E.X.Form) : E.X.Homog (.span {s.val}) := E.X.homog_span fun _ h => ⟨_, h ▸ s.mem⟩
instance (I : Ideal P.A) [P.Homog I] : E.X.Homog (I.map E.map.ring) :=
  (show ∀ (X : Variety k) (f : Map X P), X.Homog (I.map f.ring) from fun _ _ => inferInstance) _ E.map
end

instance [P.Projective] [h : Module.Finite P.A E.A] : E.X.Projective := .of_finite E.map h Function.bijective_id Ideal.le_radical
instance [P.Projective] [Module.Finite P.A E.A] : IsNoetherianRing E.A := .of_finite P.A _

def germ (z : Z) : Germ E.X d where
  eval := (Pi.evalAlgHom k _ z).comp E.val
  relevant := let ⟨a, m, n⟩ := (T z).relevant; ⟨E.ι a, Ideal.mem_map_of_mem _ m, by simpa⟩
  immersion v h := (T z).immersion v fun s => by simpa using h (E.map.form s)

@[simp] theorem germ_eval : (E.germ z).eval = (Pi.evalAlgHom k _ z).comp E.val := rfl

theorem mem_pt (h : a ∈ E.deg g) : a ∈ (E.germ z).pt.ideal ↔ constantCoeff (E.val a z) = 0 := (E.germ z).mem_pt h

theorem ι_mem_pt (s : P.Form) : E.ι s.val ∈ (E.germ z).pt.ideal ↔ s.val ∈ (T z).pt.ideal := by
  rw [E.mem_pt (E.ι_mem s.mem), (T z).mem_pt s.mem, val_ι, evals_apply]

theorem map_pt (z : Z) : E.map.pt (E.germ z).pt = (T z).pt := Point.ext_forms fun s => (E.map.mem_pt s.mem).trans (E.ι_mem_pt s)

theorem exists_conductor [h : Module.Finite P.A E.A] : ∃ b, (∀ z, b z ≠ 0) ∧ ∀ a, b * E.val a ∈ sums T := by
  have (a : E.A) : ∃ b ∈ sums T, (∀ z, b z ≠ 0) ∧ b * E.val a ∈ sums T := by
    induction a using E.X.O.induction with
    | mem g a h => obtain ⟨_, b, m, n, e⟩ := E.val_mem h; exact ⟨b, mem_sums m, n, mem_sums e⟩
    | add _ _ u v =>
      obtain ⟨⟨b, m, n, e⟩, b', m', n', e'⟩ := And.intro u v
      exact ⟨_, mul_mem m m', fun z => mul_ne_zero (n z) (n' z), by convert add_mem (mul_mem m' e) (mul_mem m e') using 1; rw [map_add]; ring⟩
  classical
  choose b m n e using this
  obtain ⟨t, span⟩ := h.fg_top
  refine ⟨∏ a ∈ t, b a, fun z => by simp [Finset.prod_eq_zero_iff, n], fun a => ?_⟩
  induction span.ge (x := a) trivial using Submodule.span_induction with
  | mem a h => rw [← t.prod_erase_mul _ h, mul_assoc]; exact mul_mem (prod_mem fun _ _ => m _) (e a)
  | zero => simp
  | add _ _ _ _ u v => simpa [mul_add] using add_mem u v
  | smul c a _ u =>
    rw [smul_def, map_mul, val_ι, mul_left_comm]
    refine mul_mem ?_ u
    induction c using P.O.induction with
    | mem g c h => exact mem_sums (evals_mem T h)
    | add _ _ u v => simpa only [map_add] using add_mem u v

variable (H : IsTube T)
include H

theorem injective (z : Z) (s : E.X.Form) (e : (E.germ z).eval s.val = 0) : s.val = 0 := E.eq_zero s.mem (H.eq_zero (E.val_mem s.mem) e)

theorem isDomain : IsDomain E.A := by
  obtain ⟨z⟩ := H.nonempty
  have := (E.germ z).eval.domain_nontrivial
  have : (⊥ : Ideal E.X.A).IsPrime := isPrime_of_forms bot_ne_top fun s t (e : _ = 0) =>
    Or.imp (E.injective H z s) (E.injective H z t) (by rw [← mul_eq_zero, ← map_mul, e, map_zero])
  exact .of_bot_isPrime _

theorem integral : E.X.Integral := have := E.isDomain H; H.nonempty.elim fun z => .of_point (E.germ z).pt

theorem pt_eq (e : (T y).pt = (T z).pt) : (E.germ y).pt = (E.germ z).pt := Point.ext_forms fun s => by
  rw [E.mem_pt s.mem, E.mem_pt s.mem, H.value_eq_zero (E.val_mem s.mem) e]

end Ext
end ArthurParameters.Carrier.Germs
