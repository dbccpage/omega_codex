import Gln.GaussianModel.Cohomology.Family.Smooth.PolynomialAction
import Gln.GaussianModel.Cohomology.Family.Smooth.Yoneda
import Gln.GaussianModel.Cohomology.Classes.Sheaf.Main
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ProjectiveSpace
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter Finset Function CategoryTheory RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep TensorProduct
open GaussianFoundations.Laurent (OpField)
variable {k R J : Type} [Field k] [Fintype J] [OpField R] [Algebra k R] {E F G : (space k J).Rep R} {a b n : ℤ}

variable (k J) in
def axes : (space k J).System J := ⟨(1 : ℤ), MvPolynomial.X, (ordinary_space k _).mem, Ideal.le_radical.trans (ordinary_space k _).irr.le⟩

theorem ample_axes : (space k J).Ample (axes k J).deg := (ordinary_space k J).polarises.ample

theorem add_axes (a : ℤ) (m : ℕ) : HAdd.hAdd (α := (space k J).G) a (m • (axes k J).deg) = (a + m : ℤ) := congrArg (a + ·) (nsmul_one (A := ℤ) m)

variable (E n) in
def GoodFrom : Prop := ∀ a ≥ n, E.Good a

theorem GoodFrom.regular (h : GoodFrom E n) (l : n ≤ a) : E.Regular (axes k J).deg a := fun m => by rw [add_axes]; exact h _ (by omega)

theorem GoodFrom.gen (h : GoodFrom E n) (l : n + Fintype.card J ≤ a) (l' : a ≤ b) {x : E} (m : x ∈ E.deg b) : x ∈ E.spanDeg {a} := by
  obtain ⟨c, rfl⟩ := Int.le.dest l'
  have := (h.regular (le_sub_right_of_add_le l)).mem_spanDeg (Nat.le_succ _) (Nat.le_add_right _ c) (m := x)
  simp only [add_axes] at this
  simpa using this (by simpa [← add_assoc])

theorem GoodFrom.null (h : GoodFrom E n) (l : n + Fintype.card J ≤ a) {T : Submodule (space k J).A E} [E.Homog T] (m : ∀ x ∈ E.deg a, x ∈ T) :
    (space k J).Null (E ⧸ T) := Mod.null_of_ray (M := E.toMod.quot T) (g := a) ample_axes fun c => Mod.quot_deg_eq_bot fun x d =>
  Mod.spanDeg_le.2 (by rintro _ rfl; exact m) (h.gen (b := a + c) l (by simp) (add_axes (k := k) (J := J) a c ▸ d))

theorem GoodFrom.eq_zero (h : GoodFrom E n) (l : n + Fintype.card J ≤ a) (u : E ⟶ F.H 0) (z : ∀ x ∈ E.deg a, u x = 0) (x) : u x = 0 :=
  ((space k J).torsion_H F).le fun c m => (h.null l (T := u.mod.hom.ker) z (Submodule.Quotient.mk x) c m).imp fun _ e =>
    (u.hom.map_smul ..).symm.trans ((Submodule.Quotient.mk_eq_zero _).1 e)

theorem GoodFrom.isSheaf [Tame E] (h : GoodFrom E n) : E.IsSheaf := ⟨_, n, ample_axes, fun m => .of_good (h.regular le_rfl m) (Tame.finite _) (Tame.projective _)⟩

theorem eventually_goodFrom (s : E.IsSheaf) : ∀ᶠ n in atTop, GoodFrom (E.H 0) n := by
  obtain ⟨m, h⟩ := (s.eventually ample_axes (0 : ℤ)).exists
  filter_upwards [eventually_ge_atTop (m : ℤ)] with n l a l'
  obtain ⟨c, rfl⟩ := Int.le.dest (l.trans l')
  have := (h c).good
  rw [add_axes, add_axes] at this; simpa using this

theorem tame_sections (s : E.IsSheaf) : Tame (E.H 0) := ⟨s.finite 0, s.projective 0⟩

theorem Tame.of_equiv {V : ℤ → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module R (V a)] [∀ a, Module.Finite R (V a)] [∀ a, Module.Projective R (V a)]
    (e : ∀ a : ℤ, V a ≃ₗ[R] E.Part a) : Tame E := ⟨fun a => .equiv (e a), fun a => .of_equiv (e a)⟩

theorem Tame.left [Tame F] [Tame G] {u : E ⟶ F} {v : F ⟶ G} (i : Injective u.hom) (e : Exact u.hom v.hom) : Tame E :=
  .of_equiv (V := fun a => (v.part a).ker) fun a => (LinearEquiv.ofInjective _ (part_injective i a) ≪≫ₗ .ofEq _ _ (part_exact e a).linearMap_ker_eq.symm).symm

theorem Tame.right [Tame E] [Tame F] {u : E ⟶ F} {v : F ⟶ G} (e : Exact u.hom v.hom) (s : Surjective v.hom) : Tame G :=
  .of_equiv (V := fun a => _ ⧸ (u.part a).range) fun a => (part_exact e a).linearEquivOfSurjective (part_surjective s a)

theorem Tame.middle [Tame E] [Tame G] {u : E ⟶ F} {v : F ⟶ G} (i : Injective u.hom) (e : Exact u.hom v.hom) (s : Surjective v.hom) : Tame F :=
  .of_equiv (V := fun a => E.Part a × G.Part a) fun a => ((part_exact e a).splitSurjectiveEquiv (part_injective i a) (Classical.indefiniteDescription _
    ((v.part a).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (part_surjective s a))))).1.symm

instance [Tame E] : Tame (E.twist b) := .of_equiv (V := fun a => E.Part (a + b)) fun a => (E.twistPart b a).symm

theorem monomial_eq (m : J →₀ ℕ) (c : k) : MvPolynomial.monomial m c = c • xm k m := ((MvPolynomial.smul_monomial c).trans (by simp)).symm

variable (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]

variable (k J) in
structure IsFreeOn (L : (space k J).Rep R) (n : ℤ) (g : V →ₗ[R] L) : Prop where
  tame : Tame L
  good : GoodFrom L n
  mem (v : V) : g v ∈ L.deg n
  gen (a : ℤ) : ∀ x ∈ L.deg a, ∃ w : Mono J (a - n) → V, ∑ m, xm k m.1 • g (w m) = x
  coef (m : J →₀ ℕ) : ∃ c : L →+ V, ∀ v, c (xm k m • g v) = v ∧ ∀ l ≠ m, c (xm k l • g v) = 0
  desc {E : (space k J).Rep R} (f : V →ₗ[R] E.Part n) : ∃ u : L ⟶ E, ∀ v, u (g v) = (f v).1

variable (k R J n) in
theorem exists_free [Nonempty J] [Module.Finite R V] [Module.Projective R V] : ∃ (L : (space k J).Rep R) (g : _), IsFreeOn k J V L n g := by
  classical
  let L := (space k J).freeOn R V (-n : ℤ)
  have sp (a : ℤ) : Space R (L.Part a) := by
    have : Module.Finite k ((space k J).O.deg (a + -n)) := .of_fg ((space k J).fg_deg _)
    exact .congr ⟨.equiv (AlgebraTensorModule.congr (.refl R V) (Module.finBasis k _).repr ≪≫ₗ finsuppScalarRight k R V _).symm, inferInstance⟩
      ((space k J).O.timesPart R V (a + -n) ≪≫ₗ (Rep.twistPart _ _ _).symm)
  have mem (v : V) : (1 : (space k J).A) ⊗ₜ v ∈ L.deg n := Mod.tmul_mem_times (M := (space k J).O) ((add_neg_cancel n).symm ▸ (space k J).one_mem) v
  refine ⟨L, inPart L n ∘ₗ ⟨⟨fun v => ⟨(1 : (space k J).A) ⊗ₜ v, mem v⟩,
    fun _ _ => Rep.Part.ext (tmul_add ..)⟩, fun _ _ => rfl⟩, ⟨fun a => (sp a).1, fun a => (sp a).2⟩, fun a l => Mod.good_twist.2 ?_, mem,
    fun a x h => ?_, fun m => ?_, fun {E} f => ⟨E.fromFree f, fun v => one_smul ..⟩⟩
  · have o : (space k J).O.Good (a + -n) := space_good k J (by have := Nat.card_pos (α := J); omega)
    exact ClassSpace.Line.good_copies V o
  · change ∃ w : Mono J (a - n) → V, ∑ m, xm k m.1 • ((1 : (space k J).A) ⊗ₜ[k] w m) = x
    have add x y : (∃ w : Mono J (a - n) → V, ∑ m, xm k m.1 • ((1 : (space k J).A) ⊗ₜ[k] w m) = x) →
        (∃ w : Mono J (a - n) → V, ∑ m, xm k m.1 • ((1 : (space k J).A) ⊗ₜ[k] w m) = y) →
        ∃ w : Mono J (a - n) → V, ∑ m, xm k m.1 • ((1 : (space k J).A) ⊗ₜ[k] w m) = x + y := by
      rintro ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, by simp [tmul_add, sum_add_distrib]⟩
    refine Mod.times_induction (M := (space k J).O) h (fun f d v => ?_) add
    induction d using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ p q => rw [add_tmul]; exact add _ _ p q
    | monomial m c e =>
      refine ⟨Pi.single ⟨m, e⟩ (c • v), (sum_eq_single ⟨m, e⟩ (by simp +contextual) (by simp)).trans ?_⟩
      rw [Pi.single_eq_same, ← tmul_eq_smul_one_tmul, monomial_eq, smul_tmul]
  · refine ⟨((TensorProduct.lid k V).toLinearMap ∘ₗ (MvPolynomial.lcoeff k m).rTensor V).toAddMonoidHom, fun v => ?_⟩
    change ((MvPolynomial.monomial m (1 : k) * 1).coeff m) • v = v ∧ ∀ l ≠ m, ((MvPolynomial.monomial l (1 : k) * 1).coeff m) • v = 0
    simp +contextual

variable {V} {L : (space k J).Rep R} {g : V →ₗ[R] L} (h : IsFreeOn k J V L n g)
include h
omit [Module k V] [IsScalarTower k R V]

theorem IsFreeOn.mem_of {T : Submodule (space k J).A L} (m : ∀ v, g v ∈ T) : ∀ x, x ∈ T :=
  L.induction (fun a x d => let ⟨_, e⟩ := h.gen a x d; e ▸ sum_mem fun _ _ => T.smul_mem _ (m _)) fun _ _ => add_mem

theorem IsFreeOn.low {x : L} (d : x ∈ L.deg a) (l : a < n) : x = 0 :=
  let ⟨_, e⟩ := h.gen a x d; e ▸ sum_eq_zero fun m _ => by have := m.2; rw [wt_eq] at this; omega

theorem IsFreeOn.freeAt : FreeAt L n := by
  refine ⟨fun a x d => let ⟨w, e⟩ := h.gen a x d; ⟨_, fun _ => h.mem _, e⟩, fun m => ?_⟩
  obtain ⟨c, e⟩ := h.coef m
  refine ⟨g.toAddMonoidHom.comp c, fun x d => ?_⟩
  obtain ⟨v, rfl⟩ : x ∈ g.range := let ⟨_, e⟩ := h.gen n x d; e ▸ sum_mem fun m _ => by
    simp [show m.1 = 0 by simpa [wt_eq, Finsupp.degree_eq_zero_iff] using m.2]
  simp +contextual [(e v).1, (e v).2]

end GaussianCohomology.Family.Smooth
