import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.SL2
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Mathlib.RingTheory.LocalProperties.Basic

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open Matrix RamanujanBound
open scoped MatrixGroups
variable {k R S Γ Γ' : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [AddCommGroup Γ] [AddCommGroup Γ']

variable (R) in
abbrev Gal := ℕ → SL(2, R)

def Gal.map (f : R →+* S) (m : Gal R) : Gal S := fun j => (m j).map f

@[simp] theorem Gal.map_apply (f : R →+* S) (m : Gal R) (j a b) : m.map f j a b = f (m j a b) := rfl

variable (k) in
def StepCoordinateRing : Type := MvPolynomial (ℕ × Fin 2 × Fin 2) k ⧸
  Ideal.span (.range fun j => (.X (j, 0, 0) * .X (j, 1, 1) - .X (j, 0, 1) * .X (j, 1, 0) - 1 : MvPolynomial (ℕ × Fin 2 × Fin 2) k))
deriving CommRing, Algebra k

def value (m : Gal R) : StepCoordinateRing k →ₐ[k] R := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun p => m p.1 p.2.1 p.2.2) fun _ h =>
  (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := k) fun p : ℕ × Fin 2 × Fin 2 => m p.1 p.2.1 p.2.2))).2
    (Set.range_subset_iff.2 fun j => by simp [SL2.det_eq]) h

variable (k) in
def univ : Gal (StepCoordinateRing k) := fun j => ⟨of fun a b => Ideal.Quotient.mk _ (.X (j, a, b)),
  (det_fin_two _).trans (Ideal.Quotient.eq.2 (Ideal.subset_span ⟨j, rfl⟩))⟩

@[simp] theorem value_entry (m : Gal R) (j a b) : value m (univ k j a b) = m j a b := MvPolynomial.aeval_X _ _

@[elab_as_elim] theorem StepCoordinateRing.induction {P : StepCoordinateRing k → Prop} (const : ∀ c, P (algebraMap k _ c)) (add : ∀ f g, P f → P g → P (f + g))
    (mul : ∀ f j a b, P f → P (f * univ k j a b)) (f) : P f := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  induction f using MvPolynomial.induction_on with
  | C c => exact const c
  | add f g p q => exact add _ _ p q
  | mul_X f i p => exact mul _ i.1 i.2.1 i.2.2 p

theorem map_value (φ : R →ₐ[k] S) (m : Gal R) (f : StepCoordinateRing k) : φ (value m f) = value (m.map φ) f := by induction f using StepCoordinateRing.induction <;> simp [*]
@[simp] theorem value_univ (f : StepCoordinateRing k) : value (univ k) f = f := by induction f using StepCoordinateRing.induction <;> simp [*]
@[simp] theorem map_univ (m : Gal R) : (univ k).map (value m : StepCoordinateRing k →ₐ[k] R) = m := by ext; simp

theorem eq_zero_of_local {f : StepCoordinateRing k} (h : ∀ (R : Type) [CommRing R] [Algebra k R] [IsLocalRing R] (m : Gal R), value m f = 0) : f = 0 :=
  eq_zero_of_localization f fun J _ => by simpa [h] using map_value (IsScalarTower.toAlgHom k (StepCoordinateRing k) (Localization.AtPrime J)) (univ k) f

variable (k) in
def general : Gal (MvPolynomial (ℕ × Fin 4) k) := fun j => SL2.lower (.X (j, 0)) * (SL2.upper (.X (j, 1)) * SL2.lower (.X (j, 2)) * SL2.upper (.X (j, 3)))

theorem exists_general [IsLocalRing R] (m : Gal R) : ∃ c : ℕ × Fin 4 → R, (general k).map (MvPolynomial.aeval (R := k) c) = m := by
  choose a b c d e using fun j => SL2.exists_word (m j)
  exact ⟨fun p => ![a, b, c, d] p.2 p.1, funext fun j => by simp [e j, general, Gal.map]⟩

theorem general_injective : Function.Injective (value (k := k) (general k)) := (injective_iff_map_eq_zero _).2 fun f e => eq_zero_of_local fun R _ _ _ m => by
  obtain ⟨c, rfl⟩ := exists_general (k := k) m
  rw [← map_value, e, map_zero]

instance [IsDomain k] : IsDomain (StepCoordinateRing k) := general_injective.isDomain

variable (γ : ℕ → Fin 2 → Γ) {f f' : StepCoordinateRing k} {g g' : Γ}

def scale (χ : AddChar Γ R) (m : Gal R) : Gal R := fun j =>
  ⟨!![χ (γ j 0) * m j 0 0, χ (-γ j 1) * m j 0 1; χ (γ j 1) * m j 1 0, χ (-γ j 0) * m j 1 1], by
    have e (g) : χ g * χ (-g) = 1 := by simp [← χ.map_add_eq_mul]
    rw [det_fin_two_of]; linear_combination SL2.det_eq (m j) + m j 0 0 * m j 1 1 * e (γ j 0) - m j 0 1 * m j 1 0 * e (γ j 1)⟩

@[simp] theorem scale_apply (χ : AddChar Γ R) (m j a) : scale γ χ m j a 0 = χ (γ j a) * m j a 0 := by fin_cases a <;> rfl

variable (k) in
def forms (g : Γ) : Submodule k (StepCoordinateRing k) where
  carrier := {f | ∀ (R : Type) [CommRing R] [Algebra k R] (χ : AddChar Γ R) (m), value (scale γ χ m) f = χ g * value m f}
  zero_mem' := by simp
  add_mem' p q R _ _ χ m := by simp [p R, q R, mul_add]
  smul_mem' c f p R _ _ χ m := by simp [p R]

theorem entry_mem (j a) : univ k j a 0 ∈ forms k γ (γ j a) := fun _ _ _ _ _ => by simp

instance : SetLike.GradedMonoid (forms k γ) where
  one_mem _ _ _ _ _ := by simp
  mul_mem _ _ _ _ p q R _ _ χ m := by simp only [map_mul, p R, q R, χ.map_add_eq_mul]; ring

variable {γ} in
theorem forms_comp (e : Γ →+ Γ') (h : f ∈ forms k γ g) : f ∈ forms k (fun j a => e (γ j a)) (e g) := fun R _ _ χ m => by
  convert h R (χ.compAddMonoidHom e) m using 3
  · funext j; simp [scale]
  · rfl

variable (k) in
def homogeneous : Submonoid (StepCoordinateRing k) := SetLike.homogeneousSubmonoid (forms k γ)

theorem span_homogeneous (f : StepCoordinateRing k) : f ∈ Submodule.span k (homogeneous k γ) := by
  suffices f ∈ Algebra.adjoin k (homogeneous k γ : Set (StepCoordinateRing k)) by simpa [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] using this
  refine f.induction (algebraMap_mem _) (fun _ _ => add_mem) fun f j a b h => mul_mem h (Algebra.subset_adjoin ?_)
  exact ⟨!![γ j 0, -γ j 1; γ j 1, -γ j 0] a b, fun _ _ _ _ _ => by fin_cases a <;> fin_cases b <;> simp [scale]⟩

variable (R Γ) in
def genericChar : AddChar Γ (AddMonoidAlgebra R Γ) := ⟨(.single · 1), rfl, by simp [AddMonoidAlgebra.single_mul_single]⟩

def orbit (m : Gal R) : Gal (AddMonoidAlgebra R Γ) := scale γ (genericChar R Γ) (m.map (algebraMap R _))

variable {γ} in
theorem value_orbit (h : f ∈ forms k γ g) (m : Gal R) : value (orbit γ m) f = .single g (value m f) := by
  rw [orbit, h]
  exact congr(_ * $(map_value (IsScalarTower.toAlgHom k R (AddMonoidAlgebra R Γ)) m f)).symm.trans (by simp [genericChar, AddMonoidAlgebra.single_mul_single])

theorem exists_part (f : StepCoordinateRing k) (g) : ∃ p ∈ forms k γ g, ∀ (R : Type) [CommRing R] [Algebra k R] (m : Gal R), (value (orbit γ m) f).coeff g = value m p := by
  induction span_homogeneous γ f using Submodule.span_induction with
  | mem f h =>
    obtain ⟨g', h⟩ := h
    obtain rfl | ne := eq_or_ne g' g
    exacts [⟨f, h, by simp [value_orbit h]⟩, ⟨0, zero_mem _, by simp [value_orbit h, ne]⟩]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨⟨p, a, e⟩, q, b, f⟩ := And.intro a b; exact ⟨p + q, add_mem a b, by simp [e, f]⟩
  | smul c _ _ a => obtain ⟨p, a, e⟩ := a; exact ⟨c • p, Submodule.smul_mem _ _ a, by simp [e]⟩

variable (k) in
structure Frame where
  A : Subalgebra k (StepCoordinateRing k)
  irr : Ideal A
  gens : ∃ s : Set (StepCoordinateRing k), s.Finite ∧ s ⊆ homogeneous k γ ∧ Algebra.adjoin k s = A
  irr_gens : ∃ s : Set A, s.Finite ∧ (∀ f ∈ s, f.1 ∈ homogeneous k γ) ∧ Ideal.span s = irr

namespace Frame
variable {γ} (M : Frame k γ) [DecidableEq Γ'] (e : Γ →+ Γ')

@[elab_as_elim] theorem induction {P : M.A → Prop} (mem : ∀ g (f : M.A), f.1 ∈ forms k γ g → P f) (add : ∀ f g, P f → P g → P (f + g)) (f) : P f := by
  obtain ⟨s, -, h, e⟩ := M.gens
  suffices ∀ f ∈ Submodule.span k (Submonoid.closure s : Set (StepCoordinateRing k)), ∀ c : k, ∃ a, P a ∧ a.1 = c • f by
    obtain ⟨a, p, e⟩ := this f (by rw [← Algebra.adjoin_eq_span, e]; exact f.2) 1
    exact Subtype.ext (e.trans (one_smul _ _)) ▸ p
  intro f m
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨a, g, p⟩ := (Submonoid.closure_le (S := M.A.toSubmonoid ⊓ homogeneous k γ)).2 (fun f m => ⟨e ▸ Algebra.subset_adjoin m, h m⟩) m
    exact fun c => ⟨c • ⟨f, a⟩, mem g _ (Submodule.smul_mem _ c p), rfl⟩
  | zero => exact fun c => ⟨0, mem 0 0 (zero_mem _), by simp⟩
  | add _ _ _ _ p q => intro c; obtain ⟨⟨a, p, e⟩, b, q, f⟩ := And.intro (p c) (q c); exact ⟨_, add a b p q, by simp [e, f]⟩
  | smul d _ _ p => exact fun c => smul_smul c d (_ : StepCoordinateRing k) ▸ p _

instance finiteType : Algebra.FiniteType k M.A := let ⟨_, f, _, e⟩ := M.gens; e ▸ .adjoin_of_finite f

def deg (g : Γ') : Submodule k M.A := (forms k (fun j a => e (γ j a)) g).comap M.A.val.toLinearMap

theorem isInternal : DirectSum.IsInternal (M.deg e) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s f p z g m => ?_)
    (Submodule.eq_top_iff'.2 (M.induction (fun g f h => Submodule.mem_iSup_of_mem (e g) (forms_comp e h)) fun _ _ => add_mem))
  have := congr((value (orbit (fun j a => e (γ j a)) (univ k)) (M.A.val $z)).coeff g)
  rw [map_sum, map_sum, Finset.sum_congr rfl fun g m => value_orbit (f := M.A.val (f g)) (p g m) _] at this
  simpa [Finsupp.single_apply, m] using this

instance : GradedAlgebra (M.deg e) := Variety.gradedOf ⟨{
  one_mem := SetLike.one_mem_graded (forms k _)
  mul_mem := fun _ _ _ _ p q => SetLike.mul_mem_graded (A := forms k fun j a => e (γ j a)) p q }, M.isInternal e⟩

@[instance_reducible] def variety [IsAddTorsionFree Γ'] : Variety k where
  G := Γ'
  A := M.A
  deg := M.deg e
  irr := M.irr
  irr_fg := let ⟨_, f, _, e⟩ := M.irr_gens; e ▸ Submodule.fg_span f
  irr_homog := let ⟨_, _, h, q⟩ := M.irr_gens; q ▸ Ideal.homogeneous_span _ _ fun f m => let ⟨_, p⟩ := h f m; ⟨_, forms_comp e p⟩

end Frame
end ArthurParameters.Word
