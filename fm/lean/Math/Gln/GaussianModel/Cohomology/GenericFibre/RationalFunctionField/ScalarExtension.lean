import Gln.GaussianModel.Cohomology.Field.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.RationalFunctions

noncomputable section
namespace GaussianCohomology
open GaussianFoundations.Laurent Set Function

variable {k K R R' R'' : Type} [Field k] [Field K] [OpField R] [OpField R'] [OpField R''] [Algebra k R]

variable (k) in
def Indep (i : R →ₒ R') (U : Set R') : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (v : ι → R'), (∀ a, v a ∈ U) → v ≠ 0 → ∃ c : ι → k, c ≠ 0 ∧ ∀ r : ι → R, ‖∑ a, c a • r a‖ ≤ ‖∑ a, v a * i (r a)‖

namespace Indep
variable {i : R →ₒ R'} {U V : Set R'}

theorem mono (h : Indep k i U) (l : V ⊆ U) : Indep k i V := fun _ _ v m => h v fun a => l (m a)

variable (k i) in
theorem self : Indep k i (range fun c => i (algebraMap k R c)) := fun ι _ v m z => by
  choose c e using m
  refine ⟨c, fun h => z (funext fun a => by simp [← e, h]), fun r => ?_⟩
  rw [← i.rank_map]; simp [← e, Algebra.smul_def]

theorem map (h : Indep k i U) (φ : R' →ₒ R'') : Indep k (φ.comp i) (φ '' U) := fun ι _ v m z => by
  choose w m e using m
  obtain ⟨c, n, l⟩ := h w m fun h => z (funext fun a => by simp [← e, h])
  exact ⟨c, n, fun r => (l r).trans (by rw [← φ.rank_map]; simp [e])⟩

theorem of_map (φ : R' →ₒ R'') (h : Indep k (φ.comp i) (φ '' U)) : Indep k i U := fun ι _ v m z => by
  obtain ⟨c, n, l⟩ := h (φ ∘ v) (fun a => ⟨_, m a, rfl⟩) fun h => z (funext fun a => φ.injective (by simpa using congrFun h a))
  exact ⟨c, n, fun r => (l r).trans (by rw [← φ.rank_map]; simp)⟩

theorem ser (h : Indep k i U) : Indep k (Ser.C.comp i) {X | X ∈ Ser.series R' ∧ ∀ n, Ser.coeff n X ∈ U} := fun ι _ v m z => by
  choose b hb using fun a => Ser.exists_val (m a).1
  obtain ⟨B, hB⟩ := (finite_range b).bddBelow
  obtain ⟨n, ⟨a, ne⟩, least⟩ := Int.exists_least_of_bdd (P := fun n => ∃ a, Ser.coeff n (v a) ≠ 0)
    ⟨B, fun n ⟨a, e⟩ => (hB ⟨a, rfl⟩).trans (not_lt.1 fun l => e (Ser.Val.coeff_eq_zero (hb a) (mod_cast l)))⟩
    (let ⟨a, e⟩ := ne_iff.1 z; (Ser.exists_order (m a).1 e).imp fun _ h => ⟨a, h.1⟩)
  have val a : v a ∈ Ser.Val n := Ser.mem_val.2 ⟨(m a).1, fun j l => by_contra fun e => (least j ⟨a, e⟩).not_gt (mod_cast l)⟩
  obtain ⟨c, z, l⟩ := h (fun a => Ser.coeff n (v a)) (fun a => (m a).2 n) (ne_iff.2 ⟨a, ne⟩)
  refine ⟨c, z, fun r => (l r).trans (le_trans ?_ (Ser.rk_le_rank (n + 1) _))⟩
  simp only [OpHom.comp_apply]
  rw [Ser.rk_succ (sum_mem fun a _ => Ser.Val.mul_right (val a) Ser.Val.C)]
  simp [Ser.coeff_mul_C (m _).1]

theorem laurent {A : Type} [CommRing A] {f : A →+* R'} (h : Indep k i (range f)) : Indep k (Ser.C.comp i) (range fun P => Ser.of (Formal.map f P)) :=
  h.ser.mono (range_subset_iff.2 fun P => by simp)

end Indep

variable (K) in
structure IsRational [Algebra k R'] [Algebra K R'] (i : R →ₒ[k] R') : Prop where
  indep : Indep k i.toOpHom (range (algebraMap K R'))
  generates : Generates (Sum.elim i (algebraMap K R'))

variable [Algebra k K]

variable (k K R) in
structure RatExt where
  {carrier : Type}
  [field : OpField carrier]
  [algebra : Algebra k carrier]
  [scalars : Algebra K carrier]
  [tower : IsScalarTower k K carrier]
  emb : R →ₒ[k] carrier
  rational : IsRational K emb

attribute [instance] RatExt.field RatExt.algebra RatExt.scalars RatExt.tower
instance : CoeSort (RatExt k K R) Type := ⟨RatExt.carrier⟩

abbrev algebraOfScalar {A : Type} [CommRing A] (f : A →+* Scalar R') : Algebra A R' :=
  ((algebraMap _ R').comp f).toAlgebra' fun _ _ => Algebra.commutes ..

variable (k R) in
def IsAdjoinable (A : Type) [CommRing A] (c : k →+* A) : Prop := ∃ (E : Type) (_ : OpField E) (i : R →ₒ E) (f : A →+* Scalar E), Injective f ∧
  (∀ x, algebraMap _ E (f (c x)) = i (algebraMap k R x)) ∧ Indep k i (range fun a => algebraMap _ E (f a))

namespace IsAdjoinable
variable {A B : Type} [CommRing A] [CommRing B] {c : k →+* A} {d : k →+* B}

variable (k R) in
theorem self : IsAdjoinable k R k (.id k) :=
  ⟨R, _, .id R, (algebraMap k R).codRestrict (lying R ∅) fun c => Lies.of_fixed (RamanujanBound.smul_algebraMap · c), RingHom.injective _, fun _ => rfl, .self k _⟩

theorem of_injective (h : IsAdjoinable k R A c) (σ : B →+* A) (j : Injective σ) (e : ∀ x, σ (d x) = c x) : IsAdjoinable k R B d :=
  let ⟨E, _, i, f, inj, q, n⟩ := h
  ⟨E, _, i, f.comp σ, inj.comp j, by simp [e, q], n.mono (range_subset_iff.2 fun _ => ⟨_, rfl⟩)⟩

theorem laurent (h : IsAdjoinable k R A c) : IsAdjoinable k R (LaurentSeries A) (HahnSeries.C.comp c) := by
  obtain ⟨E, _, i, f, inj, q, n⟩ := h
  refine ⟨Ser E, _, Ser.C.comp i, Ser.ofScalar.comp (Formal.map f), Ser.ofScalar.injective.comp fun P Q e => ?_, fun x => ?_,
    n.ser.mono (range_subset_iff.2 fun P => by simp [Ser.algebraMap_ofScalar])⟩
  · ext n; exact inj (by simpa using congrArg (·.coeff n) e)
  · refine Ser.ext (by simp) (by simp) fun n => ?_
    by_cases z : n = 0 <;> simp [Ser.algebraMap_ofScalar, z, q]

theorem polynomial (h : IsAdjoinable k R A c) : IsAdjoinable k R (Polynomial A) (Polynomial.C.comp c) :=
  h.laurent.of_injective ((HahnSeries.ofPowerSeries ℤ A).comp Polynomial.coeToPowerSeries.ringHom)
    (HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective A)) (by simp)

variable (k R) in
theorem mvPolynomial (σ : Type) [Finite σ] : IsAdjoinable k R (MvPolynomial σ k) MvPolynomial.C := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e h => exact h.of_injective (MvPolynomial.rename e.symm).toRingHom (MvPolynomial.rename_injective _ e.symm.injective) (by simp)
  | h_empty => exact (self k R).of_injective (MvPolynomial.isEmptyAlgEquiv k PEmpty).toRingHom (AlgEquiv.injective _) (MvPolynomial.isEmptyAlgEquiv k PEmpty).commutes
  | h_option h => exact h.polynomial.of_injective (MvPolynomial.optionEquivLeft k _).toRingHom (AlgEquiv.injective _) (by simp)

theorem fraction [Algebra A K] [IsFractionRing A K] (h : IsAdjoinable k R A c) (e : ∀ x, algebraMap A K (c x) = algebraMap k K x) :
    IsAdjoinable k R K (algebraMap k K) := by
  obtain ⟨E, _, i, f, inj, q, n⟩ := h
  refine ⟨E, _, i, IsFractionRing.lift inj, RingHom.injective _, by simp [← e, q], fun ι _ v m z => ?_⟩
  choose w hw using m
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) w
  choose p hp using hb
  have u : IsUnit (algebraMap _ E (f b)) := by
    simpa using ((IsLocalization.map_units K b).map (IsFractionRing.lift (K := K) inj)).map (algebraMap _ E)
  obtain ⟨c, z, l⟩ := n (fun a => algebraMap _ E (f b) * v a)
    (fun a => ⟨p a, by simpa [Algebra.smul_def, hw] using congr(algebraMap _ E (IsFractionRing.lift inj $(hp a)))⟩)
    fun h => z (funext fun a => u.mul_right_eq_zero.1 (congrFun h a))
  exact ⟨c, z, fun r => (l r).trans (by simp [mul_assoc, ← Finset.mul_sum, rank_unit_mul u])⟩

theorem nonempty (h : IsAdjoinable k R K (algebraMap k K)) : Nonempty (RatExt k K R) := by
  obtain ⟨E, _, i, f, -, q, n⟩ := h
  obtain ⟨R', _, i, t, j, g, rfl, e⟩ := exists_adjoin i f
  let t' : K →+* Scalar R' := ⟨⟨⟨t, j.scalar.injective (by simp [e])⟩, fun _ _ => j.scalar.injective (by simp [e])⟩,
    j.scalar.injective (by simp [e]), fun _ _ => j.scalar.injective (by simp [e])⟩
  let _ := algebraAlong k i
  let _ := algebraOfScalar t'
  have e' (a : K) : j (algebraMap K R' a) = algebraMap _ E (f a) := by rw [← e]; rfl
  have : IsScalarTower k K R' := .of_algebraMap_eq fun c => j.injective ((e' _).trans (q c)).symm
  exact ⟨⟨i, fun _ => rfl⟩, .of_map j (n.mono (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (e' a).symm⟩)), g⟩

end IsAdjoinable

variable (k K R) in
theorem nonempty_ratExt (σ : Type) [Finite σ] [Algebra (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K] :
    Nonempty (RatExt k K R) := ((IsAdjoinable.mvPolynomial k R σ).fraction fun _ => (IsScalarTower.algebraMap_apply k (MvPolynomial σ k) K _).symm).nonempty

variable (R) in
theorem nonempty_ratExt_of_laurent (σ : K →+* LaurentSeries k) (e : ∀ c, σ (algebraMap k K c) = HahnSeries.C c) : Nonempty (RatExt k K R) :=
  ((IsAdjoinable.self k R).laurent.of_injective σ σ.injective e).nonempty

end GaussianCohomology
