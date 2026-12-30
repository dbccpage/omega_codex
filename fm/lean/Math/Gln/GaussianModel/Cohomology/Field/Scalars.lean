import Gln.GaussianModel.Cohomology.Field.Defs
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
noncomputable section
namespace GaussianCohomology
open Filter GaussianFoundations.Laurent
variable (k K R : Type) [Field k] [Field K] [Algebra k K] [OpField R] [Algebra k R]

theorem Fields.nonempty_algHom (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] : Nonempty (A →ₐ[k] R) := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let b := Module.finBasis k (A ⧸ m)
  have := b.index_nonempty
  obtain ⟨E, e, o, -⟩ := exists_matrix_units R (Fin (Module.finrank k (A ⧸ m)))
  refine ⟨.comp (.ofLinearMap (∑ i, ∑ j, (Matrix.entryLinearMap k k i j).smulRight (E i j)) (by simpa [Matrix.one_apply]) fun M N => ?_)
    ((Algebra.leftMulMatrix b).comp (Ideal.Quotient.mkₐ k m))⟩
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Matrix.entryLinearMap_apply, Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (by simp [Finset.mul_sum, e, smul_smul, mul_comm])

variable {K} in
theorem Fields.exists_local_hom (s : Finset K) :
    ∃ f : K → R, (∀ c, f (algebraMap k K c) = algebraMap k R c) ∧ ∀ a ∈ s, ∀ b ∈ s, f (a + b) = f a + f b ∧ f (a * b) = f a * f b := by
  have := Algebra.FiniteType.adjoin_of_finite (R := k) s.finite_toSet
  obtain ⟨φ⟩ := nonempty_algHom k R (Algebra.adjoin k (s : Set K))
  have e := Subtype.val_injective.extend_apply φ 0
  refine ⟨_, fun c => (e (algebraMap k _ c)).trans (φ.commutes c), fun a m b n => ?_⟩
  lift a to Algebra.adjoin k (s : Set K) using Algebra.subset_adjoin m
  lift b to Algebra.adjoin k (s : Set K) using Algebra.subset_adjoin n
  rw [e a, e b]; exact ⟨(e (a + b)).trans (map_add ..), (e (a * b)).trans (map_mul ..)⟩

theorem exists_scalars : ∃ (R' : Type) (_ : OpField R') (_ : Algebra K R') (_ : Algebra k R') (_ : IsScalarTower k K R'), Nonempty (R →ₒ[k] R') := by
  classical
  choose f one e using Fields.exists_local_hom k (K := K) R
  obtain ⟨m, d⟩ := RamanujanBound.exists_copies R k Bool
  let _ : MulAction GaussianFoundations.Laurent.Sym K := { smul _ a := a, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have fix (g : GaussianFoundations.Laurent.Sym) (a : K) : g • a = a := rfl
  replace e (a b) := (eventually_ge_atTop {a, b}).mono fun s l => e s a (l (by simp)) b (l (by simp))
  obtain ⟨R', _, j, A, s, -, rel⟩ := RamanujanBound.Registers.exists_field (R := R) (G := K) (l := atTop) (N := fun _ : Finset K => lin R)
    { supp _ := ∅, supp_smul := by simp, smul_eq _ := rfl, ρ _ := (toOp R).toRingHom.comp (m false).toRingHom, op s a := toOp R (m true (f s a))
      commute_ρ x a := .of_forall fun s => (d Bool.false_ne_true x _).commute.map (toOp R)
      commute {a b} _ := ((e a b).and (e b a)).mono fun s h => (Commute.map (h.1.2.symm.trans (mul_comm a b ▸ h.2.2)) _).map _
      Test _ _ := False, test_smul _ _ _ := id, exists_prev := nofun
      indep {s} t _ ε p := .of_forall fun _ => by cases s; simpa using p.le; exact (t _ (.head _)).elim }
  have base (c) : A (algebraMap k K c) = j (algebraMap k R c) := by
    simpa using rel (.of (.inr (algebraMap k K c))) (.of (.inl (algebraMap k R c))) fun _ => .of_forall (by simp [fix, one])
  let σ : K →+* R' := .mk' ⟨⟨A, by simpa using base 1⟩, fun a b => by
      simpa using rel (.of (.inr (a * b))) (.of (.inr a) * .of (.inr b)) fun _ => (e a b).mono fun _ h => by simp [fix, h]⟩ fun a b => by
      simpa using rel (.of (.inr (a + b))) (.of (.inr a) + .of (.inr b)) fun _ => (e a b).mono fun _ h => by simp [fix, h]
  let _ := RamanujanBound.algebraOfFixed σ fun g a => (s g a).symm
  let _ := algebraAlong k j
  exact ⟨R', _, ‹_›, ‹_›, .of_algebraMap_eq fun c => (base c).symm, ⟨j, fun _ => rfl⟩⟩

end GaussianCohomology
