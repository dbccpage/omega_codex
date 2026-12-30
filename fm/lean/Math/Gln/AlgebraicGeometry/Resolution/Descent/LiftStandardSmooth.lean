import Mathlib

open scoped TensorProduct

namespace Hironaka
namespace LiftStandardSmooth

universe u

section Data

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

noncomputable def liftRelation (j : σ) : MvPolynomial ι S :=
  Function.surjInv (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

theorem map_liftRelation (j : σ) :
    MvPolynomial.map (algebraMap S R) (liftRelation hsurj P j) = P.relation j :=
  Function.surjInv_eq (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

abbrev LiftQuot : Type u :=
  MvPolynomial ι S ⧸ Ideal.span (Set.range (liftRelation hsurj P))

private theorem liftQuot_aeval_surjective :
    Function.Surjective
      ⇑(MvPolynomial.aeval (fun i : ι =>
          Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] LiftQuot hsurj P) := by
  have hEq : (MvPolynomial.aeval (fun i : ι =>
      Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] LiftQuot hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftRelation hsurj P))) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  have h : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (fun i : ι =>
        Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] LiftQuot hsurj P) q =
      Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) q := by
    intro q
    rw [hEq]
    rfl
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, h q⟩

noncomputable def liftGenerators : Algebra.Generators S (LiftQuot hsurj P) ι where
  val i := Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) (MvPolynomial.X i)
  σ' := Function.surjInv (liftQuot_aeval_surjective hsurj P)
  aeval_val_σ' := Function.surjInv_eq (liftQuot_aeval_surjective hsurj P)

private theorem liftPresentation_span_eq_ker :
    Ideal.span (Set.range (liftRelation hsurj P)) = (liftGenerators hsurj P).ker := by
  have hval : (liftGenerators hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P)))
        (MvPolynomial.X i) := rfl
  have h : (MvPolynomial.aeval (liftGenerators hsurj P).val :
        MvPolynomial ι S →ₐ[S] LiftQuot hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftRelation hsurj P))) :=
    MvPolynomial.algHom_ext fun i => by
      simp [hval]
  have hq : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (liftGenerators hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) q :=
    fun q => DFunLike.congr_fun h q
  refine Ideal.ext fun q => ?_
  have hmem : q ∈ (liftGenerators hsurj P).ker ↔
      (MvPolynomial.aeval (liftGenerators hsurj P).val) q = 0 := Iff.rfl
  rw [hmem, hq q, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def liftPresentation : Algebra.Presentation S (LiftQuot hsurj P) ι σ where
  toGenerators := liftGenerators hsurj P
  relation := liftRelation hsurj P
  span_range_relation_eq_ker := liftPresentation_span_eq_ker hsurj P

noncomputable def liftPreSubmersive :
    Algebra.PreSubmersivePresentation S (LiftQuot hsurj P) ι σ where
  toPresentation := liftPresentation hsurj P
  map := P.map
  map_inj := P.map_inj

@[simp] theorem liftPreSubmersive_relation (j : σ) :
    (liftPreSubmersive hsurj P).relation j = liftRelation hsurj P j := rfl

@[simp] theorem liftPreSubmersive_map :
    (liftPreSubmersive hsurj P).map = P.map := rfl

abbrev LiftAlgebra : Type u := Localization.Away (liftPreSubmersive hsurj P).jacobian

private theorem liftSubmersive_jacobian_isUnit :
    IsUnit (Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := LiftAlgebra hsurj P)
        (liftPreSubmersive hsurj P).jacobian) (liftPreSubmersive hsurj P)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (IsLocalization.Away.algebraMap_isUnit (S := LiftAlgebra hsurj P)
      (liftPreSubmersive hsurj P).jacobian).mul
    (Algebra.SubmersivePresentation.localizationAway (S := LiftAlgebra hsurj P)
      (liftPreSubmersive hsurj P).jacobian).jacobian_isUnit

noncomputable def liftSubmersive :
    Algebra.SubmersivePresentation S (LiftAlgebra hsurj P) (Unit ⊕ ι) (Unit ⊕ σ) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := LiftAlgebra hsurj P)
        (liftPreSubmersive hsurj P).jacobian) (liftPreSubmersive hsurj P)
  jacobian_isUnit := liftSubmersive_jacobian_isUnit hsurj P

theorem isStandardSmooth_liftAlgebra [Finite ι] :
    Algebra.IsStandardSmooth S (LiftAlgebra hsurj P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance, ⟨liftSubmersive hsurj P⟩⟩

noncomputable def toBaseChange :
    MvPolynomial ι R →ₐ[R] R ⊗[S] LiftAlgebra hsurj P :=
  MvPolynomial.aeval fun i : ι =>
    (1 : R) ⊗ₜ[S] (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P)
      (Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) (MvPolynomial.X i)))

private theorem toBaseChange_map (f : MvPolynomial ι S) :
    toBaseChange hsurj P (MvPolynomial.map (algebraMap S R) f) =
      (1 : R) ⊗ₜ[S] (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P)
        (Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) f)) := by
  induction f using MvPolynomial.induction_on
  next a =>
    have hI : Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P)))
        (MvPolynomial.C a) = algebraMap S (LiftQuot hsurj P) a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftRelation hsurj P)))).commutes a
    have hL : toBaseChange hsurj P (MvPolynomial.map (algebraMap S R) (MvPolynomial.C a))
        = algebraMap S (R ⊗[S] LiftAlgebra hsurj P) a := by
      rw [MvPolynomial.map_C]
      simp only [toBaseChange, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply S R (R ⊗[S] LiftAlgebra hsurj P) a]
    rw [hL, hI, ← IsScalarTower.algebraMap_apply S (LiftQuot hsurj P) (LiftAlgebra hsurj P) a,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  next p q hp hq =>
    simp [hp, hq, TensorProduct.tmul_add]
  next p i hp =>
    have hX : toBaseChange hsurj P (MvPolynomial.X i)
        = (1 : R) ⊗ₜ[S] (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P)
            (Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P)))
              (MvPolynomial.X i))) := by
      simp [toBaseChange]
    simp [hp, hX, Algebra.TensorProduct.tmul_mul_tmul]

private theorem toBaseChange_relation_eq_zero (j : σ) :
    toBaseChange hsurj P (P.relation j) = 0 := by
  have hz : Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P)))
      (liftRelation hsurj P j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h := toBaseChange_map hsurj P (liftRelation hsurj P j)
  rw [map_liftRelation hsurj P j, hz] at h
  simpa using h

private theorem toBaseChange_eq_zero_of_aeval_eq_zero (q : MvPolynomial ι R)
    (hq : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q = 0) :
    toBaseChange hsurj P q = 0 := by
  have hmem : q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (toBaseChange hsurj P : MvPolynomial ι R →+* R ⊗[S] LiftAlgebra hsurj P) := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom]
    exact toBaseChange_relation_eq_zero hsurj P j
  simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hsub hmem

private theorem fromB_map_one :
    toBaseChange hsurj P (P.σ' 1) = 1 := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (1 : B) - 1) = 0 := by
    rw [map_sub, map_one, P.aeval_val_σ' 1, sub_self]
  have hA : P.σ' (1 : B) - 1 ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (toBaseChange hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact toBaseChange_relation_eq_zero hsurj P j
  have h0 : toBaseChange hsurj P (P.σ' (1 : B) - 1) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_one] at h0
  linear_combination h0

private theorem fromB_map_mul (x y : B) :
    toBaseChange hsurj P (P.σ' (x * y)) =
      toBaseChange hsurj P (P.σ' x) * toBaseChange hsurj P (P.σ' y) := by
  have hker : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' (x * y) - P.σ' x * P.σ' y) = 0 := by
    simp [P.aeval_val_σ']
  have h := toBaseChange_eq_zero_of_aeval_eq_zero hsurj P _ hker
  rw [map_sub, map_mul] at h
  linear_combination h

private theorem fromB_map_zero :
    toBaseChange hsurj P (P.σ' 0) = 0 := by
  have hrel : ∀ j : σ, toBaseChange hsurj P (P.relation j) = 0 := by
    intro j
    have hq : Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P)))
        (liftRelation hsurj P j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [← map_liftRelation hsurj P j, toBaseChange_map]
    simp [hq]
  have h0 : (MvPolynomial.aeval P.val) (P.σ' (0 : B)) = 0 := P.aeval_val_σ' 0
  have hmem : P.σ' (0 : B) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h0
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (toBaseChange hsurj P).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr (hrel j))
  exact RingHom.mem_ker.mp (hsub hmem)

private theorem fromB_map_add (x y : B) :
    toBaseChange hsurj P (P.σ' (x + y)) =
      toBaseChange hsurj P (P.σ' x) + toBaseChange hsurj P (P.σ' y) := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 := by
    rw [map_sub, map_add, P.aeval_val_σ' (x + y), P.aeval_val_σ' x, P.aeval_val_σ' y, sub_self]
  have hA : P.σ' (x + y) - (P.σ' x + P.σ' y) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (toBaseChange hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact toBaseChange_relation_eq_zero hsurj P j
  have h0 : toBaseChange hsurj P (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_add] at h0
  linear_combination h0

private theorem fromB_commutes (r : R) :
    toBaseChange hsurj P (P.σ' (algebraMap R B r)) =
      algebraMap R (R ⊗[S] LiftAlgebra hsurj P) r := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 := by
    rw [map_sub, P.aeval_val_σ' (algebraMap R B r), MvPolynomial.aeval_C, sub_self]
  have hA : P.σ' (algebraMap R B r) - MvPolynomial.C r ∈
      Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (toBaseChange hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact toBaseChange_relation_eq_zero hsurj P j
  have h0 : toBaseChange hsurj P (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  have hC : toBaseChange hsurj P (MvPolynomial.C r) =
      algebraMap R (R ⊗[S] LiftAlgebra hsurj P) r := by
    have hcom := (toBaseChange hsurj P).commutes r
    rwa [MvPolynomial.algebraMap_eq] at hcom
  rw [map_sub, hC] at h0
  linear_combination h0

noncomputable def fromB : B →ₐ[R] R ⊗[S] LiftAlgebra hsurj P where
  toFun b := toBaseChange hsurj P (P.σ' b)
  map_one' := fromB_map_one hsurj P
  map_mul' := fromB_map_mul hsurj P
  map_zero' := fromB_map_zero hsurj P
  map_add' := fromB_map_add hsurj P
  commutes' := fromB_commutes hsurj P

theorem fromB_aeval (q : MvPolynomial ι R) :
    fromB hsurj P (MvPolynomial.aeval P.val q) = toBaseChange hsurj P q := by
  have hker : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q) - q) = 0 := by
    rw [map_sub, P.aeval_val_σ', sub_self]
  have h := toBaseChange_eq_zero_of_aeval_eq_zero hsurj P _ hker
  rw [map_sub] at h
  have hf : fromB hsurj P ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)
      = toBaseChange hsurj P
          (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)) := rfl
  rw [hf]
  linear_combination h

section Tower

variable [Algebra S B] [IsScalarTower S R B]

theorem aeval_eq_zero_of_mem_span_liftRelation (q : MvPolynomial ι S)
    (hq : q ∈ Ideal.span (Set.range (liftRelation hsurj P))) :
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q = 0 := by
  have hsub : Ideal.span (Set.range (liftRelation hsurj P)) ≤
      RingHom.ker (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val] at hmem
    have h0 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) (P.relation j) = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmem
    have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
        (MvPolynomial.map (algebraMap S R) (liftRelation hsurj P j)) =
          (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) (liftRelation hsurj P j) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [map_liftRelation hsurj P j] at h1
    have h2 : (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
        (liftRelation hsurj P j) = 0 := by
      rw [← h1]
      exact h0
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h2
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hsub hq

noncomputable def liftQuotChart : LiftQuot hsurj P →ₐ[S] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (liftRelation hsurj P)))
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
    (aeval_eq_zero_of_mem_span_liftRelation hsurj P)

@[simp] theorem liftQuotChart_mk (q : MvPolynomial ι S) :
    liftQuotChart hsurj P
        (Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) q) =
      (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q := rfl

private theorem isUnit_liftQuotChart_jacobian :
    IsUnit ((liftQuotChart hsurj P).toRingHom (liftPreSubmersive hsurj P).jacobian) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hval : (liftPreSubmersive hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P)))
        (MvPolynomial.X i) := rfl
  have hmk : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (liftPreSubmersive hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) q := by
    have h : (MvPolynomial.aeval (liftPreSubmersive hsurj P).val :
          MvPolynomial ι S →ₐ[S] LiftQuot hsurj P) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftRelation hsurj P))) :=
      MvPolynomial.algHom_ext fun i => by simp [hval]
    exact fun q => DFunLike.congr_fun h q
  have hmat : ∀ a b : σ,
      MvPolynomial.map (algebraMap S R) ((liftPreSubmersive hsurj P).jacobiMatrix a b)
        = P.jacobiMatrix a b := by
    intro a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, liftPreSubmersive_map,
      liftPreSubmersive_relation, ← MvPolynomial.pderiv_map, map_liftRelation]
  have h1 : (liftPreSubmersive hsurj P).jacobiMatrix.map
      (MvPolynomial.map (algebraMap S R)) = P.jacobiMatrix := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact hmat a b
  have hdet : MvPolynomial.map (algebraMap S R)
      ((liftPreSubmersive hsurj P).jacobiMatrix.det) = P.jacobiMatrix.det := by
    calc MvPolynomial.map (algebraMap S R) ((liftPreSubmersive hsurj P).jacobiMatrix.det)
        = ((liftPreSubmersive hsurj P).jacobiMatrix.map
            (MvPolynomial.map (algebraMap S R))).det := RingHom.map_det ..
      _ = P.jacobiMatrix.det := by rw [h1]
  have hjS : (liftPreSubmersive hsurj P).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P)))
        ((liftPreSubmersive hsurj P).jacobiMatrix.det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact hmk _
  have hjR : P.jacobian =
      (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) P.jacobiMatrix.det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply]
  have h2 : IsUnit (liftQuotChart hsurj P ((liftPreSubmersive hsurj P).jacobian)) := by
    have hkey : liftQuotChart hsurj P ((liftPreSubmersive hsurj P).jacobian) = P.jacobian := by
      rw [hjS, liftQuotChart_mk, hjR, ← hdet]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [← IsScalarTower.algebraMap_eq S R B]
    rw [hkey]
    exact P.jacobian_isUnit
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h2

private theorem liftChart_commutes' (s : S) :
    ((IsLocalization.Away.lift (liftPreSubmersive hsurj P).jacobian
        (isUnit_liftQuotChart_jacobian hsurj P) : LiftAlgebra hsurj P →+* B))
      (algebraMap S (LiftAlgebra hsurj P) s) = algebraMap S B s := by
  have h : ∀ x : LiftQuot hsurj P,
      ((IsLocalization.Away.lift (liftPreSubmersive hsurj P).jacobian
          (isUnit_liftQuotChart_jacobian hsurj P) : LiftAlgebra hsurj P →+* B))
        (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P) x) =
        (liftQuotChart hsurj P).toRingHom x := by
    intro x
    exact IsLocalization.lift_eq ..
  rw [IsScalarTower.algebraMap_apply S (LiftQuot hsurj P) (LiftAlgebra hsurj P) s, h]
  exact (liftQuotChart hsurj P).commutes s

noncomputable def liftChart : LiftAlgebra hsurj P →ₐ[S] B :=
  { (IsLocalization.Away.lift (liftPreSubmersive hsurj P).jacobian
      (isUnit_liftQuotChart_jacobian hsurj P) : LiftAlgebra hsurj P →+* B) with
    commutes' := liftChart_commutes' hsurj P }

theorem liftChart_algebraMap (x : LiftQuot hsurj P) :
    liftChart hsurj P (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P) x) =
      liftQuotChart hsurj P x := by
  have h : liftChart hsurj P (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P) x) =
      (IsLocalization.Away.lift (liftPreSubmersive hsurj P).jacobian
        (isUnit_liftQuotChart_jacobian hsurj P) : LiftAlgebra hsurj P →+* B)
        (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P) x) := rfl
  rw [h]
  simp only [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem liftChart_surjective : Function.Surjective (liftChart hsurj P) := by
  intro b
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (algebraMap S R) hsurj (P.σ' b)
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P)
    (Ideal.Quotient.mk (Ideal.span (Set.range (liftRelation hsurj P))) p), ?_⟩
  rw [liftChart_algebraMap, liftQuotChart_mk, ← h1, hp]
  exact P.aeval_val_σ' b

noncomputable def baseChangeHom : (R ⊗[S] LiftAlgebra hsurj P) →ₐ[R] B :=
  Algebra.TensorProduct.lift (Algebra.ofId R B) (liftChart hsurj P)
    (fun _ _ => Commute.all _ _)

private theorem fromB_liftQuotChart (q : LiftQuot hsurj P) :
    fromB hsurj P (liftQuotChart hsurj P q) =
      (1 : R) ⊗ₜ[S] (algebraMap (LiftQuot hsurj P) (LiftAlgebra hsurj P) q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [liftQuotChart_mk, ← h1, fromB_aeval]
  exact toBaseChange_map hsurj P p

private theorem fromB_liftChart (x : LiftAlgebra hsurj P) :
    fromB hsurj P (liftChart hsurj P x) = (1 : R) ⊗ₜ[S] x := by
  have key : (fromB hsurj P).toRingHom.comp (liftChart hsurj P).toRingHom =
      (Algebra.TensorProduct.includeRight :
        LiftAlgebra hsurj P →ₐ[S] R ⊗[S] LiftAlgebra hsurj P).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (liftPreSubmersive hsurj P).jacobian) ?_
    refine RingHom.ext fun q => ?_
    have h := fromB_liftQuotChart hsurj P q
    rw [← liftChart_algebraMap hsurj P q] at h
    exact h
  exact DFunLike.congr_fun key x

theorem baseChangeHom_bijective : Function.Bijective (baseChangeHom hsurj P) := by
  constructor
  · have hleft : Function.LeftInverse (fromB hsurj P) (baseChangeHom hsurj P) := by
      intro t
      refine TensorProduct.inductionOn t ?_ ?_
      · intro r x
        have h1 : baseChangeHom hsurj P (r ⊗ₜ[S] x)
            = algebraMap R B r * liftChart hsurj P x := by
          simp only [baseChangeHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        have h2 : fromB hsurj P (algebraMap R B r)
            = r ⊗ₜ[S] (1 : LiftAlgebra hsurj P) := (fromB hsurj P).commutes r
        rw [h1, map_mul, h2, fromB_liftChart,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro a b ha hb
        rw [map_add, map_add, ha, hb]
    exact hleft.injective
  · intro b
    obtain ⟨x, hx⟩ := liftChart_surjective hsurj P b
    refine ⟨(1 : R) ⊗ₜ[S] x, ?_⟩
    rw [← hx]
    simp only [baseChangeHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

noncomputable def baseChangeEquiv : (R ⊗[S] LiftAlgebra hsurj P) ≃ₐ[R] B :=
  AlgEquiv.ofBijective (baseChangeHom hsurj P) (baseChangeHom_bijective hsurj P)

theorem baseChangeEquiv_one_tmul (b' : LiftAlgebra hsurj P) :
    baseChangeEquiv hsurj P (1 ⊗ₜ[S] b') = liftChart hsurj P b' := by
  have h : baseChangeEquiv hsurj P (1 ⊗ₜ[S] b')
      = (Algebra.ofId R B) (1 : R) * liftChart hsurj P b' := rfl
  rw [h, map_one, one_mul]

end Tower

end Data

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem exists_lift_of_isStandardSmooth [Algebra.IsStandardSmooth R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmooth S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Finite ι := hσ
  have : Finite σ := hι
  exact ⟨LiftAlgebra hsurj P, inferInstance, inferInstance, liftChart hsurj P,
    isStandardSmooth_liftAlgebra hsurj P, liftChart_surjective hsurj P,
    baseChangeEquiv hsurj P, baseChangeEquiv_one_tmul hsurj P⟩

end Statement

end LiftStandardSmooth
end Hironaka
