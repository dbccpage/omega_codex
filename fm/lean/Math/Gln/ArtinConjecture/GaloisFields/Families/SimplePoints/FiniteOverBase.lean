import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.FinitenessAndEtale
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.EigenvalueRelations
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
set_option autoImplicit false
open Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63fin
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem familyBase_isNoetherianRing (b : Bse D c) : IsNoetherianRing b.A := by
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  rcases b.kind with ⟨e, -⟩ | ⟨b', e, -⟩
  · obtain ⟨_, _, _⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
    exact isNoetherianRing_of_ringEquiv (WeightDiamondIwasawaAlgebra D c) e.symm
  · obtain ⟨_, _, _⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete b'.c'
    exact isNoetherianRing_of_ringEquiv (WeightIwasawaAlgebra D b'.c') e.symm

def sM {rk rk' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    Matrix (Fin b) (Fin a) (bS D c) := Matrix.of fun i j => show ∀ n, LevelWeightDiamondAlgebra D c n from fun n =>
  if h : i.val < rk' n ∧ j.val < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem pad_eq {rk rk' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    ArtinGaloisProofs.f6_61.paddedMatrixFamily a b M = (sM a b M).map (levelwiseAlgebraMap D c) := by
  ext i j
  refine funext fun n => ?_
  show ArtinGaloisProofs.f6_61.ext _ a b (M n) i j = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (dite _ _ _)
  simp only [ArtinGaloisProofs.f6_61.ext, Matrix.of_apply]
  split_ifs <;> simp

variable (C : Cx D c H)

theorem fin_X (R : ℕ → ℕ) (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) (b : Bse D c) :
    Module.Finite b.A (b.X C) := by
  have := familyBase_isNoetherianRing b
  let op : bT D c → Matrix (Fin (R D.β)) (Fin (R D.β)) b.A :=
    fun t => (sM (R D.β) (R D.β) fun n => C.opT n (t.at n) D.β).map b.s
  let ι : (bT D c →₀ b.A) →ₗ[b.A] b.X C :=
    Finsupp.linearCombination b.A fun t => Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl t)
  let j : (bT D c →₀ b.A) →ₗ[b.A] Matrix (Fin (R D.β)) (Fin (R D.β)) b.A := Finsupp.linearCombination b.A op
  have hs : Function.Surjective ι := by
    intro q
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction q using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a t =>
      refine ⟨Finsupp.single t a, ?_⟩
      simp only [ι, Finsupp.linearCombination_single]
      rw [← Ideal.Quotient.mkₐ_eq_mk b.A, ← map_smul]
      simp [Bse.incl, TensorProduct.smul_tmul']
    | add u v hu hv =>
      obtain ⟨u', hu⟩ := hu; obtain ⟨v', hv⟩ := hv
      exact ⟨u' + v', by rw [map_add, hu, hv, map_add]⟩
  have hker : LinearMap.ker j ≤ LinearMap.ker ι := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simp only [j, ι, Finsupp.linearCombination_apply, Finsupp.sum] at hv ⊢
    rw [show (∑ t ∈ v.support, v t • Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl t)) =
      Ideal.Quotient.mk (b.OccurringPointsIdeal C) (∑ t ∈ v.support, v t • b.incl t) by
      simp only [map_sum, ← Ideal.Quotient.mkₐ_eq_mk b.A, map_smul]]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Submodule.mem_sInf.2 ?_
    rintro _ ⟨L, _, y, rfl, hy⟩
    let g : b.A →+* L := y.comp Algebra.TensorProduct.includeLeftRingHom
    have hg : ∀ s, (y.comp b.incl) (levelwiseAlgebraMap D c s) = g (b.s s) := by
      intro s
      refine congrArg y ?_
      show (1 : b.A) ⊗ₜ[bS D c] (algebraMap (bS D c) (bT D c) s) = algebraMap (bS D c) b.A s ⊗ₜ[bS D c] (1 : bT D c)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [RingHom.mem_ker, map_sum]
    have e := occurring_point_relation_of_operator_relation C R hR hb D.β (y.comp b.incl) hy v.support (fun t => g (v t)) id ?_
    · refine (Finset.sum_congr rfl fun t _ => ?_).trans e
      show y (v t • b.incl t) = g (v t) * y (b.incl t)
      rw [Algebra.smul_def, map_mul]; rfl
    · ext p q
      have := congrArg g (congrFun (congrFun hv p) q)
      simp only [Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.zero_apply, map_zero] at this ⊢
      refine (Finset.sum_congr rfl fun t _ => ?_).trans this
      rw [pad_eq]
      simp only [Matrix.map_apply, op, hg, id]
  have h1 : Module.Finite b.A (LinearMap.range j) := inferInstance
  have h2 : Module.Finite b.A ((bT D c →₀ b.A) ⧸ LinearMap.ker j) := Module.Finite.equiv j.quotKerEquivRange.symm
  exact Module.Finite.of_surjective (Submodule.liftQ _ ι hker) fun q =>
    let ⟨v, hv⟩ := hs q
    ⟨Submodule.Quotient.mk v, hv⟩

end ArtinGaloisProofs.f6_63fin

theorem ArtinGalois.Fam.heckeSupportFiniteOverBase_holds : ArtinGalois.Fam.HeckeSupportFiniteOverBase := by
  intro B D c H C hC b
  obtain ⟨R, hR⟩ := hC.rankBounded
  obtain ⟨m, hm⟩ := C.bnd
  refine ArtinGaloisProofs.f6_63fin.fin_X C (fun j => if j ≤ m then R j else 0) ?_ ⟨m, fun j hj => if_neg (by omega)⟩ b
  intro n j
  split_ifs with hj
  · exact hR n j
  · exact (hm n j (by omega)).le
