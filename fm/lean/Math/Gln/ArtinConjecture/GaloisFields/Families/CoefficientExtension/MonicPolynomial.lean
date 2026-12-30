import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.NormalisationFinite
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial
open scoped TensorProduct
namespace ArtinGaloisProofs.NormalisationBaseChange
open ArtinGalois.Fam

section gen
variable {B Z R : Type} [CommRing B] [CommRing Z] [IsDomain Z] [Algebra B Z] [CommRing R]

attribute [local instance] FractionRing.liftAlgebra in
theorem part_two [IsDomain B] [IsIntegrallyClosed B] [CharZero B] [Module.Finite B Z] [FaithfulSMul B Z]
    [IsDomain R] [IsIntegrallyClosed R] (φ : B →+* R) (hφ : Function.Injective φ) (hfl : Module.Flat B (Via φ))
    (t : Z) (ht : (minpoly B t).natDegree = Module.finrank B Z) (f : NormalisationBaseChange₂ B Z φ) :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree = (minpoly B t).natDegree ∧ Q.eval₂ (normalisationIncludeRight (Z := Z) φ) f = 0 := by
  classical
  let K := FractionRing B
  let L := FractionRing Z
  let F := FractionRing R
  set P := minpoly B t with hP
  have hI : IsIntegral B t := IsIntegral.of_finite B t
  have hm : P.Monic := minpoly.monic hI
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hI
  haveI : Algebra.IsAlgebraic B Z := Algebra.IsIntegral.isAlgebraic
  haveI : Algebra.IsIntegral B Z := Algebra.IsIntegral.of_finite B Z
  have hr : Module.finrank K L = Module.finrank B Z := IsFractionRing.finrank_eq B K Z L
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [hr, ← ht]; exact hd)
  set x : L := algebraMap Z L t with hx
  have hIx : IsIntegral B x := hI.map (IsScalarTower.toAlgHom B Z L)
  have hmx : minpoly B x = P := minpoly.algebraMap_eq (IsFractionRing.injective Z L) t
  have hKx : minpoly K x = P.map (algebraMap B K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hIx, hmx]
  have htop : Algebra.adjoin K {x} = ⊤ := by
    have h1 : Module.finrank K (IntermediateField.adjoin K {x}) = Module.finrank K L := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x), hKx, hm.natDegree_map, ht, hr]
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)]
    exact Algebra.toSubmodule_eq_top.1 (Submodule.eq_top_of_finrank_eq ((Subalgebra.finrank_toSubmodule _).trans h1))
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective B K)
  have hdK : aeval x (derivative (minpoly K x)) = algebraMap Z L (aeval t (derivative P)) := by
    rw [hKx, derivative_map, aeval_map_algebraMap, hx, aeval_algebraMap_apply]
  have hd0 : aeval x (derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  have hc0 : toV B Z (aeval t (derivative P)) ≠ 0 := fun h => hd0 (by rw [hdK]; exact congrArg Subtype.val h)
  let pb : PowerBasis K L := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral x) htop
  have hg : Function.Injective ((algebraMap R F).comp φ) := (IsFractionRing.injective R F).comp hφ
  let ι : K →+* F := IsFractionRing.lift hg
  set PF : F[X] := P.map ((algebraMap R F).comp φ) with hPF
  have hPFm : PF.Monic := hm.map _
  let E := AdjoinRoot PF
  letI : Algebra K E := ((AdjoinRoot.of PF).comp ι).toAlgebra
  have hcomp : (algebraMap K E).comp (algebraMap B K) = (AdjoinRoot.of PF).comp ((algebraMap R F).comp φ) := by
    ext b
    simp [RingHom.algebraMap_toAlgebra, ι, IsFractionRing.lift_algebraMap]
  have hroot : aeval (AdjoinRoot.root PF) (minpoly K pb.gen) = 0 := by
    rw [PowerBasis.ofAdjoinEqTop_gen, hKx, aeval_def, eval₂_map, hcomp, ← eval₂_map, ← hPF, AdjoinRoot.eval₂_root]
  let ψL : L →ₐ[K] E := pb.lift (AdjoinRoot.root PF) hroot
  have hψx : ψL x = AdjoinRoot.root PF := PowerBasis.lift_gen _ _ _
  have hRE : algebraMap R E = (AdjoinRoot.of PF).comp (algebraMap R F) := by
    ext r
    rw [IsScalarTower.algebraMap_apply R F E, AdjoinRoot.algebraMap_eq]
    rfl
  have hψB : ψL.toRingHom.comp (algebraMap B L) = (algebraMap R E).comp φ := by
    ext b
    rw [hRE]
    show ψL (algebraMap B L b) = _
    rw [IsScalarTower.algebraMap_apply B K L, ψL.commutes]
    exact congrArg (fun h : B →+* E => h b) hcomp
  letI : Algebra B E := ((algebraMap R E).comp φ).toAlgebra
  let f1 : Via (bB B Z) →ₐ[B] E :=
    { (ψL.toRingHom.comp ((integralClosure Z L).val.toRingHom : Via (bB B Z) →+* L)) with
      commutes' := fun b => by
        show ψL (algebraMap Z L (algebraMap B Z b)) = (algebraMap R E).comp φ b
        rw [← IsScalarTower.algebraMap_apply B Z L, ← hψB]
        rfl }
  let g1 : Via φ →ₐ[B] E :=
    { ((algebraMap R E : R →+* E) : Via φ →+* E) with commutes' := fun b => rfl }
  let Ψ : NormalisationBaseChange₂ B Z φ →ₐ[B] E := Algebra.TensorProduct.lift f1 g1 (fun _ _ => Commute.all _ _)
  let ΨR : NormalisationBaseChange₂ B Z φ →+* E := Ψ.toRingHom
  have hΨL : ∀ a : integralClosure Z L, ΨR (normalisationIncludeLeft φ a) = ψL a.1 := by
    intro a
    show Ψ ((show Via (bB B Z) from a) ⊗ₜ[B] (1 : Via φ)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hΨR : ΨR.comp (normalisationIncludeRight (Z := Z) φ) = algebraMap R E := by
    ext r
    show Ψ ((1 : Via (bB B Z)) ⊗ₜ[B] (show Via φ from r)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hΨt : ΨR (normalisationIncludeLeft φ (toV B Z t)) = AdjoinRoot.root PF := by
    rw [hΨL, ← hψx]; rfl
  have hinj : ∀ y : NormalisationBaseChange₂ B Z φ, ΨR y = 0 → y = 0 := by
    intro y hy
    obtain ⟨q, hq, e⟩ := part_one φ t ht y
    have e2 := congrArg ΨR e
    rw [map_mul, hy, mul_zero, Polynomial.hom_eval₂, hΨR, hΨt] at e2
    have e3 : AdjoinRoot.mk PF (q.map (algebraMap R F)) = 0 := by
      rw [← AdjoinRoot.aeval_eq, aeval_map_algebraMap, aeval_def]
      exact e2.symm
    have hq0 : q.map (algebraMap R F) = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.1 e3)
        (lt_of_le_of_lt natDegree_map_le (by rw [hPF, hm.natDegree_map]; exact hq))
    have hq1 : q = 0 := Polynomial.map_injective _ (IsFractionRing.injective R F) (by rw [hq0, Polynomial.map_zero])
    rw [hq1, eval₂_zero] at e
    haveI := hfl
    haveI : IsDomain (Via (bB B Z)) := show IsDomain (integralClosure Z (FractionRing Z)) from inferInstance
    exact (mem_nonZeroDivisors_iff_left.1 (includeLeft_mem_nonZeroDivisors (B := B) (T := Via (bB B Z)) (S := Via φ) _ hc0)) y e
  have hz : ∀ a : integralClosure Z L, IsIntegral R (ψL a.1) := by
    intro a
    obtain ⟨p, hpm, hp⟩ := isIntegral_trans (R := B) _ a.2
    have h3 := Polynomial.hom_eval₂ p (algebraMap B L) ψL.toRingHom a.1
    rw [hp, map_zero, hψB] at h3
    refine ⟨p.map φ, hpm.map φ, ?_⟩
    rw [eval₂_map]
    exact h3.symm
  have hint : ∀ y : NormalisationBaseChange₂ B Z φ, IsIntegral R (ΨR y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact isIntegral_zero
    | tmul z r =>
      rw [tmul_eq φ z r, map_mul]
      refine IsIntegral.mul ?_ ?_
      · rw [hΨL z]
        exact hz z
      · rw [show ΨR (normalisationIncludeRight (Z := Z) φ r) = algebraMap R E r from congrArg (fun h : R →+* E => h r) hΨR]
        exact isIntegral_algebraMap
    | add a b ha hb => rw [map_add]; exact ha.add hb
  let pbE := AdjoinRoot.powerBasis hPFm.ne_zero
  haveI : FiniteDimensional F E := pbE.finite
  have hrk : Module.finrank F E = P.natDegree := by
    rw [pbE.finrank, AdjoinRoot.powerBasis_dim, hPF, hm.natDegree_map]
  obtain ⟨p, hpm, hp⟩ := hint f
  have hμ : minpoly F (ΨR f) ∣ p.map (algebraMap R F) :=
    minpoly.dvd F _ (by rw [aeval_map_algebraMap, aeval_def, hp])
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := R) (K := F) hpm hμ
  have hmon : (minpoly F (ΨR f)).Monic := minpoly.monic (IsIntegral.of_finite F _)
  rw [hmon.leadingCoeff, C_1, mul_one] at hh
  have hhm : h.Monic := monic_of_injective (IsFractionRing.injective R F) (hh ▸ hmon)
  have hdeg : h.natDegree ≤ P.natDegree := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R F), hh, ← hrk]
    exact minpoly.natDegree_le _
  refine ⟨h * X ^ (P.natDegree - h.natDegree), hhm.mul (monic_X_pow _), ?_, ?_⟩
  · rw [hhm.natDegree_mul (monic_X_pow _), natDegree_X_pow]; omega
  · apply hinj
    rw [Polynomial.hom_eval₂, hΨR, eval₂_mul, ← aeval_def, ← aeval_map_algebraMap F, hh, minpoly.aeval, zero_mul]

end gen
end ArtinGaloisProofs.NormalisationBaseChange
