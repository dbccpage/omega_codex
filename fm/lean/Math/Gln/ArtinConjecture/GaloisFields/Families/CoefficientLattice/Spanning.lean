import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.DedekindIndependence
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.BoundedDenominators
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

def G0 (W0 : BasicWeightData D) : Set (TensorPowerDetModel (Ql B.p) D.N W0.m) :=
  {y | y ∈ W0.S ∧ y ∈ Submodule.span ℚ (rationalPureTensors (Ql B.p) D.N W0.m) ∧ y ∈ TensorPowerLattice (Ql B.p) D.N W0.m (Zbp B)}

lemma S_span : Submodule.span (Ql B.p) (G0 W0) = W0.S := by
  refine le_antisymm (Submodule.span_le.2 fun y hy => hy.1) fun y hy => ?_
  have hy' : y ∈ Submodule.span (Ql B.p) ((W0.S : Set (TensorPowerDetModel (Ql B.p) D.N W0.m)) ∩
      Submodule.span ℚ (TensorPowerLattice (Ql B.p) D.N W0.m (algebraMap ℚ (Ql B.p)).range : Set (TensorPowerDetModel (Ql B.p) D.N W0.m))) := by
    rw [← W0.rat]; exact hy
  refine Submodule.span_le.2 (fun z hz => ?_) hy'
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_tensorPowerLattice D.N W0.m z
  have hzr : z ∈ Submodule.span ℚ (rationalPureTensors (Ql B.p) D.N W0.m) :=
    Submodule.span_le.2 (tensorPowerLattice_le (Ql B.p) D.N W0.m) hz.2
  have hpk : ((B.p : Ql B.p) ^ k) • z = ((B.p : ℚ) ^ k) • z := by
    rw [← algebraMap_smul (Ql B.p) ((B.p : ℚ) ^ k) z]
    simp
  have hmem : ((B.p : Ql B.p) ^ k) • z ∈ G0 W0 :=
    ⟨W0.S.smul_mem _ hz.1, by rw [hpk]; exact Submodule.smul_mem _ _ hzr, hk⟩
  have hne : ((B.p : Ql B.p) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
  rw [← inv_smul_smul₀ hne z]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

lemma VS_le_of_tprod_mem (P : Submodule (Ql B.p) (AmbientWeightTensorSpace (WFb W0)))
    (hP : ∀ y : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m, (∀ i, y i ∈ G0 W0) → PiTensorProduct.tprod (Ql B.p) y ∈ P) :
    WeylModuleTensorSpan (WFb W0) ≤ P := by
  haveI := finite_Fac (D := D)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, rfl⟩
  let R' := Submodule.span (Ql B.p) (G0 W0)
  let F : MultilinearMap (Ql B.p) (fun _ : Fac D => R') (AmbientWeightTensorSpace (WFb W0)) :=
    (PiTensorProduct.tprod (Ql B.p) (s := fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m)).compLinearMap (fun _ => R'.subtype)
  have key := commutingProductMultilinear_span F (fun _ => ((↑) : R' → TensorPowerDetModel (Ql B.p) D.N W0.m) ⁻¹' G0 W0)
    (fun _ => Submodule.span_span_coe_preimage) P (fun v hv => hP _ hv)
    (fun i => ⟨f i, (S_span (W0 := W0)).ge (hf i)⟩)
  exact key

def galoisTraceTensor (c : Coef B) (W0 : BasicWeightData D) (y : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m) (a : Ql B.p) : AmbientWeightTensorSpace (WFb W0) :=
  ∑ g : (CoefficientGaloisClosure D c ≃ₐ[c.Ep] CoefficientGaloisClosure D c), (lift c g a) • (PiTensorProduct.tprod (Ql B.p) (fun i => y (act c (lift c g) i)) :
    AmbientWeightTensorSpace (WFb W0))

lemma zz_mem_Vlam {y : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m} (hy : ∀ i, y i ∈ G0 W0) {a : Ql B.p} (ha : a ∈ Zbp B) :
    galoisTraceTensor c W0 y a ∈ WeylModuleLattice (Zbp B) (WFb W0) :=
  Submodule.sum_mem _ fun g _ => zsmul_mem _ (mem_Zbp.2 (by rw [norm_gal]; exact mem_Zbp.1 ha))
    (Submodule.subset_span ⟨fun i => y (act c (lift c g) i),
      fun i => Submodule.subset_span ⟨(hy _).1, (hy _).2.2⟩, rfl⟩)

lemma galoisTraceTensor_invariant {y : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m} (hy : ∀ i, y i ∈ G0 W0) {a : Ql B.p} (ha : a ∈ CoefficientGaloisClosure D c)
    (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)) (hf : IsGalV c W0 s f) :
    f (galoisTraceTensor c W0 y a) = galoisTraceTensor c W0 y a := by
  unfold galoisTraceTensor
  rw [map_sum]
  have step : ∀ g : (CoefficientGaloisClosure D c ≃ₐ[c.Ep] CoefficientGaloisClosure D c),
      f ((lift c g a) • (PiTensorProduct.tprod (Ql B.p) (fun i => y (act c (lift c g) i)) : AmbientWeightTensorSpace (WFb W0))) =
        (lift c (rsM c s * g) a) • (PiTensorProduct.tprod (Ql B.p) (fun i => y (act c (lift c (rsM c s * g)) i)) :
          AmbientWeightTensorSpace (WFb W0)) := by
    intro g
    rw [hf.1, gal_rat hf _ (fun i => (hy _).2.1)]
    have hag : ∀ x ∈ CoefficientGaloisClosure D c, (s * lift c g) x = lift c (rsM c s * g) x := by
      intro x hx
      have e1 := lift_apply c g ⟨x, hx⟩
      have e2 := lift_apply c (rsM c s * g) ⟨x, hx⟩
      rw [AlgEquiv.mul_apply]
      rw [e1, e2, AlgEquiv.mul_apply, restrict_coefficientGaloisClosure_apply]
    congr 1
    · exact hag a ha
    · congr 1
      funext i
      rw [← act_mul, act_congr c hag]
  rw [Finset.sum_congr rfl fun g _ => step g]
  exact Fintype.sum_equiv (Equiv.mulLeft (rsM c s)) _ _ (fun g => rfl)

lemma act_lift_one (c : Coef B) (i : Fac D) : act c (lift (D := D) c 1) i = i :=
  act_fix c (fun x hx => (lift_apply c 1 ⟨x, hx⟩).trans rfl) i

lemma low {y : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m} (hy : ∀ i, y i ∈ G0 W0) :
    (PiTensorProduct.tprod (Ql B.p) y : AmbientWeightTensorSpace (WFb W0)) ∈ Submodule.span (Ql B.p) (DescendedBasicLattice c W0 : Set (AmbientWeightTensorSpace (WFb W0))) := by
  obtain ⟨sM, cM, hd⟩ := dedekind (E := c.Ep) (M := CoefficientGaloisClosure D c)
  obtain ⟨k, hk⟩ := pow_norm_fin (fun a : sM => ((a : CoefficientGaloisClosure D c) : Ql B.p))
  let a' : CoefficientGaloisClosure D c → Ql B.p := fun a => (B.p : Ql B.p) ^ k * (a : Ql B.p)
  have hne : ((B.p : Ql B.p) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
  have hmem : ∀ a ∈ sM, galoisTraceTensor c W0 y (a' a) ∈ DescendedBasicLattice c W0 := fun a ha =>
    Submodule.subset_span ⟨zz_mem_Vlam hy (mem_Zbp.2 (hk ⟨a, ha⟩)),
      galoisTraceTensor_invariant hy (mul_mem (pow_mem (natCast_mem _ _) _) a.2)⟩
  let t : (CoefficientGaloisClosure D c ≃ₐ[c.Ep] CoefficientGaloisClosure D c) → AmbientWeightTensorSpace (WFb W0) := fun g =>
    (PiTensorProduct.tprod (Ql B.p) (fun i => y (act c (lift c g) i)) : AmbientWeightTensorSpace (WFb W0))
  have hcoef : ∀ g : (CoefficientGaloisClosure D c ≃ₐ[c.Ep] CoefficientGaloisClosure D c),
      ∑ a ∈ sM, (cM a : Ql B.p) / (B.p : Ql B.p) ^ k * lift c g (a' a) = if g = 1 then 1 else 0 := by
    intro g
    have e : ∀ a ∈ sM, (cM a : Ql B.p) / (B.p : Ql B.p) ^ k * lift c g (a' a) = ((cM a * g a : CoefficientGaloisClosure D c) : Ql B.p) := by
      intro a _
      simp only [a', map_mul, map_pow, map_natCast, lift_apply]
      rw [IntermediateField.coe_mul]
      field_simp
    have hc : ((∑ x ∈ sM, cM x * g x : CoefficientGaloisClosure D c) : Ql B.p) = ∑ x ∈ sM, ((cM x * g x : CoefficientGaloisClosure D c) : Ql B.p) :=
      map_sum (CoefficientGaloisClosure D c).val _ _
    rw [Finset.sum_congr rfl e, ← hc, hd g]
    split_ifs <;> simp
  have hsum : ∑ a ∈ sM, ((cM a : Ql B.p) / (B.p : Ql B.p) ^ k) • galoisTraceTensor c W0 y (a' a) =
      (PiTensorProduct.tprod (Ql B.p) y : AmbientWeightTensorSpace (WFb W0)) := by
    unfold galoisTraceTensor
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_congr rfl fun g _ => by rw [hcoef g]]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    funext i
    rw [act_lift_one]
  rw [← hsum]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span (hmem a ha))

end ArtinGaloisProofs.CoefficientLatticeFiniteness
