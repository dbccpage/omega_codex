import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.FrobeniusTwist
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section G
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ)
  {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] (ιO : O →+* Qp p) (hE : ∀ o, ιO o ∈ E)
  (hb : ∀ o, ‖ιO o‖ ≤ 1) (n : ℕ) (xinv : BB E k) (hx : coordinateInLevelRing E k ιO hE hb * xinv = 1)
  (hzp : ∀ a : ℤ_[p], ιO (algebraMap (Polynomial ℤ_[p]) O (Polynomial.C a)) = algebraMap ℤ_[p] (Qp p) a)

include hzp in
theorem oC_algebraMap_C (a : ℤ_[p]) :
    toIntegralLevelTensorRing E k ιO hE hb (algebraMap (Polynomial ℤ_[p]) O (Polynomial.C a)) = algebraMap ℤ_[p] (IntegralLevelTensorRing E k) a := by
  have e : oE E ιO hE hb (algebraMap (Polynomial ℤ_[p]) O (Polynomial.C a)) = algebraMap ℤ_[p] (OE E) a :=
    Subtype.ext (by
      change ιO (algebraMap (Polynomial ℤ_[p]) O (Polynomial.C a)) = ((algebraMap ℤ_[p] (OE E) a : OE E) : Qp p)
      rw [hzp]; rfl)
  rw [toIntegralLevelTensorRing, RingHom.comp_apply, e, Algebra.TensorProduct.algebraMap_apply]
  rfl

theorem hA_algebraMap_padicInt (a : ℤ_[p]) : hA E k n (algebraMap ℤ_[p] (Ainf p) a) = ιB E k (algebraMap ℤ_[p] (IntegralLevelTensorRing E k) a) := by
  rw [hA, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ψ_alg, Ideal.Quotient.mk_algebraMap]
  congr 1
  exact (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := ↥(OE E)) (B := AinfTruncation p k)).commutes a

include hzp in
theorem qB_algebraMap_polynomial (r : Polynomial ℤ_[p]) :
    annulusRingToLevelRing E k ιO hE hb n xinv hx (algebraMap (Polynomial ℤ_[p]) (Q p) r) =
      ιB E k (toIntegralLevelTensorRing E k ιO hE hb (algebraMap (Polynomial ℤ_[p]) O r)) := by
  have h : (annulusRingToLevelRing E k ιO hE hb n xinv hx).comp (algebraMap (Polynomial ℤ_[p]) (Q p)) =
      (ιB E k).comp ((toIntegralLevelTensorRing E k ιO hE hb).comp (algebraMap (Polynomial ℤ_[p]) O)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply]
      rw [algebraMap_annulus_eq_aeval, Polynomial.aeval_C, oC_algebraMap_C E k ιO hE hb hzp, IsScalarTower.algebraMap_apply ℤ_[p] (Ainf p) (Q p),
        qB_algebraMap_ainf, hA_algebraMap_padicInt]
    · simp only [RingHom.comp_apply]
      rw [algebraMap_annulus_X, X, map_mul, qB_algebraMap_ainf, qB_Y_eq_Yb, ← uB, uB_mul_Yb]
      rfl
  exact RingHom.congr_fun h r

abbrev algB : Algebra (Polynomial ℤ_[p]) (BB E k) :=
  ((ιB E k).comp ((toIntegralLevelTensorRing E k ιO hE hb).comp (algebraMap (Polynomial ℤ_[p]) O))).toAlgebra

def AnnulusTensorMap : AnnulusTensor p O →+* BB E k :=
  letI := algB E k ιO hE hb
  (Algebra.TensorProduct.lift
    ({ toRingHom := (ιB E k).comp (toIntegralLevelTensorRing E k ιO hE hb), commutes' := fun _ => rfl } : O →ₐ[Polynomial ℤ_[p]] BB E k)
    ({ toRingHom := annulusRingToLevelRing E k ιO hE hb n xinv hx, commutes' := qB_algebraMap_polynomial E k ιO hE hb n xinv hx hzp } :
      Q p →ₐ[Polynomial ℤ_[p]] BB E k)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem GB_tmul_eq_mul (o : O) (q : Q p) :
    AnnulusTensorMap E k ιO hE hb n xinv hx hzp (o ⊗ₜ q) = ιB E k (toIntegralLevelTensorRing E k ιO hE hb o) * annulusRingToLevelRing E k ιO hE hb n xinv hx q := by
  simp [AnnulusTensorMap]

end G
end
end ArtinGaloisProofs.lvl178
