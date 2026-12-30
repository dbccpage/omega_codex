import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamPeriods.Approximation
import Gln.ArtinConjecture.GaloisFields.LocalFields.CyclotomicLayers.EisensteinRelation
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.CompletedMap
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamPeriods.LevelMapsAndLimit
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.BoundedExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def φe : Ainf p ≃+* Ainf p := RingEquiv.ofBijective (φA (p := p)).toRingHom
  ⟨WittVector.map_injective _ (by exact (frobeniusEquiv (Fl p) p).injective),
    WittVector.map_surjective _ (by exact (frobeniusEquiv (Fl p) p).surjective)⟩

def ψn (n : ℕ) : Ainf p →+* Ainf p := ((φe (p := p)).symm : Ainf p →+* Ainf p) ^ n

theorem li : Function.LeftInverse (⇑((φe (p := p)).symm : Ainf p →+* Ainf p)) (⇑(φA (p := p))) :=
  fun a => (φe (p := p)).symm_apply_apply a

theorem ri : Function.RightInverse (⇑((φe (p := p)).symm : Ainf p →+* Ainf p)) (⇑(φA (p := p))) :=
  fun a => (φe (p := p)).apply_symm_apply a

theorem frobeniusInv_iterate_frobenius (n : ℕ) (a : Ainf p) : ψn n ((⇑(φA (p := p)))^[n] a) = a := by
  rw [ψn, RingHom.coe_pow]; exact (li.iterate n) a

theorem iterate_frobenius_frobeniusInv (n : ℕ) (a : Ainf p) : (⇑(φA (p := p)))^[n] (ψn n a) = a := by
  rw [ψn, RingHom.coe_pow]; exact (ri.iterate n) a

theorem iterate_frobenius_injective (n : ℕ) : Function.Injective ((⇑(φA (p := p)))^[n]) :=
  (li.iterate n).injective

theorem ψ_σ (n : ℕ) (g : Γ p) (a : Ainf p) : ψn n (σA g a) = σA g (ψn n a) := by
  refine iterate_frobenius_injective n ?_
  rw [iterate_frobenius_frobeniusInv, ← ArtinGaloisProofs.beta178.iterFrobeniusAinf_apply, ArtinGaloisProofs.beta178.iterFrobeniusAinf_galois, ArtinGaloisProofs.beta178.iterFrobeniusAinf_apply, iterate_frobenius_frobeniusInv]

theorem ψ_alg (n : ℕ) (a : ℤ_[p]) : ψn n (algebraMap ℤ_[p] (Ainf p) a) = algebraMap ℤ_[p] (Ainf p) a := by
  refine iterate_frobenius_injective n ?_
  rw [iterate_frobenius_frobeniusInv]
  exact (Function.iterate_fixed ((φA (p := p)).commutes a) n).symm

theorem ψ_u' (n : ℕ) : ψn n (u p ^ p ^ n) = u p := by
  rw [← ArtinGaloisProofs.beta178.iterFrobeniusAinf_u, ArtinGaloisProofs.beta178.iterFrobeniusAinf_apply, frobeniusInv_iterate_frobenius]

section Lat
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ)

abbrev IntegralLevelTensorRing : Type := ↥(OE E) ⊗[ℤ_[p]] AinfTruncation p k

theorem CC_prop : IsAdicComplete (Ideal.span {(p : IntegralLevelTensorRing E k)}) (IntegralLevelTensorRing E k) ∧ ∀ x : IntegralLevelTensorRing E k, (p : IntegralLevelTensorRing E k) * x = 0 → x = 0 := by
  have := ArtinGaloisProofs.annulusLayerToBdRPlus_of_level_of_limit.Lk_isAdicComplete (p := p) k
  exact PadicHodge.W.isAdicComplete_tensor_and_torsionFree (ArtinGaloisProofs.annulusLayerToBdRPlus_of_level_of_limit.Lk_eq_zero_of_p_mul_eq_zero k)

instance instIsAdicCompleteCC : IsAdicComplete (Ideal.span {(p : IntegralLevelTensorRing E k)}) (IntegralLevelTensorRing E k) := (CC_prop E k).1

abbrev BB : Type := Localization.Away (p : IntegralLevelTensorRing E k)

def ιB : IntegralLevelTensorRing E k →+* BB E k := algebraMap _ _

theorem ιB_inj : Function.Injective (ιB E k) := by
  refine IsLocalization.injective (BB E k) (M := Submonoid.powers (p : IntegralLevelTensorRing E k)) ?_
  rintro m ⟨j, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
  · induction j generalizing x with
    | zero => simpa using hx
    | succ j ih =>
      dsimp only at hx ih ⊢
      refine (CC_prop E k).2 x (ih _ ?_)
      linear_combination hx

theorem pB : IsUnit (p : BB E k) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := BB E k) (p : IntegralLevelTensorRing E k)
  simpa using this

def primeInverse : BB E k := ↑((pB E k).unit⁻¹)

theorem natCast_mul_pinv : (p : BB E k) * primeInverse E k = 1 := (pB E k).mul_val_inv

theorem ιB_p (m : ℕ) : ιB E k ((p : IntegralLevelTensorRing E k) ^ m) = (p : BB E k) ^ m := by simp

def lC : AinfTruncation p k →+* IntegralLevelTensorRing E k := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := ↥(OE E))).toRingHom

def ξC : IntegralLevelTensorRing E k := lC E k (Ideal.Quotient.mk _ (xi p))

theorem ξC_pow : ξC E k ^ k = 0 := by
  rw [ξC, ← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), map_zero]

theorem u_eq : u p = (p : Ainf p) - xi p := by
  rw [show xi p = (p : Ainf p) - tm (pb p) from rfl, show u p = tm (pb p) from rfl]; ring

def uC : IntegralLevelTensorRing E k := lC E k (Ideal.Quotient.mk _ (u p))

theorem uC_eq_prime_sub_xi : uC E k = (p : IntegralLevelTensorRing E k) - ξC E k := by
  rw [uC, ξC, u_eq, map_sub, map_sub, map_natCast, map_natCast]

def tiltInverseUpToPow : IntegralLevelTensorRing E k := ∑ i ∈ Finset.range k, (p : IntegralLevelTensorRing E k) ^ i * ξC E k ^ (k - 1 - i)

theorem wC_mul_uC : tiltInverseUpToPow E k * uC E k = (p : IntegralLevelTensorRing E k) ^ k := by
  rw [tiltInverseUpToPow, uC_eq_prime_sub_xi, geom_sum₂_mul, ξC_pow, sub_zero]

end Lat

section Lay
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ)
  {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] (ιO : O →+* Qp p) (hE : ∀ o, ιO o ∈ E)
  (hb : ∀ o, ‖ιO o‖ ≤ 1)

def oE : O →+* ↥(OE E) := ιO.codRestrict (OE E) (fun o => ⟨hE o, hb o⟩)

def toIntegralLevelTensorRing : O →+* IntegralLevelTensorRing E k := (Algebra.TensorProduct.includeLeftRingHom).comp (oE E ιO hE hb)

def coordinateInLevelRing : BB E k := ιB E k (toIntegralLevelTensorRing E k ιO hE hb (PolynomialVariableImage p O))

variable (n : ℕ)

def hA : Ainf p →+* BB E k := (ιB E k).comp ((lC E k).comp ((Ideal.Quotient.mk _).comp (ψn n)))

def uB : BB E k := hA E k n (u p)

theorem uB_pow_p_pow : uB E k n ^ p ^ n = ιB E k (uC E k) := by
  rw [uB, hA, ← map_pow, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ψ_u']; rfl

theorem prime_pow_pos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n

def tB : BB E k := ιB E k (ξC E k) * primeInverse E k

def GeometricSumXiDivP : BB E k := ∑ j ∈ Finset.range k, tB E k ^ j

theorem tB_pow_eq_zero : tB E k ^ k = 0 := by
  rw [tB, mul_pow, ← map_pow, ξC_pow, map_zero, zero_mul]

theorem SB_mul_one_sub_tB : GeometricSumXiDivP E k * (1 - tB E k) = 1 := by
  have := geom_sum_mul (tB E k) k
  rw [tB_pow_eq_zero, zero_sub] at this
  rw [GeometricSumXiDivP]; linear_combination -this

theorem uC_mul_SB_mul_pinv : ιB E k (uC E k) * (GeometricSumXiDivP E k * primeInverse E k) = 1 := by
  have e : ιB E k (uC E k) * primeInverse E k = 1 - tB E k := by
    rw [uC_eq_prime_sub_xi, map_sub, map_natCast, sub_mul, natCast_mul_pinv, tB]
  rw [mul_comm (GeometricSumXiDivP E k), ← mul_assoc, e, mul_comm, SB_mul_one_sub_tB]

def TwistedCoordinateY : BB E k := coordinateInLevelRing E k ιO hE hb * uB E k n ^ (p ^ n - 1) * (GeometricSumXiDivP E k * primeInverse E k)

theorem uB_mul_Yb : uB E k n * TwistedCoordinateY E k ιO hE hb n = coordinateInLevelRing E k ιO hE hb := by
  have e1 : uB E k n * uB E k n ^ (p ^ n - 1) = ιB E k (uC E k) := by
    rw [← pow_succ', Nat.sub_add_cancel (prime_pow_pos n), uB_pow_p_pow]
  calc uB E k n * TwistedCoordinateY E k ιO hE hb n
      = coordinateInLevelRing E k ιO hE hb * ((uB E k n * uB E k n ^ (p ^ n - 1)) * (GeometricSumXiDivP E k * primeInverse E k)) := by
        rw [TwistedCoordinateY]; ac_rfl
    _ = coordinateInLevelRing E k ιO hE hb := by rw [e1, uC_mul_SB_mul_pinv, mul_one]

variable (xinv : BB E k)

def TwistedCoordinateZ : BB E k := uB E k n ^ p * xinv

theorem Yb_mul_Zb (hx : coordinateInLevelRing E k ιO hE hb * xinv = 1) :
    TwistedCoordinateY E k ιO hE hb n * TwistedCoordinateZ E k n xinv = uB E k n ^ (p - 1) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [TwistedCoordinateZ, show uB E k n ^ p = uB E k n * uB E k n ^ (p - 1) by rw [← pow_succ', Nat.sub_add_cancel hp1]]
  calc TwistedCoordinateY E k ιO hE hb n * (uB E k n * uB E k n ^ (p - 1) * xinv)
      = (uB E k n * TwistedCoordinateY E k ιO hE hb n) * xinv * uB E k n ^ (p - 1) := by ac_rfl
    _ = _ := by rw [uB_mul_Yb, hx, one_mul]

def annulusRingToLevelRing (hx : coordinateInLevelRing E k ιO hE hb * xinv = 1) : Q p →+* BB E k :=
  Ideal.Quotient.lift (rel p) (MvPolynomial.eval₂Hom (hA E k n) ![TwistedCoordinateY E k ιO hE hb n, TwistedCoordinateZ E k n xinv]) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, Matrix.cons_val_zero, Matrix.cons_val_one, map_pow]
    rw [Yb_mul_Zb E k ιO hE hb n xinv hx, uB, sub_self, mul_zero])

theorem qB_algebraMap_ainf (hx : coordinateInLevelRing E k ιO hE hb * xinv = 1) (a : Ainf p) :
    annulusRingToLevelRing E k ιO hE hb n xinv hx (algebraMap (Ainf p) (Q p) a) = hA E k n a := by
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, annulusRingToLevelRing, Ideal.Quotient.lift_mk]
  simp

theorem qB_Y_eq_Yb (hx : coordinateInLevelRing E k ιO hE hb * xinv = 1) : annulusRingToLevelRing E k ιO hE hb n xinv hx (Y p) = TwistedCoordinateY E k ιO hE hb n := by
  rw [Y, annulusRingToLevelRing, Ideal.Quotient.lift_mk]; simp

theorem qB_Z_eq_Zb (hx : coordinateInLevelRing E k ιO hE hb * xinv = 1) : annulusRingToLevelRing E k ιO hE hb n xinv hx (Z p) = TwistedCoordinateZ E k n xinv := by
  rw [Z, annulusRingToLevelRing, Ideal.Quotient.lift_mk]; simp

end Lay
end
end ArtinGaloisProofs.lvl178
