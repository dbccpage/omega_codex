import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.GaloisEquivariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem span_succ (k : ℕ) : Ideal.span {xi p ^ (k + 1)} ≤ Ideal.span {xi p ^ k} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ)

def ρL (k : ℕ) : AinfTruncation p (k + 1) →ₐ[ℤ_[p]] AinfTruncation p k := Ideal.Quotient.factorₐ ℤ_[p] (span_succ k)

theorem ρL_mk (k : ℕ) (a : Ainf p) : ρL k (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

section Rho
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ)

def ρC : IntegralLevelTensorRing E (k + 1) →ₐ[ℤ_[p]] IntegralLevelTensorRing E k := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] ↥(OE E)) (ρL k)

theorem ρC_p_unit : IsUnit (((ιB E k).comp (ρC E k).toRingHom) (p : IntegralLevelTensorRing E (k + 1))) := by
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_natCast, map_natCast]; exact pB E k

def ρB : BB E (k + 1) →+* BB E k :=
  Localization.awayLift ((ιB E k).comp (ρC E k).toRingHom) (p : IntegralLevelTensorRing E (k + 1)) (ρC_p_unit E k)

theorem ρB_ι (c : IntegralLevelTensorRing E (k + 1)) : ρB E k (ιB E (k + 1) c) = ιB E k (ρC E k c) :=
  IsLocalization.lift_eq _ _

theorem ρB_p : ρB E k (p : BB E (k + 1)) = p := map_natCast _ _

theorem rhoB_pinv_succ : ρB E k (primeInverse E (k + 1)) = primeInverse E k := by
  calc ρB E k (primeInverse E (k + 1)) = ρB E k (primeInverse E (k + 1)) * ((p : BB E k) * primeInverse E k) := by rw [natCast_mul_pinv, mul_one]
    _ = ρB E k ((p : BB E (k + 1)) * primeInverse E (k + 1)) * primeInverse E k := by rw [map_mul, ρB_p]; ac_rfl
    _ = primeInverse E k := by rw [natCast_mul_pinv, map_one, one_mul]

theorem ρB_Bd {c : ℕ} {b : BB E (k + 1)} (h : Bd p (ιB E (k + 1)) c b) : Bd p (ιB E k) c (ρB E k b) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨ρC E k z, by rw [← ρB_ι, hz, map_mul, map_pow, ρB_p]⟩

theorem transition_ainfMap (n : ℕ) (a : Ainf p) : ρB E k (hA E (k + 1) n a) = hA E k n a := by
  change ρB E k (ιB E (k + 1) (lC E (k + 1) _)) = ιB E k (lC E k _)
  rw [ρB_ι]
  congr 1

variable {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] {ιO : O →+* Qp p} {n : ℕ} (d : Dat p O ιO E n)

theorem transition_coefficientMap (o : O) : ρB E k (ιB E (k + 1) (layerCoefficientImage E (k + 1) d o)) = ιB E k (layerCoefficientImage E k d o) := by
  rw [ρB_ι]
  congr 1

theorem transition_xi : ρB E k (xiD E (k + 1) d) = xiD E k d := by
  rw [xiD, xiD, map_mul, z0, z0, transition_coefficientMap, rhoB_pinv_succ]

theorem transition_unit : ρB E k (uB E (k + 1) n) = uB E k n := transition_ainfMap E k n (u p)

theorem transition_twistedCoordinateY : ρB E k (TwistedCoordinateY E (k + 1) ιO d.hE d.hb n) = TwistedCoordinateY E k ιO d.hE d.hb n := by
  refine (isUnit_levelRingElement E k (n := n)).mul_left_cancel ?_
  calc uB E k n * ρB E k (TwistedCoordinateY E (k + 1) ιO d.hE d.hb n)
      = ρB E k (uB E (k + 1) n * TwistedCoordinateY E (k + 1) ιO d.hE d.hb n) := by rw [map_mul, transition_unit]
    _ = ρB E k (coordinateInLevelRing E (k + 1) ιO d.hE d.hb) := by rw [uB_mul_Yb]
    _ = coordinateInLevelRing E k ιO d.hE d.hb := by rw [coordinateInLevelRing, coordinateInLevelRing]; exact transition_coefficientMap E k d _
    _ = uB E k n * TwistedCoordinateY E k ιO d.hE d.hb n := (uB_mul_Yb E k ιO d.hE d.hb n).symm

theorem transition_twistedCoordinateZ : ρB E k (TwistedCoordinateZ E (k + 1) n (xiD E (k + 1) d)) = TwistedCoordinateZ E k n (xiD E k d) := by
  rw [TwistedCoordinateZ, TwistedCoordinateZ, map_mul, map_pow, transition_xi, transition_unit]

theorem transition_layerAnnulusMap (q : Q p) : ρB E k (qD E (k + 1) d q) = qD E k d q := by
  have h : (ρB E k).comp (qD E (k + 1) d) = qD E k d := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, qB_algebraMap_ainf, qB_algebraMap_ainf, transition_ainfMap]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply]
        change ρB E k (qD E (k + 1) d (Y p)) = qD E k d (Y p)
        rw [qB_Y_eq_Yb, qB_Y_eq_Yb, transition_twistedCoordinateY E k d]
      · simp only [RingHom.comp_apply]
        change ρB E k (qD E (k + 1) d (Z p)) = qD E k d (Z p)
        rw [qB_Z_eq_Zb, qB_Z_eq_Zb, transition_twistedCoordinateZ]
  exact RingHom.congr_fun h q

theorem transition_levelMap (f : AnnulusTensor p O) : ρB E k (LayerAnnulusTensorMap E (k + 1) d f) = LayerAnnulusTensorMap E k d f := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul o q => rw [GD_tmul_eq_mul, GD_tmul_eq_mul, map_mul, transition_coefficientMap, transition_layerAnnulusMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem JC_eq_rhoB_JC_succ (y : AnnulusBaseChange p O) : LayerLevelMap E k d y = ρB E k (LayerLevelMap E (k + 1) d y) :=
  uniq (ιB E k) (ιB_inj E k) (pB E k) (ArtinGaloisProofs.beta178.toAdicCompletionRingHom _) (fun N a => p_dense O (p ^ n) d.cO d.hc N a)
    (LayerLevelMap E k d) ((ρB E k).comp (LayerLevelMap E (k + 1) d)) _ _
    (fun a => bd_JC E k d a) (fun a => ρB_Bd E k (bd_JC E (k + 1) d a))
    (fun f => by
      simp only [RingHom.comp_apply]
      rw [JC_ofRH, JC_ofRH, transition_levelMap]) y

end Rho
end
end ArtinGaloisProofs.lvl178
