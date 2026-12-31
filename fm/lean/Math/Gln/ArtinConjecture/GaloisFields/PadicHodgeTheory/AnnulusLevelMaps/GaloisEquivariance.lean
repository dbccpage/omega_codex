import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.LayerData
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem xi_σ' (g : Γ p) : xi p ∣ σA g (xi p) := (xi_dvd _).2 (by rw [θ_σA, θ_xi, map_zero])

theorem span_σ (k : ℕ) (g : Γ p) :
    Ideal.span {xi p ^ k} ≤ (Ideal.span {xi p ^ k}).comap (σA g : Ainf p →ₐ[ℤ_[p]] Ainf p) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow]
  exact Ideal.mem_span_singleton.2 (pow_dvd_pow_of_dvd (xi_σ' g) k)

def σL (k : ℕ) (g : Γ p) : AinfTruncation p k →ₐ[ℤ_[p]] AinfTruncation p k := Ideal.quotientMapₐ _ (σA g) (span_σ k g)

theorem σL_mk (k : ℕ) (g : Γ p) (a : Ainf p) : σL k g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (σA g a) := rfl

section Sig
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ) (g : Γ p)

def σC : IntegralLevelTensorRing E k →ₐ[ℤ_[p]] IntegralLevelTensorRing E k := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] ↥(OE E)) (σL k g)

theorem σC_p_unit : IsUnit (((ιB E k).comp (σC E k g).toRingHom) (p : IntegralLevelTensorRing E k)) := by
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_natCast, map_natCast]; exact pB E k

def σB : BB E k →+* BB E k :=
  Localization.awayLift ((ιB E k).comp (σC E k g).toRingHom) (p : IntegralLevelTensorRing E k) (σC_p_unit E k g)

theorem σB_ι (c : IntegralLevelTensorRing E k) : σB E k g (ιB E k c) = ιB E k (σC E k g c) :=
  IsLocalization.lift_eq _ _

theorem σB_p : σB E k g (p : BB E k) = p := map_natCast _ _

theorem sigmaB_pinv_eq : σB E k g (primeInverse E k) = primeInverse E k := by
  calc σB E k g (primeInverse E k) = σB E k g (primeInverse E k) * ((p : BB E k) * primeInverse E k) := by rw [natCast_mul_pinv, mul_one]
    _ = σB E k g ((p : BB E k) * primeInverse E k) * primeInverse E k := by rw [map_mul, σB_p]; ac_rfl
    _ = primeInverse E k := by rw [natCast_mul_pinv, map_one, one_mul]

theorem σB_Bd {c : ℕ} {b : BB E k} (h : Bd p (ιB E k) c b) : Bd p (ιB E k) c (σB E k g b) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨σC E k g z, by rw [← σB_ι, hz, map_mul, map_pow, σB_p]⟩

theorem galoisAction_ainfMap (n : ℕ) (a : Ainf p) : σB E k g (hA E k n a) = hA E k n (σA g a) := by
  change σB E k g (ιB E k (lC E k _)) = ιB E k (lC E k _)
  rw [σB_ι]
  congr 1
  change Algebra.TensorProduct.map _ _ ((1 : ↥(OE E)) ⊗ₜ _) = (1 : ↥(OE E)) ⊗ₜ _
  rw [Algebra.TensorProduct.map_tmul, map_one]
  congr 1
  simp only [RingHom.comp_apply]
  rw [σL_mk, ψ_σ]

variable {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] {ιO : O →+* Qp p} {n : ℕ} (d : Dat p O ιO E n)

theorem galoisAction_coefficientMap (o : O) : σB E k g (ιB E k (layerCoefficientImage E k d o)) = ιB E k (layerCoefficientImage E k d o) := by
  rw [σB_ι]
  congr 1
  change Algebra.TensorProduct.map _ _ (_ ⊗ₜ (1 : AinfTruncation p k)) = _ ⊗ₜ (1 : AinfTruncation p k)
  rw [Algebra.TensorProduct.map_tmul, map_one]; rfl

theorem galoisAction_xi : σB E k g (xiD E k d) = xiD E k d := by
  rw [xiD, map_mul, z0, galoisAction_coefficientMap, sigmaB_pinv_eq]

theorem galoisAction_unit_eq_mul_teichmuller_ratio : σB E k g (uB E k n) = uB E k n * hA E k n (tm (ratio p g : Fl p)) := by
  rw [uB, galoisAction_ainfMap, σA_u, map_mul]

theorem hA_tm_inv_mul_hA_tm (r : (Fl p)ˣ) : hA E k n (tm ((r⁻¹ : (Fl p)ˣ) : Fl p)) * hA E k n (tm (r : Fl p)) = 1 := by
  rw [← map_mul, tm_inv_mul_tm, map_one]

theorem galoisAction_twistedCoordinateY : σB E k g (TwistedCoordinateY E k ιO d.hE d.hb n) =
    hA E k n (tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) * TwistedCoordinateY E k ιO d.hE d.hb n := by
  have hu : IsUnit (σB E k g (uB E k n)) := (isUnit_levelRingElement E k (n := n)).map _
  refine hu.mul_left_cancel ?_
  rw [← map_mul, uB_mul_Yb, coordinateInLevelRing, galoisAction_coefficientMap, galoisAction_unit_eq_mul_teichmuller_ratio]
  calc ιB E k (layerCoefficientImage E k d (PolynomialVariableImage p O))
      = (uB E k n * TwistedCoordinateY E k ιO d.hE d.hb n) * (hA E k n (tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) *
          hA E k n (tm (ratio p g : Fl p))) := by rw [uB_mul_Yb, hA_tm_inv_mul_hA_tm, mul_one]; rfl
    _ = _ := by ac_rfl

theorem galoisAction_twistedCoordinateZ : σB E k g (TwistedCoordinateZ E k n (xiD E k d)) = hA E k n (tm (ratio p g : Fl p) ^ p) * TwistedCoordinateZ E k n (xiD E k d) := by
  rw [TwistedCoordinateZ, map_mul, map_pow, galoisAction_xi, galoisAction_unit_eq_mul_teichmuller_ratio, mul_pow, map_pow]; ac_rfl

theorem galoisAction_layerAnnulusMap (q : Q p) : σB E k g (qD E k d q) = qD E k d (annulusGaloisAction p g q) := by
  have h : (σB E k g).comp (qD E k d) = (qD E k d).comp (annulusGaloisAction p g) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, annulusGaloisAction_mk, actPre_C]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap, qB_algebraMap_ainf, qB_algebraMap_ainf, galoisAction_ainfMap]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, annulusGaloisAction_mk]
        change σB E k g (qD E k d (Y p)) = qD E k d (Ideal.Quotient.mk _ (actPre p g (MvPolynomial.X 0)))
        rw [actPre_X_zero, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, qB_algebraMap_ainf,
          show Ideal.Quotient.mk (rel p) (MvPolynomial.X 0) = Y p from rfl, qB_Y_eq_Yb, galoisAction_twistedCoordinateY E k g d]
      · simp only [RingHom.comp_apply, annulusGaloisAction_mk]
        change σB E k g (qD E k d (Z p)) = qD E k d (Ideal.Quotient.mk _ (actPre p g (MvPolynomial.X 1)))
        rw [actPre_X1, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, qB_algebraMap_ainf,
          show Ideal.Quotient.mk (rel p) (MvPolynomial.X 1) = Z p from rfl, qB_Z_eq_Zb, galoisAction_twistedCoordinateZ]
  exact RingHom.congr_fun h q

theorem galoisAction_levelMap (f : AnnulusTensor p O) : σB E k g (LayerAnnulusTensorMap E k d f) = LayerAnnulusTensorMap E k d (annulusTensorAction p O g f) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul o q =>
    rw [GD_tmul_eq_mul, map_mul, galoisAction_coefficientMap, galoisAction_layerAnnulusMap]
    change _ = LayerAnnulusTensorMap E k d (Algebra.TensorProduct.map (AlgHom.id O O) (annulusActionPolynomial p g) (o ⊗ₜ q))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, GD_tmul_eq_mul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add (annulusTensorAction p O g), map_add]

theorem JC_annulusBaseChangeAction (y : AnnulusBaseChange p O) : LayerLevelMap E k d (annulusBaseChangeAction p O g y) = σB E k g (LayerLevelMap E k d y) :=
  uniq (ιB E k) (ιB_inj E k) (pB E k) (ArtinGaloisProofs.beta178.toAdicCompletionRingHom _) (fun N a => p_dense O (p ^ n) d.cO d.hc N a)
    ((LayerLevelMap E k d).comp (annulusBaseChangeAction p O g)) ((σB E k g).comp (LayerLevelMap E k d)) _ _
    (fun a => bd_JC E k d _) (fun a => σB_Bd E k g (bd_JC E k d a))
    (fun f => by
      simp only [RingHom.comp_apply]
      rw [ArtinGaloisProofs.beta178.annulusBaseChangeAction_of, JC_ofRH, JC_ofRH, galoisAction_levelMap]) y

end Sig
end
end ArtinGaloisProofs.lvl178
