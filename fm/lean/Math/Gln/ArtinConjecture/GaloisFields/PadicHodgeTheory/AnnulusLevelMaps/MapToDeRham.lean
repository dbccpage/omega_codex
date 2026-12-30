import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.TransitionMaps
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
attribute [local instance] ArtinGalois.BdRPlusMapByLevels.padicIntAlgebraBdRPlus
variable {p : ℕ} [Fact p.Prime]

def ainfToBdRPlus₂ : Ainf p →ₐ[ℤ_[p]] BdRPlus p :=
  { toRingHom := (algebraMap (AinfP p) (BdRPlus p)).comp (algebraMap (Ainf p) (AinfP p)), commutes' := fun _ => rfl }

theorem ainfToBdRPlus_xi_pow_mem_deRhamIdeal (k : ℕ) : ainfToBdRPlus p (xi p) ^ k ∈ ThetaKernelPower p k := by
  rw [ArtinGaloisProofs.annulusLayerToBdRPlus_of_level_of_limit.filtrationIdeal_eq_span_pow]; exact Ideal.subset_span (Set.mem_singleton _)

def ΛL (k : ℕ) : AinfTruncation p k →ₐ[ℤ_[p]] BdRPlusTruncation p k :=
  Ideal.Quotient.liftₐ (Ideal.span {xi p ^ k}) ((Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k)).comp ainfToBdRPlus₂) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow]
    change _ * (Ideal.Quotient.mk (ThetaKernelPower p k) (ainfToBdRPlus p (xi p))) ^ k = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (ainfToBdRPlus_xi_pow_mem_deRhamIdeal k), mul_zero])

theorem ΛL_mk (k : ℕ) (a : Ainf p) : ΛL k (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk (ThetaKernelPower p k) (ainfToBdRPlus p a) := rfl

section T
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ)

def ΦC : IntegralLevelTensorRing E k →ₐ[ℤ_[p]] Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k := Algebra.TensorProduct.map (OE E).val (ΛL k)

theorem ΦC_tmul (o : ↥(OE E)) (a : Ainf p) :
    ΦC E k (o ⊗ₜ Ideal.Quotient.mk _ a) = (o : Qp p) ⊗ₜ Ideal.Quotient.mk (ThetaKernelPower p k) (ainfToBdRPlus p a) := by
  rw [ΦC, Algebra.TensorProduct.map_tmul]; rfl

theorem pT : (p : Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k) = ((p : Qp p) ⊗ₜ[ℤ_[p]] (1 : BdRPlusTruncation p k)) := by
  rw [← map_natCast (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k)), Algebra.TensorProduct.algebraMap_apply]; rfl

theorem prime_cast_ne_zero : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem ΦC_p : IsUnit ((ΦC E k).toRingHom (p : IntegralLevelTensorRing E k)) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_natCast, ← map_natCast (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k))]
  exact (Ne.isUnit (prime_cast_ne_zero (p := p))).map _

def ΦT : BB E k →+* Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k := Localization.awayLift (ΦC E k).toRingHom (p : IntegralLevelTensorRing E k) (ΦC_p E k)

theorem ΦT_ι (c : IntegralLevelTensorRing E k) : ΦT E k (ιB E k c) = ΦC E k c := IsLocalization.lift_eq _ _

theorem phiT_pinv_eq_inv_tmul_one : ΦT E k (primeInverse E k) = ((p : Qp p)⁻¹ ⊗ₜ[ℤ_[p]] (1 : BdRPlusTruncation p k)) := by
  have h1 : ΦT E k (primeInverse E k) * (p : Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k) = 1 := by
    rw [← map_natCast (ΦT E k), ← map_mul, mul_comm, natCast_mul_pinv, map_one]
  have h2 : ((p : Qp p)⁻¹ ⊗ₜ[ℤ_[p]] (1 : BdRPlusTruncation p k)) * (p : Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k) = 1 := by
    rw [pT, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ prime_cast_ne_zero, one_mul]; rfl
  calc ΦT E k (primeInverse E k) = ΦT E k (primeInverse E k) * ((p : Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k) * ((p : Qp p)⁻¹ ⊗ₜ[ℤ_[p]] (1 : BdRPlusTruncation p k))) := by
        rw [mul_comm (p : Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k), h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem coeffTensorSubmodule_mul (q : Qp p) (hq : q ∈ E) {x : Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k} (hx : x ∈ CoeffTensorSubmodule p E (BdRPlusTruncation p k)) :
    x * (q ⊗ₜ[ℤ_[p]] (1 : BdRPlusTruncation p k)) ∈ CoeffTensorSubmodule p E (BdRPlusTruncation p k) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, m, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact Submodule.subset_span ⟨e * q, mul_mem he hq, m, rfl⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ a b => rw [add_mul]; exact add_mem a b
  | smul c x _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c a

theorem ΦC_mem (c : IntegralLevelTensorRing E k) : ΦC E k c ∈ CoeffTensorSubmodule p E (BdRPlusTruncation p k) := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul o l =>
    rw [ΦC, Algebra.TensorProduct.map_tmul]
    exact Submodule.subset_span ⟨(o : Qp p), (show (o : Qp p) ∈ E ∧ ‖(o : Qp p)‖ ≤ 1 from o.2).1, _, rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem ΦT_mem (b : BB E k) : ΦT E k b ∈ CoeffTensorSubmodule p E (BdRPlusTruncation p k) := by
  obtain ⟨j, c, hc⟩ := IsLocalization.Away.surj (p : IntegralLevelTensorRing E k) b
  have hb : b = ιB E k c * primeInverse E k ^ j := by
    calc b = b * ((p : BB E k) * primeInverse E k) ^ j := by rw [natCast_mul_pinv, one_pow, mul_one]
      _ = (b * algebraMap (IntegralLevelTensorRing E k) (BB E k) (p : IntegralLevelTensorRing E k) ^ j) * primeInverse E k ^ j := by
          rw [mul_pow, map_natCast, mul_assoc]
      _ = _ := by rw [hc]; rfl
  rw [hb, map_mul, map_pow, ΦT_ι, phiT_pinv_eq_inv_tmul_one]
  have e : ((p : Qp p)⁻¹ ⊗ₜ[ℤ_[p]] (1 : BdRPlusTruncation p k)) ^ j = ((((p : Qp p)⁻¹) ^ j) ⊗ₜ[ℤ_[p]] (1 : BdRPlusTruncation p k)) := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  rw [e]
  exact coeffTensorSubmodule_mul E k _ (pow_mem (inv_mem (natCast_mem E p)) j) (ΦC_mem E k c)

theorem ΦT_ρ (r : BdRPlusTruncation p (k + 1) →ₐ[ℤ_[p]] BdRPlusTruncation p k)
    (hr : ∀ b, r (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ b) (b : BB E (k + 1)) :
    Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (ΦT E (k + 1) b) = ΦT E k (ρB E k b) := by
  have h : ((Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r).toRingHom.comp (ΦT E (k + 1))) =
      (ΦT E k).comp (ρB E k) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (p : IntegralLevelTensorRing E (k + 1))) (RingHom.ext fun c => ?_)
    simp only [RingHom.comp_apply]
    change Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (ΦT E (k + 1) (ιB E (k + 1) c)) =
      ΦT E k (ρB E k (ιB E (k + 1) c))
    rw [ΦT_ι, ρB_ι, ΦT_ι]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul o l =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective l
      rw [ΦC_tmul]
      change _ = ΦC E k (Algebra.TensorProduct.map _ _ (o ⊗ₜ _))
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply, ρL_mk,
        ΦC_tmul, hr]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  exact RingHom.congr_fun h b

theorem ΦT_σ (g : Γ p) (s : BdRPlusTruncation p k →ₐ[ℤ_[p]] BdRPlusTruncation p k)
    (hs : ∀ b, s (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (σDp g b)) (b : BB E k) :
    ΦT E k (σB E k g b) = algClosureTensorMap s (ΦT E k b) := by
  have h : (ΦT E k).comp (σB E k g) = (algClosureTensorMap s).toRingHom.comp (ΦT E k) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (p : IntegralLevelTensorRing E k)) (RingHom.ext fun c => ?_)
    simp only [RingHom.comp_apply]
    change ΦT E k (σB E k g (ιB E k c)) = algClosureTensorMap s (ΦT E k (ιB E k c))
    rw [σB_ι, ΦT_ι, ΦT_ι]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul o l =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective l
      rw [ΦC_tmul, algClosureTensorMap]
      change ΦC E k (Algebra.TensorProduct.map _ _ (o ⊗ₜ _)) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply, σL_mk,
        ΦC_tmul, hs, ArtinGaloisProofs.LevelMapsLimit.σDp_aDx]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact RingHom.congr_fun h b

variable {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] {ιO : O →+* Qp p} {n : ℕ} (d : Dat p O ιO E n)

def AnnulusLevelMap : AnnulusBaseChange p O →+* Qp p ⊗[ℤ_[p]] BdRPlusTruncation p k := (ΦT E k).comp (LayerLevelMap E k d)

theorem Jk_apply_sA (a : Ainf p) :
    AnnulusLevelMap E k d (sA p O ((⇑(φA (p := p)))^[n] a)) = 1 ⊗ₜ Ideal.Quotient.mk (ThetaKernelPower p k) (ainfToBdRPlus p a) := by
  change ΦT E k (LayerLevelMap E k d (ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ ((1 : O) ⊗ₜ algebraMap (Ainf p) (Q p) ((⇑(φA (p := p)))^[n] a)))) = _
  rw [JC_ofRH, GD_tmul_eq_mul, show layerCoefficientImage E k d 1 = 1 from map_one _, map_one, one_mul, qB_algebraMap_ainf]
  change ΦT E k (ιB E k (lC E k (Ideal.Quotient.mk _ (ψn n ((⇑(φA (p := p)))^[n] a))))) = _
  rw [frobeniusInv_iterate_frobenius, ΦT_ι]
  change ΦC E k ((1 : ↥(OE E)) ⊗ₜ _) = _
  rw [ΦC_tmul]; rfl

theorem Jk_iotaQ_eq_tmul_one (o : O) : AnnulusLevelMap E k d (ιQ p O o) = ιO o ⊗ₜ 1 := by
  rw [ArtinGaloisProofs.beta178.ιQ_eq]
  change ΦT E k (LayerLevelMap E k d (ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ (o ⊗ₜ 1))) = _
  rw [JC_ofRH, GD_tmul_eq_mul, map_one, mul_one, ΦT_ι]
  change ΦC E k (_ ⊗ₜ (1 : AinfTruncation p k)) = _
  rw [ΦC, Algebra.TensorProduct.map_tmul, map_one]; rfl

theorem Jk_mem_coeffTensorSubmodule (y : AnnulusBaseChange p O) : AnnulusLevelMap E k d y ∈ CoeffTensorSubmodule p E (BdRPlusTruncation p k) := ΦT_mem E k _

theorem tensorProduct_map_Jk_succ (r : BdRPlusTruncation p (k + 1) →ₐ[ℤ_[p]] BdRPlusTruncation p k) (hr : ∀ b, r (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ b)
    (y : AnnulusBaseChange p O) : Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (AnnulusLevelMap E (k + 1) d y) = AnnulusLevelMap E k d y := by
  change Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (ΦT E (k + 1) (LayerLevelMap E (k + 1) d y)) = ΦT E k (LayerLevelMap E k d y)
  rw [ΦT_ρ E k r hr, ← JC_eq_rhoB_JC_succ]

theorem Jk_annulusBaseChangeAction (g : Γ p) (s : BdRPlusTruncation p k →ₐ[ℤ_[p]] BdRPlusTruncation p k)
    (hs : ∀ b, s (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (σDp g b)) (y : AnnulusBaseChange p O) :
    AnnulusLevelMap E k d (annulusBaseChangeAction p O g y) = algClosureTensorMap s (AnnulusLevelMap E k d y) := by
  change ΦT E k (LayerLevelMap E k d (annulusBaseChangeAction p O g y)) = algClosureTensorMap s (ΦT E k (LayerLevelMap E k d y))
  rw [JC_annulusBaseChangeAction, ΦT_σ E k g s hs]

end T

theorem main (p : ℕ) [Fact p.Prime] : Lvl178 p := by
  intro _ f n zr O _ _ ιO hL hn E hFD hE
  have := hFD
  obtain ⟨v, hvu, hvX⟩ := ArtinGaloisProofs.eis178.eis_unit hL hn
  obtain ⟨cO, hc⟩ := ArtinGaloisProofs.beta178.X_pow_dvd hL
  obtain ⟨h0, hh⟩ := ArtinGaloisProofs.beta178.p_eq_X_mul hL hn
  obtain ⟨w, hw⟩ := hvu.exists_right_inv
  let d : Dat p O ιO E n := Dat.mk hE hL.ball hL.zp v w cO h0 ((p - 1) * p ^ (n - 1)) hn rfl hvX hw hc hh
  exact ⟨fun k => AnnulusLevelMap E k d, fun k a => Jk_apply_sA E k d a, fun k o => Jk_iotaQ_eq_tmul_one E k d o, fun k y => Jk_mem_coeffTensorSubmodule E k d y,
    fun k r hr y => tensorProduct_map_Jk_succ E k d r hr y, fun k g s hs y => Jk_annulusBaseChangeAction E k d g s hs y⟩

end
end ArtinGaloisProofs.lvl178
