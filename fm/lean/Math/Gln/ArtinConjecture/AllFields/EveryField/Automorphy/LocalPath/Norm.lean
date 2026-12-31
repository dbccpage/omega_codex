import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CycleProductIntegrality.Main
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.ProductXi
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
open PadicHodge PadicHodge.O LocalCoefficients.Gal ArtinAllFieldsProofs.PotentialDiagonalisability ArtinAllFieldsProofs.SpecialFibreStepConstruction
open ThetaMeasures.Left (tensorAinfValueAtZero tensorAinfFrobenius)
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime]

namespace Norm
variable {E : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ϖ : PadicHodge.OE E} {B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p}

theorem eq_eps {ψ : SpecialFibreComponents E} {e : IntegersTensorAinf E} (he : IsIdempotentElem e) (he1 : PadicHodge.red ψ e = 1)
    (he0 : ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0) : e = PadicHodge.O.eps ψ :=
  idem_eq he (eps_idem ψ) fun ψ' => by
    rw [red_eps]
    split_ifs with h'
    · rw [h', he1]
    · exact he0 ψ' h'

theorem ex_deg (hE : IsSplittingCoefficientField B E ϖ) : ∃ f0 : ℕ, Nat.card (PadicHodge.OE E ⧸ Ideal.span {ϖ}) = p ^ f0 ∧
    ∀ b : PadicHodge.Qp p, b ∈ B.𝒦 → ‖b‖ ≤ 1 → ‖b ^ p ^ f0 - b‖ < 1 := by
  have hϖ := hE.unif
  have := u_max hϖ
  have := k_fin hϖ
  let _ : Field (PadicHodge.OE E ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  have := Fintype.ofFinite (PadicHodge.OE E ⧸ Ideal.span {ϖ})
  have : CharP (PadicHodge.OE E ⧸ Ideal.span {ϖ}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {ϖ})), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact u_dvd_p hϖ)
  obtain ⟨f0, -, hf0⟩ := FiniteField.card (PadicHodge.OE E ⧸ Ideal.span {ϖ}) p
  refine ⟨f0, Nat.card_eq_fintype_card.trans hf0, fun b hb hn => ?_⟩
  have hbE : b ∈ E := hE.split B.𝒦.val ⟨b, hb⟩
  have := FiniteField.pow_card (Ideal.Quotient.mk (Ideal.span {ϖ}) ⟨b, hbE, hn⟩)
  rw [hf0, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton, u_dvd hϖ] at this
  simpa using this

theorem ex_Fr (hE : IsSplittingCoefficientField B E ϖ) (ψ ψ' : SpecialFibreComponents E) : ∃ i, LocalCoefficients.Gal.Fr i (PadicHodge.O.eps ψ) = PadicHodge.O.eps ψ' := by
  obtain ⟨f0, hc, -⟩ := ex_deg hE
  obtain ⟨i, hi, -⟩ := LocalCoefficients.Gal.orbit hE.unif hc ψ ψ'
  refine ⟨i.1, idem_eq ((eps_idem ψ).map _) (eps_idem ψ') fun w => ?_⟩
  rw [red_Fr_e, red_eps]
  have : (∀ a, w a = ψ a ^ p ^ i.1) ↔ w = ψ' :=
    ⟨fun h => AlgHom.ext fun a => (h a).trans (hi a).symm, fun h => h ▸ hi⟩
  simp only [this]

theorem ex_pt (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) : ∃ t : IntegersTensorAinf E →+* ℂ_[p], t (PadicHodge.O.eps ψ) = 1 ∧ (∀ r, ‖t r‖ ≤ 1) ∧
    ∀ a : PadicHodge.OE E, ‖t (LocalCoefficients.Gal.al a)‖ = ‖(a : PadicHodge.Qp p)‖ := by
  obtain ⟨i, hi⟩ := ex_Fr hE ψ (jS E.val)
  refine ⟨(thS E.val).comp (LocalCoefficients.Gal.Fr i), ?_, fun r => norm_thetaEmbedding_le_one _ _, fun a => ?_⟩
  · rw [RingHom.comp_apply, hi, thetaEmbedding_idempotent, if_pos rfl]
  · rw [RingHom.comp_apply, coefficientFrobeniusPow_al, ← algebraMap_eq_al, thetaEmbedding_algebraMap, norm_embedding_integer]

def cn (t : IntegersTensorAinf E →+* ℂ_[p]) (f : ℕ) : IntegersTensorAinf E →* ℝ where
  toFun y := ∏ m ∈ Finset.range f, ‖t (LocalCoefficients.Gal.Fr m y)‖
  map_one' := by simp only [map_one, norm_one, Finset.prod_const_one]
  map_mul' x y := by simp only [map_mul, norm_mul, Finset.prod_mul_distrib]

variable {t : IntegersTensorAinf E →+* ℂ_[p]} {f : ℕ}

theorem cycleNorm_apply (y : IntegersTensorAinf E) : cn t f y = ∏ m ∈ Finset.range f, ‖t (LocalCoefficients.Gal.Fr m y)‖ := rfl

theorem cycle_norm_le_of_dvd (ht : ∀ r, ‖t r‖ ≤ 1) {x y : IntegersTensorAinf E} (h : x ∣ y) : cn t f y ≤ cn t f x := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  simp only [cycleNorm_apply]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ht _)

theorem cycle_norm_frobenius {y : IntegersTensorAinf E} (h : LocalCoefficients.Gal.Fr f y = y) (i : ℕ) : cn t f (LocalCoefficients.Gal.Fr i y) = cn t f y := by
  induction i with
  | zero => rw [Fr_zero]
  | succ i ih =>
    rw [← ih, cycleNorm_apply, cycleNorm_apply]
    cases f with
    | zero => rfl
    | succ f =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      simp only [← Fr_add]
      rw [show f + (i + 1) = i + (f + 1) by omega, Fr_add i (f + 1), h, zero_add]
      simp only [add_assoc, add_comm 1 i]

theorem val_componentXiElement (τ : SgK B.𝒦 E) :
    tensorAinfValueAtZero E (componentXiElement B τ) = 1 - PadicHodge.O.eps (jK τ) + PadicHodge.O.eps (jK τ) * LocalCoefficients.Gal.al (πE B τ) := by
  rw [ArtinAllFieldsProofs.CycleProductIntegrality.tensorAinfValueAtZero_eq, componentXiElement, map_add, map_mul, map_sub, map_sub, map_one, π_eps, π_small (specialFibre_B B).lt,
    sub_zero, AlgHom.commutes]
  rfl

theorem cycle_norm_xiK_eq (hE : IsSplittingCoefficientField B E ϖ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f)
    (ha : ∀ a : PadicHodge.OE E, ‖t (LocalCoefficients.Gal.al a)‖ = ‖(a : PadicHodge.Qp p)‖) (τ τ' : SgK B.𝒦 E) :
    cn t f (tensorAinfValueAtZero E (componentXiElement B τ)) = cn t f (tensorAinfValueAtZero E (componentXiElement B τ')) := by
  obtain ⟨i, hi⟩ := ex_Fr hE (jK τ) (jK τ')
  rw [← cycle_norm_frobenius (ArtinAllFieldsProofs.CycleProductIntegrality.fr_val B f (fun b hb hn => hf.2 b (fun g hg => hg ⟨b, hb⟩) hn) (specialFibre_B B).lt
    (xiK_breuilKisinCoeffSubmodule B hE τ)) i, val_componentXiElement, val_componentXiElement, cycleNorm_apply, cycleNorm_apply]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [map_add, map_sub, map_mul, map_one, hi, coefficientFrobeniusPow_al]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (((eps_idem (jK τ')).map (LocalCoefficients.Gal.Fr m)).map t) with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [h, sub_self, zero_add, zero_add, one_mul, one_mul, ha, ha]
    exact (norm_τ τ _).trans (norm_τ τ' _).symm

theorem cycle_norm_frame_xi_eq_xiK (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) (ht : ∀ r, ‖t r‖ ≤ 1) (τ : SgK B.𝒦 E) :
    cn t f (tensorAinfValueAtZero E (X.ξ τ)) = cn t f (tensorAinfValueAtZero E (componentXiElement B τ)) := by
  obtain ⟨h0, h1⟩ := X.ker _ τ _ (σOf_lies τ) (isTheta_thetaEmbedding _)
  obtain ⟨s, -, hs⟩ := h1 (componentXiElement B τ) (hX ▸ xiK_breuilKisinCoeffSubmodule B hE τ) (theta_componentXiElement B hE (σOf_lies τ))
  obtain ⟨s', -, hs'⟩ := ker_b B hE (σOf_lies τ) (hX ▸ X.ξS τ) h0
  exact le_antisymm (cycle_norm_le_of_dvd ht (map_dvd _ ⟨s', hs'⟩)) (cycle_norm_le_of_dvd ht (map_dvd _ ⟨s, hs⟩))

theorem cycle_norm_xi_eq_inv_pow : cn t f (tensorAinfValueAtZero E ((1 : PadicHodge.OE E) ⊗ₜ PadicHodge.xi p)) = ((p : ℝ) ^ f)⁻¹ := by
  have h : tensorAinfValueAtZero E ((1 : PadicHodge.OE E) ⊗ₜ PadicHodge.xi p) = p := by
    rw [ArtinAllFieldsProofs.CycleProductIntegrality.tensorAinfValueAtZero_eq, ← PadicHodge.O.ainfInclusion_eq_one_tmul, PadicHodge.xi, map_sub, map_sub, π_small (by rw [tiltNorm_pFlat₄]; exact PadicHodge.norm_p_lt),
      sub_zero, map_natCast, map_natCast]
  have hp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← npQ, ← map_natCast (algebraMap ℚ_[p] (PadicHodge.Qp p)), norm_algebraMap', Padic.norm_p]
  rw [h, cycleNorm_apply]
  simp only [map_natCast, hp, Finset.prod_const, Finset.card_range, inv_pow]

end Norm
open Norm

theorem exists_integer_of_mem_wittVectors (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : PadicHodge.OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (_hX : X.u = B.x) (f : ℕ) (_hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) (e : IntegersTensorAinf E)
    (he : IsIdempotentElem e) (he1 : PadicHodge.red ψ e = 1) (he0 : ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0) :
    ∀ a ∈ PadicHodge.WittResidueFieldSet B.𝒦, ∃ b : PadicHodge.OE E, e * PadicHodge.O.iT E a = e * algebraMap (PadicHodge.OE E) (IntegersTensorAinf E) b := by
  intro a ha
  obtain rfl := eq_eps he he1 he0
  obtain ⟨f0, hc, H⟩ := ex_deg hE
  have e2 : (φA ^ f0) a = a := WittVector.ext fun k => by
    rw [frobenius_pow_coeff]
    exact ArtinAllFieldsProofs.CycleProductIntegrality.res_fix B f0 H _ (ha k).1 (ha k).2
  exact ArtinAllFieldsProofs.CycleProductIntegrality.descend hE.unif hc ψ (by rw [PadicHodge.O.ainfInclusion_eq_one_tmul, Fr_tmul, e2])

theorem cycle_norm (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : PadicHodge.OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) (e : IntegersTensorAinf E)
    (he : IsIdempotentElem e) (he1 : PadicHodge.red ψ e = 1) (he0 : ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0)
    {N : ℕ} (τ : Fin N → SgK B.𝒦 E) (a : Fin N → ℕ) (c0 : PadicHodge.OE E)
    (h : e * (∏ m ∈ Finset.range f, (tensorAinfFrobenius E)^[m] (tensorAinfValueAtZero E (∏ j, X.ξ (τ j) ^ a j))) =
      e * algebraMap (PadicHodge.OE E) (IntegersTensorAinf E) c0) :
    ‖(c0 : PadicHodge.Qp p)‖ ^ Fintype.card (SgK B.𝒦 E) = ((p : ℝ) ^ (f * ∑ j, a j))⁻¹ := by
  obtain rfl := eq_eps he he1 he0
  obtain ⟨t, t1, ht, ha⟩ := ex_pt hE ψ
  have h1 : ‖(c0 : PadicHodge.Qp p)‖ = cn t f (tensorAinfValueAtZero E (∏ j, X.ξ (τ j) ^ a j)) := by
    have := congrArg t h
    rw [map_mul, map_mul, t1, one_mul, one_mul, algebraMap_eq_al] at this
    rw [← ha, ← this, map_prod t, norm_prod, cycleNorm_apply]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← ArtinAllFieldsProofs.CycleProductIntegrality.tensorAinfFrobenius_pow, RingHom.coe_pow]
  have h2 : ∀ σ, cn t f (tensorAinfValueAtZero E (X.ξ σ)) ^ Fintype.card (SgK B.𝒦 E) = ((p : ℝ) ^ f)⁻¹ := fun σ => by
    rw [← cycle_norm_xi_eq_inv_pow (t := t), le_antisymm (cycle_norm_le_of_dvd (f := f) ht (map_dvd (tensorAinfValueAtZero E) X.prod.dvd))
      (cycle_norm_le_of_dvd ht (map_dvd (tensorAinfValueAtZero E) X.prod.symm.dvd)), map_prod, map_prod, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun σ' _ => ?_
    rw [cycle_norm_frame_xi_eq_xiK hE X hX ht, cycle_norm_frame_xi_eq_xiK hE X hX ht, cycle_norm_xiK_eq hE hf ha σ σ']
  rw [h1, map_prod, map_prod, ← Finset.prod_pow, pow_mul, ← inv_pow, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_pow, pow_right_comm, h2]

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
