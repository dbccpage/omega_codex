import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.ResidueDegreeBound
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_valuationSubring_comap_eq₁₂ {F N : Type} [Field F] [Field N] (ι : F →+* N) (U : ValuationSubring F) :
    ∃ W : ValuationSubring N, W.comap ι = U := by
  obtain ⟨W, hW⟩ := (U.toLocalSubring.map ι).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hW
  refine ⟨W, ?_⟩
  ext x; rw [ValuationSubring.mem_comap]; constructor
  · intro hx
    by_contra hxU
    have hx0 : x ≠ 0 := by rintro rfl; exact hxU U.zero_mem
    have hinv : x⁻¹ ∈ U := (U.mem_or_inv_mem x).resolve_left hxU
    let y : (U.toLocalSubring.map ι).toSubring := ⟨ι x⁻¹, Subring.mem_map.2 ⟨x⁻¹, hinv, rfl⟩⟩
    have hyu : IsUnit (Subring.inclusion hle y) := by
      refine (Units.mkOfMulEqOne _ ⟨ι x, hx⟩ ?_).isUnit
      apply Subtype.ext
      show ι x⁻¹ * ι x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hyU := hloc.map_nonunit y hyu
    obtain ⟨z, hz⟩ := hyU.exists_right_inv
    have hz' : ι x⁻¹ * (z : N) = 1 := congrArg Subtype.val hz
    obtain ⟨w, hw, hwz⟩ := Subring.mem_map.1 z.2
    have h2 : (ι x)⁻¹ * ι w = 1 := by rw [← map_inv₀, hwz]; exact hz'
    have h3 : ι x = ι w := (inv_mul_eq_one₀ ((_root_.map_ne_zero ι).2 hx0)).1 h2
    exact hxU (ι.injective h3 ▸ hw)
  · intro hx; exact hle (Subring.mem_map.2 ⟨x, hx, rfl⟩)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) {t : F}

theorem exists_eq_C_mul_map_reduction_ne_zero (p : Polynomial Ω) (hp : p ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ ∃ Q : b.O[X], Q.map b.r ≠ 0 ∧ p = C c * Q.map b.O.subtype := by
  have hSne : (Finset.range (p.natDegree + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨n1, -, hmax⟩ := Finset.exists_max_image _ (fun n => ‖b.j (p.coeff n)‖) hSne
  have hcoef : ∀ n, ‖b.j (p.coeff n)‖ ≤ ‖b.j (p.coeff n1)‖ := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact hmax n (Finset.mem_range.2 hn)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]; exact norm_nonneg _
  have hc1ne : p.coeff n1 ≠ 0 := by
    intro h0; apply hp; ext n
    have := hcoef n
    rw [h0, map_zero, norm_zero] at this
    simpa using norm_le_zero_iff.1 this
  set c1 := p.coeff n1 with hc1
  have hl : C c1⁻¹ * p ∈ lifts b.O.subtype := by
    rw [lifts_iff_coeff_lifts]; intro n
    refine ⟨⟨c1⁻¹ * p.coeff n, (b.ok.2.2.1 _).2 ?_⟩, by simp [coeff_C_mul]⟩
    have hpos : 0 < ‖b.j c1‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hc1ne)
    rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hpos, mul_one]; exact hcoef n
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 hl
  refine ⟨c1, hc1ne, Q, ?_, ?_⟩
  · intro h0
    have h1 : ((Q.coeff n1 : b.O) : Ω) = 1 := by
      have := congrArg (fun p => p.coeff n1) hQ
      simp only [coeff_map, coeff_C_mul] at this
      rw [← hc1, inv_mul_cancel₀ hc1ne] at this; exact this
    have h2 : b.r (Q.coeff n1) = 1 := by rw [show Q.coeff n1 = 1 from Subtype.ext h1, map_one]
    have := congrArg (fun p => p.coeff n1) h0
    simp only [coeff_map, h2, coeff_zero] at this; exact one_ne_zero this
  · rw [hQ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc1ne, C_1, one_mul]
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) {t : F}

theorem valuation_aeval_eq_one_of_liesOverGaussPoint (U : ValuationSubring F) (hU : LiesOverGaussPoint₂ b t U) (Q : b.O[X]) (hQ : Q.map b.r ≠ 0) :
    U.valuation (aeval t (Q.map b.O.subtype)) = 1 := by
  letI : Algebra κ (IsLocalRing.ResidueField U) := (ConstantResidueEmbedding b U hU).toAlgebra
  have halg : ∀ (c : b.O) h, algebraMap κ (IsLocalRing.ResidueField U) (b.r c) =
      IsLocalRing.residue U ⟨algebraMap Ω F c, h⟩ := fun c h => constantResidueEmbedding_apply b U hU c h
  have htr := transcendental_residue_parameter b U hU halg
  let ι0 : b.O →+* U := ((algebraMap Ω F).comp b.O.subtype).codRestrict U (algebraMap_integer_mem_prolongation b U hU)
  have hcomp : U.subtype.comp ι0 = (algebraMap Ω F).comp b.O.subtype := RingHom.ext fun c => rfl
  have hψ : ((Q.eval₂ ι0 ⟨t, parameter_mem_prolongation b U hU⟩ : U) : F) = aeval t (Q.map b.O.subtype) := by
    have := Polynomial.hom_eval₂ Q ι0 U.subtype ⟨t, parameter_mem_prolongation b U hU⟩
    rw [hcomp] at this
    rw [aeval_def, eval₂_map]; exact this
  have hf : (IsLocalRing.residue U).comp ι0 = (algebraMap κ _).comp b.r :=
    RingHom.ext fun c => (halg c (algebraMap_integer_mem_prolongation b U hU c)).symm
  have hr : IsLocalRing.residue U (Q.eval₂ ι0 ⟨t, parameter_mem_prolongation b U hU⟩) ≠ 0 := by
    rw [Polynomial.hom_eval₂, hf, ← eval₂_map, ← aeval_def]
    exact fun h0 => htr ⟨_, hQ, h0⟩
  have hu : IsUnit (Q.eval₂ ι0 ⟨t, parameter_mem_prolongation b U hU⟩) := by
    by_contra hnu
    exact hr ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu))
  rw [← hψ]; exact (U.valuation_eq_one_iff _).1 hu

theorem key_exists_const_mem_iff_over_gauss_point (h : F) (hh : h ∈ Ω⟮t⟯) : ∃ c : Ω, ∀ U : ValuationSubring F, LiesOverGaussPoint₂ b t U →
    (h ∈ U ↔ c ∈ b.O) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff (F := Ω) _).1 hh
  by_cases hz : aeval t p = 0 ∨ aeval t q = 0
  · refine ⟨0, fun U _ => ?_⟩
    rcases hz with hz | hz <;> simp [hz, b.O.zero_mem, U.zero_mem]
  push Not at hz
  have hp : p ≠ 0 := fun h0 => hz.1 (by rw [h0, map_zero])
  have hq : q ≠ 0 := fun h0 => hz.2 (by rw [h0, map_zero])
  obtain ⟨cp, hcp, Qp, hQp, rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero b p hp
  obtain ⟨cq, hcq, Qq, hQq, rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero b q hq
  refine ⟨cp / cq, fun U hU => ?_⟩
  rw [← U.valuation_le_one_iff]
  simp only [map_div₀, map_mul, aeval_C, valuation_aeval_eq_one_of_liesOverGaussPoint b U hU Qp hQp, valuation_aeval_eq_one_of_liesOverGaussPoint b U hU Qq hQq, mul_one]
  rw [← map_div₀, ← map_div₀, U.valuation_le_one_iff]
  exact hU.1 _

theorem mem_iff_mem_of_liesOverGaussPoint (U U' : ValuationSubring F) (hU : LiesOverGaussPoint₂ b t U) (hU' : LiesOverGaussPoint₂ b t U') (h : F) (hh : h ∈ Ω⟮t⟯) :
    h ∈ U ↔ h ∈ U' := by
  obtain ⟨c, hc⟩ := key_exists_const_mem_iff_over_gauss_point b h hh
  rw [hc U hU, hc U' hU']
end

theorem gaussProlongation_finite : M0_Fin := by
  intro l _ Ω κ F _ _ _ _ b t hF ht
  obtain ⟨x0, hx0, halg0⟩ := hF.2.1
  haveI : FiniteDimensional Ω⟮t⟯ F := finiteDimensional_adjoin_of_transcendental₂ hF.1 x0 hx0 halg0 t ht
  haveI : CharZero Ω := b.j.charZero
  haveI : CharZero Ω⟮t⟯ := charZero_of_injective_algebraMap (algebraMap Ω Ω⟮t⟯).injective
  let L := AlgebraicClosure F
  haveI : Algebra.IsAlgebraic Ω⟮t⟯ L := Algebra.IsAlgebraic.trans Ω⟮t⟯ F L
  haveI : IsAlgClosure Ω⟮t⟯ L := ⟨inferInstance, inferInstance⟩
  haveI : Normal Ω⟮t⟯ L := IsAlgClosure.normal _ L
  let N := normalClosure Ω⟮t⟯ F L
  haveI : FiniteDimensional Ω⟮t⟯ N := inferInstance
  haveI : IsGalois Ω⟮t⟯ N := inferInstance
  let f0 : F →ₐ[Ω⟮t⟯] L := IsScalarTower.toAlgHom _ F L
  let ι : F →ₐ[Ω⟮t⟯] N := f0.codRestrict _ fun x => f0.fieldRange_le_normalClosure ⟨x, rfl⟩
  by_cases hS : {U : ValuationSubring F | LiesOverGaussPoint₂ b t U}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hS; rw [hS]; exact Set.finite_empty
  obtain ⟨U0, hU0⟩ := hS
  obtain ⟨W0, hW0⟩ := exists_valuationSubring_comap_eq₁₂ ι.toRingHom U0
  apply (Set.finite_range (fun ρ : N ≃ₐ[Ω⟮t⟯] N => (W0.comap ρ.toRingEquiv.toRingHom).comap ι.toRingHom)).subset
  intro U hU
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₂ ι.toRingHom U
  have hc : W0.comap (algebraMap Ω⟮t⟯ N) = W.comap (algebraMap Ω⟮t⟯ N) := by
    ext y
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← ι.commutes y]
    have a1 : ι (algebraMap Ω⟮t⟯ F y) ∈ W0 ↔ algebraMap Ω⟮t⟯ F y ∈ U0 := by
      rw [← hW0, ValuationSubring.mem_comap]; rfl
    have a2 : ι (algebraMap Ω⟮t⟯ F y) ∈ W ↔ algebraMap Ω⟮t⟯ F y ∈ U := by
      rw [← hW, ValuationSubring.mem_comap]; rfl
    rw [a1, a2]
    exact mem_iff_mem_of_liesOverGaussPoint b U0 U hU0 hU _ y.2
  obtain ⟨ρ, hρ⟩ := PadicSections.G.ValConjTrans.trans W0 W hc
  refine ⟨ρ, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hW, ValuationSubring.mem_comap]
  exact hρ _
end PadicSections.G.LocalCurveModels
