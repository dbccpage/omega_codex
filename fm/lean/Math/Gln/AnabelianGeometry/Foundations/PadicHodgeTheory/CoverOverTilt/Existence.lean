import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ResidueField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ResidueZero
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ComparisonBijective
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_cover_over_tilt (hM0 : M0) (hL0 : L0) (hL2 : L2) (hW : W2) (hN : N1) {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ}
    {R Ω κ B : Type} [NormedCommRing R] [Field Ω] [Field κ] [NormedField B] [Algebra κ B]
    {P : HeightTwoPeriodRing k ρ f R} (b : ConstantFieldWithResidueMap l Ω κ) (S : Sv P r) (sh : B → ℂ_[l]) (fl : ℂ_[l] → B) (htt : NormedTilt b ρ B sh fl) :
    ∃ (K : Type) (_ : NormedCommRing K) (C : PolarGapLaurentChart S.D B K) (ψ : S.Z →+ C.toCe.Z l),
      (∀ (c : IntegerSubring₃ k) (c0 : b.O), b.j c0 = c.1 → C.ι c = algebraMap κ B (b.r c0)) ∧ S.C.LiftsCoefficientMap C fl ρ ψ ∧ Function.Bijective ψ := by
  obtain ⟨hch, -, -⟩ := residue_field_alg_closure_of hM0 l Ω κ b
  obtain ⟨⟨hUl, -, hNsh, hNfl, hred⟩, hiv1, hiv2⟩ := htt
  have hBu : IsUltrametricDist B := hUl.1
  have hBch : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  obtain ⟨⟨-, -, hloc⟩, -, hO, hrange⟩ := b.ok
  have hl : l.Prime := Fact.out
  have hf0 : 0 < f := P.ul.2.1
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  let j' : b.O →+* ℂ_[l] := b.j.comp b.O.subtype
  have hj' : Function.Injective j' := b.j.injective.comp Subtype.val_injective
  let e : b.O ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun x y h => hj' (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let ιT : j'.range →+* B := (algebraMap κ B).comp (b.r.comp e.symm.toRingHom)
  have hιT : ∀ (z : ℂ_[l]) (hz : z ∈ j'.range) (c : b.O), b.j c = z → ιT ⟨z, hz⟩ = algebraMap κ B (b.r c) := by
    intro z hz c hc
    subst hc
    have : e.symm ⟨b.j c, hz⟩ = c := e.symm_apply_eq.2 (Subtype.ext rfl)
    simp only [ιT, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this]
  have hOk : ∀ x ∈ IntegerSubring₃ k, x ∈ k.1 := fun x hx =>
    (Subring.closure_le (t := k.1.toSubfield.toSubring)).2 (fun y hy => hy.1) hx
  have hOb : IntegerSubring₃ k ≤ j'.range := by
    refine Subring.closure_le.2 fun c hc => ?_
    obtain ⟨hck, hc1⟩ := hc
    have halg : IsAlgebraic ℚ_[l] c := by
      have := k.2
      exact (IntermediateField.isAlgebraic_iff (x := (⟨c, hck⟩ : k.1))).1 (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨c0, hc0⟩ := RingHom.mem_range.1 ((hrange c).2 halg)
    have hc0O : c0 ∈ b.O := (hO c0).2 (by rw [hc0]; exact hc1)
    exact ⟨⟨c0, hc0O⟩, hc0⟩
  have hpre : ∀ c : IntegerSubring₃ k, ∃ c0 : b.O, b.j c0 = c.1 := fun c => by
    obtain ⟨c0, hc0⟩ := hOb c.2
    exact ⟨c0, hc0⟩
  let ι : IntegerSubring₃ k →+* B := ιT.comp (Subring.inclusion hOb)
  have hιc : ∀ (c : IntegerSubring₃ k) (c0 : b.O), b.j c0 = c.1 → ι c = algebraMap κ B (b.r c0) := fun c c0 h =>
    hιT c.1 (hOb c.2) c0 h
  have hsq : ∀ c0 : b.O, ‖algebraMap κ B (b.r c0)‖ ≤ max 1 ‖b.j c0‖ := fun c0 => by
    rw [← (hiv1 _).1]
    have e1 : sh (algebraMap κ B (b.r c0)) = (sh (algebraMap κ B (b.r c0)) - b.j c0) + b.j c0 := by ring
    rw [e1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hred c0).1.le le_rfl)
  have hιn : ∀ c : IntegerSubring₃ k, ‖ι c‖ ≤ ‖c‖ := by
    intro c
    obtain ⟨c0, hc0⟩ := hpre c
    rw [hιc c c0 hc0]
    by_cases h : b.r c0 = 0
    · rw [h, map_zero, norm_zero]; exact norm_nonneg _
    · have h1 : ¬ ‖b.j c0‖ < 1 := fun hlt => h (residue_eq_zero_of_norm_lt_one₄ b c0 hlt)
      push Not at h1
      have := hsq c0
      rw [max_eq_right h1, hc0] at this
      exact this
  obtain ⟨K, hK, ⟨L⟩⟩ := hL0 r B hUl
  obtain ⟨C, -, hCι⟩ := hL2 r (IntegerSubring₃ k) B K S.D L ι hιn
  let rd : ℂ_[l] → B := fun z => if h : z ∈ j'.range then ιT ⟨z, h⟩ else 0
  have hrd : ∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c) := fun c => by
    simp only [rd, dif_pos (show b.j c ∈ j'.range from ⟨c, rfl⟩)]; exact hιT _ _ c rfl
  have hCrd : ∀ c, C.ι c = rd c.1 := fun c => by
    rw [hCι]; simp only [rd, dif_pos (hOb c.2)]; rfl
  have hcoef : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖fl c.1 - C.ι c‖ ≤ ρ ∧ ‖sh (C.ι c) - c.1‖ ≤ ρ := by
    intro c hc1
    obtain ⟨c0, hc0⟩ := hpre c
    have hCc : C.ι c = algebraMap κ B (b.r c0) := by rw [hCι]; exact hιc c c0 hc0
    rw [hCc]
    have hc1' : ‖(c.1 : ℂ_[l])‖ ≤ 1 := hc1
    have hcn : ∀ n : ℕ, ‖(c.1 : ℂ_[l]) ^ n‖ ≤ 1 := fun n => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc1'
    have hcq : ‖(c.1 : ℂ_[l]) ^ l ^ (2 * f) - c.1‖ ≤ ρ := ((P.cs ⟨c.1, hOk _ c.2⟩).2.2.2.2.1 hc1').2.2
    have htn : ‖algebraMap κ B (b.r c0)‖ ≤ 1 := by
      have := hιn c; rw [hιc c c0 hc0] at this; exact this.trans hc1
    have ht : (algebraMap κ B (b.r c0)) ^ l ^ (2 * f) = algebraMap κ B (b.r c0) := by
      have hz : b.r (c0 ^ l ^ (2 * f) - c0) = 0 := residue_eq_zero_of_norm_lt_one₄ b _ (by
        have : b.j ((c0 ^ l ^ (2 * f) - c0 : b.O) : Ω) = (c.1 : ℂ_[l]) ^ l ^ (2 * f) - c.1 := by
          push_cast; rw [map_sub, map_pow, hc0]
        rw [this]; exact lt_of_le_of_lt hcq hρ1)
      rw [map_sub, map_pow, sub_eq_zero] at hz
      rw [← map_pow, hz]
    have a1 := (hiv1 (algebraMap κ B (b.r c0))).2 htn
    have a2 : ‖(c.1 : ℂ_[l]) - sh (algebraMap κ B (b.r c0))‖ < 1 := by
      rw [← norm_neg, neg_sub, ← hc0]; exact (hred c0).1
    have a3 := approximateHom_norm_sub_le_max₂ hNfl hc1' a2.le
    have hct : ‖fl c.1 - algebraMap κ B (b.r c0)‖ < 1 := by
      have e1 : fl c.1 - algebraMap κ B (b.r c0) = (fl c.1 - fl (sh (algebraMap κ B (b.r c0)))) +
          (fl (sh (algebraMap κ B (b.r c0))) - algebraMap κ B (b.r c0)) := by ring
      rw [e1]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt a3 (max_lt a2 hρ1)) (lt_of_le_of_lt a1 hρ1))
    have hfl := norm_sub_le_of_frobenius_fixed (l := l) (m := 2 * f) (by omega) hNfl hρ1 hc1' hcn hcq ht hct
    refine ⟨hfl, ?_⟩
    have hfln : ‖fl c.1‖ ≤ 1 := ((hNfl.2 _ _ hc1' hc1').1).trans (max_le hc1' hρ1.le)
    have := approximateHom_norm_sub_le_max₂ hNsh hfln (hfl.trans hρ1.le)
    rw [hiv2] at this
    rw [← norm_neg, neg_sub]
    exact this.trans (max_le hfl le_rfl)
  have hW1 : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖fl (S.C.ι c) - C.ι c‖ ≤ ρ := fun c hc => by
    rw [S.V.md.1]; exact (hcoef c hc).1
  have hW2 : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖sh (C.ι c) - S.C.ι c‖ ≤ ρ := fun c hc => by
    rw [S.V.md.1]; exact (hcoef c hc).2
  have hlC : ‖(l : ℂ_[l])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have hlB : ‖(l : B)‖ < 1 := by rw [CharP.cast_eq_zero B l, norm_zero]; exact one_pos
  obtain ⟨ψ, hψ, -⟩ := hW l r (IntegerSubring₃ k) ℂ_[l] S.K B K S.D S.C C fl ρ hl hlC hlB hρ0 hρ1 hNfl hW1
  obtain ⟨ψ', hψ', -⟩ := hW l r (IntegerSubring₃ k) B K ℂ_[l] S.K S.D C S.C sh ρ hl hlB hlC hρ0 hρ1 hNsh hW2
  refine ⟨K, hK, C, ψ, fun c c0 h => by rw [hCrd, ← h, hrd], hψ, ?_⟩
  exact bijective_of_lifts_of_lifts hN hW hl S.C C fl sh hρ0 hρ1 hlC hlB hNfl hNsh
    (fun z _ => by rw [hiv2, sub_self, norm_zero]; exact hρ0.le) (fun z hz => (hiv1 z).2 hz) ψ ψ' hψ hψ'
end PadicSections.G.LocalCurveModels
