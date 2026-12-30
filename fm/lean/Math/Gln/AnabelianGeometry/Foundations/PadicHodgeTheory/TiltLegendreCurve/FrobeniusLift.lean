import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.CoordinateFrobenius
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section G
variable {l : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData 0 O}

theorem lifts_frobenius_of_norm_sub_le (hN1 : N1) (C : PolarGapLaurentChart D ℂ_[l] K) (hΓ : D.Γ = {(0, 0)}) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hy : IsCompatibleApproximateHom C C (fun c : ℂ_[l] => c ^ l ^ 2) ρ) (hl2 : l ≠ 2) (ψ : C.toCe.Z l →+ C.toCe.Z l)
    (hcore : ∀ x n (w w₂ : ℂ_[l]), ‖w‖ < 1 → ‖w₂‖ < 1 → C.toCe.at x n = C.toCe.cl (C.pt 0 w) →
      C.toCe.at (ψ x) n = C.toCe.cl (C.pt 0 w₂) → ‖w₂ - w ^ l ^ 2‖ ≤ ρ) :
    C.LiftsCoefficientMap C (fun c : ℂ_[l] => c ^ l ^ 2) ρ ψ := by
  have hodd := odd_prime_sq hl2
  have hq0 : l ^ 2 ≠ 0 := (pow_pos (Fact.out : l.Prime).pos 2).ne'
  refine (lift_iff_forall_isClassLift ψ).2 fun x n => ?_
  obtain ⟨w, hw, hxw⟩ := exists_eq_class_pt_of_mem_filtration_one hN1 C hΓ ((x.1 n).2)
  obtain ⟨w₂, hw₂, hxw₂⟩ := exists_eq_class_pt_of_mem_filtration_one hN1 C hΓ (((ψ x).1 n).2)
  have hwq : ‖w ^ l ^ 2‖ < 1 := by
    rw [norm_pow]; exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) hw.le hq0) hw
  refine isClassLift_of_isCoeffLift hN1 hy (u0 := C.pt 0 w) (u0' := C.pt 0 (w ^ l ^ 2))
    (lt_of_le_of_lt (norm_pt_sub_one_le₂ C.toLr 0 w) hw) hxw.symm (fun j i => ?_) ?_
  · rw [fin_zero_add_one_eq_zero₂ j, co_pt_zero, co_pt_zero]
    by_cases h1 : i = -1
    · subst h1; simp [hodd.neg_pow, hρ0.le]
    · by_cases h2 : i = 0
      · subst h2; simp [hρ0.le]
      · simp [h1, h2, zero_pow hq0, hρ0.le]
  · have e5 := hcore x n w w₂ hw hw₂ hxw hxw₂
    rw [show C.toCe.at (ψ x) n = (ψ x).1 n from rfl, hxw₂]
    exact (class_pt_sub_mem_filtration_iff hN1 C hΓ hwq hw₂ hρ0.le).2 (by rw [norm_sub_rev]; exact e5)

end G

section C1
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type} [NormedCommRing R]
    [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    {E : El P b a ε}

theorem norm_parameter_sub_pow_sq_le (hM0 : M0) (Y : TiltedEllipticCover E B) (x : E.toSv.Z) (n : ℕ) (w w₂ : ℂ_[l]) (hw : ‖w‖ < 1)
    (hw₂ : ‖w₂‖ < 1) (hxw : E.C.toCe.at x n = E.C.toCe.cl (E.C.pt 0 w))
    (hxw₂ : E.C.toCe.at ((((ε : ℤ) * l) • AddMonoidHom.id E.toSv.Z) x) n = E.C.toCe.cl (E.C.pt 0 w₂)) :
    ‖w₂ - w ^ l ^ 2‖ ≤ ρ := by
  obtain ⟨hch, -, -⟩ := residue_field_alg_closure_of hM0 l Ω κ b
  have hl2 := E.ok.1
  have hS := E.ok.2.1
  have hl : l.Prime := Fact.out
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hUl := Y.tt.1.ul.1
  have hNsh := Y.tt.1.ul.2.2.1
  have hNfl := Y.tt.1.ul.2.2.2.1
  have hiv2 := Y.tt.1.iv.2
  have _u : IsUltrametricDist B := hUl.1
  have _c : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have hq0 : l ^ 2 ≠ 0 := (pow_pos hl.pos 2).ne'
  have ht1 := Y.be.2.2 x n w hw hxw
  have ht2 := Y.be.2.2 _ n w₂ hw₂ hxw₂
  have hβ : Y.β ((((ε : ℤ) * l) • AddMonoidHom.id E.toSv.Z) x) n = ((ε : ℤ) * l) • Y.β x n :=
    congrFun (map_zsmul Y.β _ x) n
  rw [hβ, local_parameter_smul_eq_pow_sq hch hS _ hl2] at ht2
  have e1 : ‖tc (Y.β x n) ^ l ^ 2 - Y.fl w ^ l ^ 2‖ ≤ ρ := by
    rw [← sub_pow_char_pow (p := l) (n := 2), norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (ht1.trans hρ1.le) hq0).trans ht1
  have e2 : ‖Y.fl (w ^ l ^ 2) - Y.fl w ^ l ^ 2‖ ≤ ρ :=
    approximateHom_norm_map_pow_sub_le hNfl hρ1.le hw.le (fun m => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw.le) _
  have e3 : ‖Y.fl w₂ - Y.fl (w ^ l ^ 2)‖ ≤ ρ := by
    have e : Y.fl w₂ - Y.fl (w ^ l ^ 2) = -(tc (Y.β x n) ^ l ^ 2 - Y.fl w₂) +
        ((tc (Y.β x n) ^ l ^ 2 - Y.fl w ^ l ^ 2) - (Y.fl (w ^ l ^ 2) - Y.fl w ^ l ^ 2)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_neg]; exact ht2) ?_)
    exact (norm_sub_le_max_of_ultrametric₂ _ _).trans (max_le e1 e2)
  have hfl1 : ‖Y.fl w₂‖ ≤ 1 := ((hNfl.2 w₂ 0 hw₂.le (by simp)).1).trans (max_le hw₂.le hρ1.le)
  have e4 := approximateHom_norm_sub_le_max₂ hNsh hfl1 (e3.trans hρ1.le)
  rw [hiv2, hiv2] at e4
  exact e4.trans (max_le e3 le_rfl)

theorem smul_id_lifts_frobenius (hM0 : M0) (hN1 : N1) (Y : TiltedEllipticCover E B) :
    E.C.LiftsCoefficientMap E.C (· ^ l ^ 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id E.toSv.Z) := by
  have hl2 := E.ok.1
  obtain ⟨hΓ, hWa, -⟩ := E.ok.2.2.2.2.2.1
  have hl : l.Prime := Fact.out
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have hy : IsCompatibleApproximateHom (CoverOverClosure E.C E.la hWa) (CoverOverClosure E.C E.la hWa) (fun c : ℂ_[l] => c ^ l ^ 2) ρ := by
    refine ⟨hρ0, hρ1, isApproximateHom_pow_prime_sq hρl hρ0.le, fun c _ => ?_⟩
    show ‖(E.C.ι c.1) ^ l ^ 2 - E.C.ι c.1‖ ≤ ρ
    rw [E.V.md.1]; exact (norm_pow_sq_sub_self_le_of_mem_closure E c.1 c.2).2.trans hρl
  exact lifts_frobenius_of_norm_sub_le hN1 (CoverOverClosure E.C E.la hWa) hΓ hρ0 hy hl2 _
    (fun x n w w₂ hw hw₂ hxw hxw₂ => norm_parameter_sub_pow_sq_le hM0 Y x n w w₂ hw hw₂ hxw hxw₂)

end C1
end PadicSections.G.LocalCurveModels
