import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.TateBoundGaussField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.TateBoundOverBase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.TateBoundApproximation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Tf
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup MvPolynomial Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M}

theorem tate_bound_gaussField_atEveryPrime (hp3 : 2 ≤ p) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (hH : IsOpen (H : Set s.Γ)) : s.TateCharacterPowerBound H := by
  intro i hi
  obtain ⟨cT, hcT⟩ := tate_bound_constants_atEveryPrime hp3 s H hH hi
  refine ⟨cT, fun ν x hx δ hδ => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set K := (p : ℝ) ^ ((ν : ℝ) + cT) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos hp0 _
  have hlev1 : ∀ a j, ‖(s.actB ((1 : H) : s.Γ) a - a) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := fun a j => by
    have : s.actB ((1 : H) : s.Γ) a = a := by simp
    rw [this, sub_self, Pi.zero_apply, norm_zero]; positivity
  have hchi1 : ‖(s.S.chi ((1 : H) : s.Γ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
    have : (s.S.chi ((1 : H) : s.Γ) : ℤ_[p]) = 1 := by simp
    rw [this, sub_self, norm_zero]; positivity
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 1 hlev1 hchi1)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (K + 1) with hη
  have hηpos : 0 < η := div_pos hε (by linarith)
  have hKη : K * η + η = ε := by rw [hη]; field_simp
  have hxcl : x ∈ closure (Subfield.closure ((s.G.C' : Set s.G.CC) ∪ Set.range s.G.θ) :
      Set s.G.CC) := by
    rw [← s.G.FF_eq]; exact hx
  obtain ⟨b, hb, hxb⟩ := Metric.mem_closure_iff.1 hxcl η hηpos
  rw [dist_eq_norm] at hxb
  obtain ⟨P, Q, hQ0, rfl⟩ := exists_eq_eval_div_eval_of_mem_closure s.G.θ hb
  set pp := eval₂ s.G.C'.subtype s.G.θ P with hpp
  set qq := eval₂ s.G.C'.subtype s.G.θ Q with hqq
  have hgoal : ∀ A : ℝ, A ≤ K * max δ η → ‖x‖ ≤ max η A → ‖x‖ ≤ K * δ + ε := by
    intro A hA hx'
    have h1 : K * max δ η ≤ K * δ + K * η :=
      (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg hδ0 hηpos.le) hK.le).trans (by rw [mul_add])
    refine hx'.trans (max_le ?_ ?_)
    · nlinarith
    · linarith
  by_cases hpp0 : pp = 0
  · rw [hpp0, zero_div, sub_zero] at hxb
    exact hgoal 0 (mul_nonneg hK.le (le_max_of_le_left hδ0)) (hxb.le.trans (le_max_left _ _))
  have hR0 : P * Q ≠ 0 := by
    intro h
    have := congrArg (eval₂ s.G.C'.subtype s.G.θ) h
    rw [eval₂_mul, eval₂_zero] at this
    exact mul_ne_zero hpp0 hQ0 this
  obtain ⟨w, hw, hwR⟩ := exists_norm_eval_eq_mvPolynomialGaussNorm s.S (P * Q) hR0
  have hwle : ∀ T, ‖eval₂ s.G.C'.subtype w T‖ ≤ ‖eval₂ s.G.C'.subtype s.G.θ T‖ := fun T =>
    (norm_eval_le_mvPolynomialGaussNorm T w (fun k => (hw k).2)).trans (s.G.gauss T).ge
  set p0 := eval₂ s.G.C'.subtype w P with hyp463
  set q0 := eval₂ s.G.C'.subtype w Q with hyp470
  have hpppos : 0 < ‖pp‖ := norm_pos_iff.mpr hpp0
  have hqqpos : 0 < ‖qq‖ := norm_pos_iff.mpr hQ0
  have hprod : ‖p0‖ * ‖q0‖ = ‖pp‖ * ‖qq‖ := by
    rw [← norm_mul, ← norm_mul, hyp463, hyp470, hpp, hqq, ← eval₂_mul, ← eval₂_mul, hwR,
      s.G.gauss]
  obtain ⟨hyp464, hq0eq⟩ := eq_and_eq_of_le_of_mul_eq (norm_nonneg _) (norm_nonneg _) (hwle P) (hwle Q)
    hpppos hqqpos hprod
  have hq00 : q0 ≠ 0 := by rw [← norm_pos_iff, hq0eq]; exact hqqpos
  have hwC : ∀ k, w k ∈ s.G.C' := fun k => (mem_base_constants_iff_atEveryPrime s _).1 (s.S.K'_le_C (hw k).1)
  have hoC : p0 / q0 ∈ s.G.C' := div_mem (eval_mem_constants_atEveryPrime s w hwC P) (eval_mem_constants_atEveryPrime s w hwC Q)
  obtain ⟨o, ho⟩ := (s.G.memIffMemRangeEmbedding _).1 hoC
  have hyo : ‖pp / qq‖ = ‖o‖ := by
    rw [← s.G.io_norm, ho, norm_div, norm_div, hyp464, hq0eq]
  have hbd := hcT ν o (max δ η) fun σ hv hχ => by
    set sg : s.Γ := (σ : s.Γ) with hsg
    set lam := s.ck sg ^ i with hlamdef
    have hlamC : lam ∈ s.G.C' := pow_mem (base_cyclotomic_mem_constants_atEveryPrime s sg) i
    have hlam : ‖lam‖ = 1 := by rw [hlamdef, norm_pow, norm_base_cyclotomic_eq_one_atEveryPrime, one_pow]
    set Dσ := MvPolynomial.C (⟨lam, hlamC⟩ : s.G.C') * map (restrictActionRingHomAtEveryPrime s sg) P * Q -
      P * map (restrictActionRingHomAtEveryPrime s sg) Q with hD
    have hθfix : ∀ k, sg • s.G.θ k = s.G.θ k := s.θ_fix sg
    have hwfix : ∀ k, sg • w k = w k := fun k => s.S.K'_fix sg _ (hw k).1
    have hDθ : eval₂ s.G.C'.subtype s.G.θ Dσ = lam * (sg • pp) * qq - pp * (sg • qq) := by
      rw [hD, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval_map_eq_smul_eval_of_fixed₂_atEveryPrime s sg _ hθfix,
        eval_map_eq_smul_eval_of_fixed₂_atEveryPrime s sg _ hθfix]
      rfl
    have hDw : eval₂ s.G.C'.subtype w Dσ = lam * (sg • p0) * q0 - p0 * (sg • q0) := by
      rw [hD, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval_map_eq_smul_eval_of_fixed₂_atEveryPrime s sg _ hwfix,
        eval_map_eq_smul_eval_of_fixed₂_atEveryPrime s sg _ hwfix]
      rfl
    have hsq : ‖sg • qq‖ = ‖qq‖ := s.S.isom sg qq
    have hsq0 : ‖sg • q0‖ = ‖q0‖ := s.S.isom sg q0
    have hsqne : sg • qq ≠ 0 := by rw [← norm_pos_iff, hsq]; exact hqqpos
    have hsq0ne : sg • q0 ≠ 0 := by rw [← norm_pos_iff, hsq0]; exact norm_pos_iff.mpr hq00
    have hdiv : ∀ a b : s.G.CC, sg • (a / b) = sg • a / sg • b := fun a b =>
      map_div₀ (MulSemiringAction.toRingHom s.Γ s.G.CC sg) a b
    have hidy : lam * sg • (pp / qq) - pp / qq =
        (lam * (sg • pp) * qq - pp * (sg • qq)) / ((sg • qq) * qq) := by
      rw [hdiv]; field_simp
    have hido : lam * sg • (p0 / q0) - p0 / q0 =
        (lam * (sg • p0) * q0 - p0 * (sg • q0)) / ((sg • q0) * q0) := by
      rw [hdiv]; field_simp
    have hyb : ‖lam * sg • (pp / qq) - pp / qq‖ ≤ max δ η := by
      have h1' := hδ σ hv hχ
      have e : lam * sg • (pp / qq) - pp / qq =
          (lam * sg • x - x) + (lam * sg • (pp / qq - x)) + (x - pp / qq) := by
        rw [smul_sub]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1'.trans (le_max_left _ _)) ?_))
        (hxb.le.trans (le_max_right _ _)))
      rw [norm_mul, hlam, one_mul, s.S.isom, norm_sub_rev]; exact hxb.le.trans (le_max_right _ _)
    have hle := hwle Dσ
    rw [hDθ, hDw] at hle
    show ‖lam * sg • s.G.io o - s.G.io o‖ ≤ max δ η
    rw [ho, hido, norm_div, norm_mul, hsq0, hq0eq]
    rw [hidy, norm_div, norm_mul, hsq] at hyb
    calc _ ≤ ‖lam * sg • pp * qq - pp * sg • qq‖ / (‖qq‖ * ‖qq‖) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ ≤ max δ η := hyb
  refine hgoal ‖pp / qq‖ (by rw [hyo]; exact hbd) ?_
  have : x = (x - pp / qq) + pp / qq := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hxb.le le_rfl)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Tf

end
