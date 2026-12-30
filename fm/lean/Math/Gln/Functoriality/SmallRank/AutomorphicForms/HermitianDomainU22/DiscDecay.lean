import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
section
open Complex Filter Topology Function Metric Set
noncomputable section
namespace UniformisedCompactification
namespace DiscMaximumDecay

def locInv (z₀ q₀ : ℂ) (q : ℂ) : ℂ := z₀ + log (q / q₀) / (2 * Real.pi * I)

lemma locInv_self (z₀ q₀ : ℂ) (hq₀ : q₀ ≠ 0) : locInv z₀ q₀ q₀ = z₀ := by
  simp [locInv, div_self hq₀]

lemma qParam_locInv {z₀ q₀ q : ℂ} (h0 : Periodic.qParam 1 z₀ = q₀) (hq₀ : q₀ ≠ 0) (hq : q ≠ 0) :
    Periodic.qParam 1 (locInv z₀ q₀ q) = q := by
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  unfold Periodic.qParam at *
  have e : 2 * (Real.pi : ℂ) * I * locInv z₀ q₀ q / ((1 : ℝ) : ℂ) =
      2 * Real.pi * I * z₀ / ((1 : ℝ) : ℂ) + log (q / q₀) := by
    simp only [locInv, ofReal_one, div_one]; field_simp
  rw [e, exp_add, h0, exp_log (div_ne_zero hq hq₀)]; field_simp

lemma locInv_cont (z₀ q₀ : ℂ) (hq₀ : q₀ ≠ 0) : ContinuousAt (locInv z₀ q₀) q₀ := by
  unfold locInv
  refine continuousAt_const.add (ContinuousAt.div_const (ContinuousAt.clog ?_ ?_) _)
  · exact (continuous_id.div_const q₀).continuousAt
  · simp [div_self hq₀]

lemma norm_q_le (Y : ℝ) (z : ℂ) : ‖Periodic.qParam 1 z‖ ≤ Real.exp (2 * Real.pi * Y) ↔ -Y ≤ z.im := by
  rw [Periodic.norm_qParam, Real.exp_le_exp, div_one]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma norm_q_lt (Y : ℝ) (z : ℂ) : ‖Periodic.qParam 1 z‖ < Real.exp (2 * Real.pi * Y) ↔ -Y < z.im := by
  rw [Periodic.norm_qParam, Real.exp_lt_exp, div_one]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma periodic_one_of_add_one {ψ : ℂ → ℂ} (hper : ∀ w, ψ (w + 1) = ψ w) : Periodic ψ ((1 : ℝ) : ℂ) := by
  intro w; simpa using hper w


abbrev CuspFunctionPeriodOne (ψ : ℂ → ℂ) : ℂ → ℂ := Periodic.cuspFunction 1 ψ

lemma G_cont {ψ : ℂ → ℂ} {Y : ℝ} (hper : ∀ w, ψ (w + 1) = ψ w) (hc : ContinuousOn ψ {w | -Y ≤ w.im})
    {q : ℂ} (hq : q ≠ 0) (hqR : ‖q‖ ≤ Real.exp (2 * Real.pi * Y)) :
    ContinuousWithinAt (CuspFunctionPeriodOne ψ) (closedBall 0 (Real.exp (2 * Real.pi * Y))) q := by
  set z₀ := Periodic.invQParam 1 q
  have hz₀ : Periodic.qParam 1 z₀ = q := Periodic.qParam_right_inv one_ne_zero hq
  have him : -Y ≤ z₀.im := (norm_q_le Y z₀).1 (hz₀ ▸ hqR)
  have key : ∀ q', q' ≠ 0 → CuspFunctionPeriodOne ψ q' = ψ (locInv z₀ q q') := fun q' h => by
    conv_lhs => rw [← qParam_locInv hz₀ hq h]
    exact Periodic.eq_cuspFunction one_ne_zero (periodic_one_of_add_one hper) _
  have hL : ContinuousWithinAt (ψ ∘ locInv z₀ q) (closedBall 0 (Real.exp (2 * Real.pi * Y))) q := by
    refine ContinuousWithinAt.comp (t := {w | -Y ≤ w.im}) ?_ (locInv_cont z₀ q hq).continuousWithinAt ?_
    · rw [locInv_self z₀ q hq]; exact hc z₀ him
    · intro q' hq'
      by_cases h0 : q' = 0
      · subst h0; simpa [locInv] using him
      · show -Y ≤ (locInv z₀ q q').im
        rw [← norm_q_le Y, qParam_locInv hz₀ hq h0]; simpa using hq'
  refine hL.congr_of_eventuallyEq ?_ (key q hq)
  exact ((eventually_ne_nhds hq).filter_mono nhdsWithin_le_nhds).mono key

lemma G_diff {ψ : ℂ → ℂ} {Y : ℝ} (hper : ∀ w, ψ (w + 1) = ψ w) (hd : DifferentiableOn ℂ ψ {w | -Y < w.im})
    (hlim : Tendsto ψ (comap im atTop) (𝓝 0)) :
    DifferentiableOn ℂ (CuspFunctionPeriodOne ψ) (ball 0 (Real.exp (2 * Real.pi * Y))) := by
  have hopen : IsOpen {w : ℂ | -Y < w.im} := isOpen_lt continuous_const continuous_im
  intro q hq
  rcases eq_or_ne q 0 with rfl | hq0
  · refine (Periodic.differentiableAt_cuspFunction_zero one_pos (periodic_one_of_add_one hper) ?_ ?_).differentiableWithinAt
    · have : ∀ᶠ w in comap im atTop, -Y < w.im := tendsto_comap.eventually (eventually_gt_atTop (-Y))
      exact this.mono fun w hw => hd.differentiableAt (hopen.mem_nhds hw)
    · exact Filter.ZeroAtFilter.boundedAtFilter hlim
  · have hz : Periodic.qParam 1 (Periodic.invQParam 1 q) = q := Periodic.qParam_right_inv one_ne_zero hq0
    have him : -Y < (Periodic.invQParam 1 q).im := by
      rw [← norm_q_lt Y, hz]; simpa using hq
    have := Periodic.differentiableAt_cuspFunction one_ne_zero (periodic_one_of_add_one hper) (hd.differentiableAt (hopen.mem_nhds him))
    rw [hz] at this; exact this.differentiableWithinAt

theorem decayA_aux : TDecay := by
  intro ψ Y M hY hper hd hc hM hlim w hw
  set R := Real.exp (2 * Real.pi * Y) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hG0 : CuspFunctionPeriodOne ψ 0 = 0 := Periodic.cuspFunction_zero_of_zero_at_inf one_pos hlim
  have hGd := G_diff hper hd hlim
  have hH : DiffContOnCl ℂ (dslope (CuspFunctionPeriodOne ψ) 0) (ball 0 R) := by
    refine ⟨(differentiableOn_dslope (ball_mem_nhds 0 hR0)).2 hGd, ?_⟩
    rw [closure_ball 0 hR0.ne']
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact (continuousAt_dslope_same.2 (hGd.differentiableAt (ball_mem_nhds 0 hR0))).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hq0).2 (G_cont hper hc hq0 (mem_closedBall_zero_iff.1 hq))
  have hfr : ∀ q ∈ frontier (ball (0 : ℂ) R), ‖dslope (CuspFunctionPeriodOne ψ) 0 q‖ ≤ M / R := by
    intro q hq
    rw [frontier_ball 0 hR0.ne', mem_sphere_zero_iff_norm] at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; linarith
    rw [dslope_of_ne _ hq0, slope_def_field, hG0, sub_zero, sub_zero, norm_div, hq]
    gcongr
    show ‖Periodic.cuspFunction 1 ψ q‖ ≤ M
    rw [Periodic.cuspFunction_eq_of_nonzero _ _ hq0]
    apply hM
    rw [Periodic.im_invQParam, hq, hR, Real.log_exp]; field_simp
  set q := Periodic.qParam 1 w with hqdef
  have hqc : q ∈ closure (ball 0 R) := by
    rw [closure_ball 0 hR0.ne', mem_closedBall_zero_iff]; exact (norm_q_le Y w).2 hw
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH hfr hqc
  have e1 : ψ w = q * dslope (CuspFunctionPeriodOne ψ) 0 q := by
    rw [← Periodic.eq_cuspFunction one_ne_zero (periodic_one_of_add_one hper) w]
    have := sub_smul_dslope (CuspFunctionPeriodOne ψ) 0 q
    rw [hG0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  have e2 : Real.exp (-2 * Real.pi * (w.im + Y)) = Real.exp (-2 * Real.pi * w.im) / R := by
    rw [hR, ← Real.exp_sub]; ring_nf
  rw [e1, norm_mul, hqdef, Periodic.norm_qParam, div_one, e2]
  calc _ ≤ Real.exp (-2 * Real.pi * w.im) * (M / R) := by gcongr
    _ = _ := by ring

end DiscMaximumDecay

theorem decayA : TDecay := DiscMaximumDecay.decayA_aux

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace DiscMaximumDecay

def arcFr (E a : Matrix RankFourIndex RankFourIndex F) (Zf : ℂ → Frame₃ F) (u w : ℂ) : Frame₃ F :=
  complexFrameAction₂ (unipotentAtPlaces E w) (actF a (Zf u))

lemma arcFr_zero (E a : Matrix RankFourIndex RankFourIndex F) (Zf : ℂ → Frame₃ F) (u : ℂ) : arcFr E a Zf u 0 = actF a (Zf u) := by
  funext pl; simp [arcFr, complexFrameAction₂, unipotentAtPlaces]

lemma arcFr_eq (E a : Matrix RankFourIndex RankFourIndex F) (Zf : ℂ → Frame₃ F) (u w : ℂ) :
    arcFr E a Zf u w = actF a (Zf u) + w • fun pl => E.map pl.embedding * actF a (Zf u) pl := by
  funext pl; simp only [arcFr, complexFrameAction₂, unipotentAtPlaces, Pi.add_apply, Pi.smul_apply]; rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

lemma arcFr_succ (E a : Matrix RankFourIndex RankFourIndex F) (hE : E * E = 0) (Zf : ℂ → Frame₃ F) (u w : ℂ) :
    arcFr E a Zf u (w + 1) = actF (1 + E) (arcFr E a Zf u w) := by
  funext pl
  have h2 : E.map pl.embedding * E.map pl.embedding = 0 := by
    rw [← Matrix.map_mul, hE, Matrix.map_zero _ (map_zero _)]
  have h1 : (1 + E).map pl.embedding = 1 + E.map pl.embedding := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [arcFr, complexFrameAction₂, unipotentAtPlaces, actF, h1, ← Matrix.mul_assoc]
  congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, h2, smul_zero, add_smul, one_smul, add_zero]
  abel

lemma peterssonFactor_pos_of_isNeg₂ {Z : Frame₃ F} (h : IsNeg Z) : 0 < petF Z := by
  unfold petF
  refine Finset.prod_pos fun pl _ => ?_
  have := (h pl).det_pos
  simpa using (Complex.lt_def.1 this).1

end DiscMaximumDecay

def UnipotentDiscEstimates (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ κ > 0, ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ k f, IsHermitianModularForm Γ k f → HasModerateGrowth₂ Λ k f → VanishesAtCusps Γ k f →
    ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ), IsUni g → 1 ≤ T →
      (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one) →
      ∃ b C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        0 < κ * (T : ℝ) ^ 2 * u.im - b ∧
        (∀ w : ℂ, -(κ * (T : ℝ) ^ 2 * u.im - b) ≤ w.im →
          IsNeg (DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u w)) ∧
        (∀ w : ℂ, w.im = -(κ * (T : ℝ) ^ 2 * u.im - b) →
          ‖f (DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u w)‖ ^ 2 * petF (Zf u) ^ k ≤ C * u.im ^ c') ∧
        Tendsto (fun w => f (DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u w)) (comap Complex.im atTop) (𝓝 0)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace DiscMaximumDecay

lemma comp_aff (f : Frame₃ F → ℂ) (hf : DifferentiableOn ℂ f {Z | IsNeg Z}) (P Q : Frame₃ F) (s : Set ℂ)
    (hs : ∀ w ∈ s, IsNeg (P + w • Q)) : DifferentiableOn ℂ (fun w => f (P + w • Q)) s := by
  letI : NormedAddCommGroup (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedSpace
  have hL : Differentiable ℂ fun w : ℂ => P + w • Q := (differentiable_id.smul_const Q).const_add P
  intro w hw
  exact DifferentiableWithinAt.comp (t := {Z | IsNeg Z}) w (hf _ (hs w hw)) (hL w).differentiableWithinAt
    fun w' hw' => hs w' hw'

lemma cont_aff (f : Frame₃ F → ℂ) (hf : DifferentiableOn ℂ f {Z | IsNeg Z}) (P Q : Frame₃ F) (s : Set ℂ)
    (hs : ∀ w ∈ s, IsNeg (P + w • Q)) : ContinuousOn (fun w => f (P + w • Q)) s := by
  refine hf.continuousOn.comp (Continuous.continuousOn ?_) fun w hw => hs w hw
  exact continuous_const.add (continuous_id.smul continuous_const)

end DiscMaximumDecay
end UniformisedCompactification
end
end
section
open Complex Filter Topology Function Metric Set
noncomputable section
namespace UniformisedCompactification
namespace NormalisedCoordinateLimit
open DiscMaximumDecay

lemma cusp_diff {g : ℂ → ℂ} {c : ℝ} (hper : ∀ w, g (w + 1) = g w)
    (hd : DifferentiableOn ℂ g {w | c < w.im}) (hb : ∀ w, c < w.im → ‖g w‖ < 1) :
    DifferentiableOn ℂ (CuspFunctionPeriodOne g) (ball 0 (Real.exp (2 * Real.pi * (-c)))) := by
  have hopen : IsOpen {w : ℂ | c < w.im} := isOpen_lt continuous_const continuous_im
  have hev : ∀ᶠ w in comap im atTop, c < w.im := tendsto_comap.eventually (eventually_gt_atTop c)
  intro q hq
  rcases eq_or_ne q 0 with rfl | hq0
  · refine (Periodic.differentiableAt_cuspFunction_zero one_pos (periodic_one_of_add_one hper) ?_ ?_).differentiableWithinAt
    · exact hev.mono fun w hw => hd.differentiableAt (hopen.mem_nhds hw)
    · exact Asymptotics.IsBigO.of_bound 1 (hev.mono fun w hw => by simpa using (hb w hw).le)
  · have hz : Periodic.qParam 1 (Periodic.invQParam 1 q) = q := Periodic.qParam_right_inv one_ne_zero hq0
    have him : c < (Periodic.invQParam 1 q).im := by
      have := (norm_q_lt (-c) (Periodic.invQParam 1 q)).1 (by rw [hz]; simpa using hq)
      linarith
    have := Periodic.differentiableAt_cuspFunction one_ne_zero (periodic_one_of_add_one hper) (hd.differentiableAt (hopen.mem_nhds him))
    rw [hz] at this; exact this.differentiableWithinAt

theorem cusp_lt {g : ℂ → ℂ} {c : ℝ} (hper : ∀ w, g (w + 1) = g w)
    (hd : DifferentiableOn ℂ g {w | c < w.im}) (hb : ∀ w, c < w.im → ‖g w‖ < 1) :
    Tendsto g (comap im atTop) (𝓝 (CuspFunctionPeriodOne g 0)) ∧ ‖CuspFunctionPeriodOne g 0‖ < 1 := by
  have hopen : IsOpen {w : ℂ | c < w.im} := isOpen_lt continuous_const continuous_im
  have hev : ∀ᶠ w in comap im atTop, c < w.im := tendsto_comap.eventually (eventually_gt_atTop c)
  refine ⟨Periodic.tendsto_at_I_inf one_pos (periodic_one_of_add_one hper)
    (hev.mono fun w hw => hd.differentiableAt (hopen.mem_nhds hw))
    (Asymptotics.IsBigO.of_bound 1 (hev.mono fun w hw => by simpa using (hb w hw).le)), ?_⟩
  set R := Real.exp (2 * Real.pi * (-c)) with hR
  set r := Real.exp (2 * Real.pi * (-(c + 1))) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hrR : r < R := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have hG := cusp_diff hper hd hb
  have hGr : DifferentiableOn ℂ (CuspFunctionPeriodOne g) (closedBall 0 r) := hG.mono (closedBall_subset_ball hrR)
  have hDC : DiffContOnCl ℂ (CuspFunctionPeriodOne g) (ball 0 r) :=
    ⟨hGr.mono ball_subset_closedBall, by rw [closure_ball 0 hr0.ne']; exact hGr.continuousOn⟩
  have hsph : ∀ q ∈ sphere (0 : ℂ) r, ‖CuspFunctionPeriodOne g q‖ < 1 := by
    intro q hq
    rw [mem_sphere_zero_iff_norm] at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; linarith
    show ‖Periodic.cuspFunction 1 g q‖ < 1
    rw [Periodic.cuspFunction_eq_of_nonzero _ _ hq0]
    apply hb
    rw [Periodic.im_invQParam, hq, hr, Real.log_exp]; field_simp; linarith
  obtain ⟨q₁, hq₁, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr0.le)
    (continuous_norm.comp_continuousOn (hGr.continuousOn.mono sphere_subset_closedBall))
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDC
    (fun q hq => by rw [frontier_ball 0 hr0.ne'] at hq; exact hmax hq) (subset_closure (mem_ball_self hr0))
  exact lt_of_le_of_lt hle (hsph q₁ hq₁)

end NormalisedCoordinateLimit
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace DiscMaximumDecay

def dualIndex : RankFourIndex → RankFourIndex
  | Sum.inl a => Sum.inr a
  | Sum.inr a => Sum.inl a

lemma dualIndex_dualIndex₂ (i : RankFourIndex) : dualIndex (dualIndex i) = i := by cases i <;> rfl

lemma splitForm_apply₂ (k j : RankFourIndex) : Sfm F k j = if k = dualIndex j then 1 else 0 := by
  rcases k with k | k <;> rcases j with j | j <;> simp [Sfm, dualIndex, Matrix.one_apply]

lemma skew_of_uni (G : Matrix RankFourIndex RankFourIndex F) (hG : (G.map (cmConj F))ᵀ * Sfm F * G = Sfm F)
    (hE : (G - 1) * (G - 1) = 0) : ((G - 1).map (cmConj F))ᵀ * Sfm F = -(Sfm F * (G - 1)) := by
  set E := G - 1 with hEd
  have hGE : G = 1 + E := by rw [hEd]; abel
  have hc : (G.map (cmConj F))ᵀ = 1 + (E.map (cmConj F))ᵀ := by
    rw [hGE, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), transpose_add, transpose_one]
  rw [hc, hGE] at hG
  have h1 : (E.map (cmConj F))ᵀ * Sfm F * (1 + E) = -(Sfm F * E) := by
    have e : (1 + (E.map (cmConj F))ᵀ) * Sfm F * (1 + E) =
        (Sfm F + Sfm F * E) + (E.map (cmConj F))ᵀ * Sfm F * (1 + E) := by noncomm_ring
    rw [e] at hG
    calc _ = Sfm F - (Sfm F + Sfm F * E) := eq_sub_of_add_eq' hG
      _ = -(Sfm F * E) := by abel
  have h2 : (1 + E) * (1 - E) = 1 := by
    rw [show (1 + E) * (1 - E) = 1 - E * E by noncomm_ring, hE, sub_zero]
  calc (E.map (cmConj F))ᵀ * Sfm F = (E.map (cmConj F))ᵀ * Sfm F * ((1 + E) * (1 - E)) := by
        rw [h2, Matrix.mul_one]
    _ = ((E.map (cmConj F))ᵀ * Sfm F * (1 + E)) * (1 - E) := by simp only [Matrix.mul_assoc]
    _ = -(Sfm F * E) := by
        rw [h1, show -(Sfm F * E) * (1 - E) = -(Sfm F * E) + Sfm F * (E * E) by noncomm_ring, hE,
          Matrix.mul_zero, add_zero]

lemma skew_conj (g : GL RankFourIndex F) (hg : IsUni g) (E : Matrix RankFourIndex RankFourIndex F)
    (hsk : (E.map (cmConj F))ᵀ * Sfm F = -(Sfm F * E)) :
    ((g⁻¹.val * E * g.val).map (cmConj F))ᵀ * Sfm F = -(Sfm F * (g⁻¹.val * E * g.val)) := by
  have hg' : (g.val.map (cmConj F))ᵀ * Sfm F * g.val = Sfm F := hg
  have hinv : ((g⁻¹.val).map (cmConj F))ᵀ * (g.val.map (cmConj F))ᵀ = 1 := by
    rw [← transpose_mul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _), transpose_one]
  have hgi : ((g⁻¹.val).map (cmConj F))ᵀ * Sfm F = Sfm F * g.val := by
    calc ((g⁻¹.val).map (cmConj F))ᵀ * Sfm F
        = ((g⁻¹.val).map (cmConj F))ᵀ * ((g.val.map (cmConj F))ᵀ * Sfm F * g.val) := by rw [hg']
      _ = (((g⁻¹.val).map (cmConj F))ᵀ * (g.val.map (cmConj F))ᵀ) * Sfm F * g.val := by
          simp only [Matrix.mul_assoc]
      _ = Sfm F * g.val := by rw [hinv, Matrix.one_mul]
  have hgs : (g.val.map (cmConj F))ᵀ * Sfm F = Sfm F * g⁻¹.val := by
    calc (g.val.map (cmConj F))ᵀ * Sfm F = (g.val.map (cmConj F))ᵀ * Sfm F * (g.val * g⁻¹.val) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = Sfm F * g⁻¹.val := by rw [← Matrix.mul_assoc, hg']
  rw [Matrix.map_mul, Matrix.map_mul, transpose_mul, transpose_mul]
  calc (g.val.map (cmConj F))ᵀ * ((E.map (cmConj F))ᵀ * ((g⁻¹.val).map (cmConj F))ᵀ) * Sfm F
      = (g.val.map (cmConj F))ᵀ * ((E.map (cmConj F))ᵀ * (((g⁻¹.val).map (cmConj F))ᵀ * Sfm F)) := by
        simp only [Matrix.mul_assoc]
    _ = (g.val.map (cmConj F))ᵀ * (((E.map (cmConj F))ᵀ * Sfm F) * g.val) := by
        rw [hgi, Matrix.mul_assoc]
    _ = -(((g.val.map (cmConj F))ᵀ * Sfm F) * E * g.val) := by
        rw [hsk]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = _ := by rw [hgs]; simp only [Matrix.mul_assoc]


lemma splitForm_apply_dual (i k : RankFourIndex) : Sfm F i k = if k = dualIndex i then 1 else 0 := by
  rcases k with k | k <;> rcases i with i | i <;> simp [Sfm, dualIndex, Matrix.one_apply, eq_comm]

lemma eq_opp_iff (i k : RankFourIndex) : i = dualIndex k ↔ k = dualIndex i := by
  constructor <;> rintro rfl <;> rw [dualIndex_dualIndex₂]

lemma wt_opp (one : Bool) (j : RankFourIndex) : wtW one (dualIndex j) = -wtW one j := by
  rcases j with j | j <;> cases one <;> fin_cases j <;> simp [wtW, dualIndex]

lemma apply_eq_zero_of_mem_standardCusp (one : Bool) {v : RankFourIndex → F} (hv : v ∈ standardIsotropicSubspace₂ F one) (i : RankFourIndex) (hi : wtW one i ≠ 1) : v i = 0 := by
  have h0 : i ≠ Sum.inl 0 := by rintro rfl; simp [wtW] at hi
  have h1 : one = false → i ≠ Sum.inl 1 := by rintro rfl rfl; simp [wtW] at hi
  unfold standardIsotropicSubspace₂ at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    cases one
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [h0, h1 rfl]
    · simp only [↓reduceIte, Set.mem_singleton_iff] at hx
      subst hx; simp [h0]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

lemma ent_wt (one : Bool) (E' : Matrix RankFourIndex RankFourIndex F) (hsk : (E'.map (cmConj F))ᵀ * Sfm F = -(Sfm F * E'))
    (hW : ∀ v, E' *ᵥ v ∈ standardIsotropicSubspace₂ F one) (i j : RankFourIndex) (h : E' i j ≠ 0) : wtW one i = 1 ∧ wtW one j = -1 := by
  have hrow : ∀ i j, E' i j ≠ 0 → wtW one i = 1 := by
    intro i j h; by_contra hc
    have := apply_eq_zero_of_mem_standardCusp one (hW (Pi.single j 1)) i hc
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at this
    exact h this
  have hskE : ∀ i j, cmConj F (E' (dualIndex j) i) = -(E' (dualIndex i) j) := by
    intro i j
    have := congrFun (congrFun hsk i) j
    simpa [Matrix.mul_apply, splitForm_apply₂, eq_opp_iff, Finset.sum_ite_eq', Matrix.neg_apply] using this
  refine ⟨hrow i j h, ?_⟩
  have e := hskE (dualIndex i) j
  rw [dualIndex_dualIndex₂] at e
  have hne : E' (dualIndex j) (dualIndex i) ≠ 0 := by
    intro h0; rw [h0, map_zero] at e; exact h (neg_eq_zero.1 e.symm)
  have := hrow _ _ hne
  rw [wt_opp] at this; omega

lemma diag_E (one : Bool) (T : ℕ) (hT : 1 ≤ T) (E' : Matrix RankFourIndex RankFourIndex F)
    (hsk : (E'.map (cmConj F))ᵀ * Sfm F = -(Sfm F * E')) (hW : ∀ v, E' *ᵥ v ∈ standardIsotropicSubspace₂ F one) :
    diagonal (fun i => (T : F) ^ wtW one i) * E' = ((T : F) ^ 2) • (E' * diagonal (fun i => (T : F) ^ wtW one i)) := by
  have hT0 : (T : F) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : E' i j = 0
  · simp [h]
  · obtain ⟨hi, hj⟩ := ent_wt one E' hsk hW i j h
    rw [hi, hj, zpow_one, _root_.zpow_neg, zpow_one]; field_simp

theorem lev_mul_E (g : GL RankFourIndex F) (hg : IsUni g) (one : Bool) (T : ℕ) (hT : 1 ≤ T) (E : Matrix RankFourIndex RankFourIndex F)
    (hsk : (E.map (cmConj F))ᵀ * Sfm F = -(Sfm F * E)) (hW : ∀ v, E *ᵥ v ∈ cuspSubspace₂ g one) :
    leviMatrix₂ g one T * E = ((T : F) ^ 2) • (E * leviMatrix₂ g one T) := by
  set E' := g⁻¹.val * E * g.val with hE'
  have hgg : g⁻¹.val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hgg' : g.val * g⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hE : E = g.val * E' * g⁻¹.val := by
    rw [hE', show g.val * (g⁻¹.val * E * g.val) * g⁻¹.val = (g.val * g⁻¹.val) * E * (g.val * g⁻¹.val) by
      simp only [Matrix.mul_assoc], hgg', Matrix.one_mul, Matrix.mul_one]
  have hW' : ∀ v, E' *ᵥ v ∈ standardIsotropicSubspace₂ F one := by
    intro v
    obtain ⟨x, hx, hxv⟩ := Submodule.mem_map.1 (hW (g.val *ᵥ v))
    simp only [Matrix.mulVecLin_apply] at hxv
    have : E' *ᵥ v = x := by
      rw [hE', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hxv, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec]
    rw [this]; exact hx
  have hD := diag_E one T hT E' (skew_conj g hg E hsk) hW'
  have key : ∀ X : Matrix RankFourIndex RankFourIndex F, g⁻¹.val * (g.val * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hgg, Matrix.one_mul]
  calc leviMatrix₂ g one T * E = g.val * (diagonal (fun i => (T : F) ^ wtW one i) * E') * g⁻¹.val := by
        rw [leviMatrix₂, hE]; simp only [Matrix.mul_assoc, key]
    _ = ((T : F) ^ 2) • (g.val * (E' * diagonal (fun i => (T : F) ^ wtW one i)) * g⁻¹.val) := by
        rw [hD, Matrix.mul_smul, Matrix.smul_mul]
    _ = ((T : F) ^ 2) • (E * leviMatrix₂ g one T) := by
        rw [leviMatrix₂, hE]; simp only [Matrix.mul_assoc, key]

end DiscMaximumDecay
end UniformisedCompactification
end
end
section
open Complex Filter Topology Function Metric Set Asymptotics
noncomputable section
namespace UniformisedCompactification
namespace DiscMaximumDecay

lemma growth_lim (C : ℝ) (N : ℕ) :
    Tendsto (fun y : ℝ => C * y ^ N * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 2 * Real.pi * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp h1
  have h3 := h2.const_mul (C * ((2 * Real.pi) ^ N)⁻¹)
  rw [mul_zero] at h3
  refine Tendsto.congr (fun y => ?_) h3
  simp only [comp_apply]
  rw [mul_pow, show -(2 * Real.pi * y) = -2 * Real.pi * y by ring]
  field_simp
  ring

theorem ray_van (ψ : ℂ → ℂ) (hper : ∀ w, ψ (w + 1) = ψ w) (hd : DifferentiableOn ℂ ψ {w | 0 < w.im})
    (C : ℝ) (N : ℕ) (hg : ∀ w, 1 ≤ w.im → ‖ψ w‖ ≤ C * w.im ^ N)
    (hray : Tendsto (fun y : ℝ => ψ (y * I)) atTop (𝓝 0)) : Tendsto ψ (comap im atTop) (𝓝 0) := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  set G := CuspFunctionPeriodOne ψ with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1 \ {0}) := by
    intro q hq
    have hq0 : q ≠ 0 := hq.2
    have hz : Periodic.qParam 1 (Periodic.invQParam 1 q) = q := Periodic.qParam_right_inv one_ne_zero hq0
    have him : 0 < (Periodic.invQParam 1 q).im := by
      have := (norm_q_lt 0 (Periodic.invQParam 1 q)).1
      simp only [mul_zero, Real.exp_zero, neg_zero] at this
      apply this; rw [hz]; simpa using hq.1
    have := Periodic.differentiableAt_cuspFunction one_ne_zero (periodic_one_of_add_one hper) (hd.differentiableAt (hopen.mem_nhds him))
    rw [hz] at this; exact this.differentiableWithinAt
  have hy : Tendsto (fun q => (Periodic.invQParam 1 q).im) (𝓝[≠] 0) atTop :=
    tendsto_comap_iff.1 (Periodic.invQParam_tendsto one_pos)
  have hbd : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖G q * q‖ ≤ C * (Periodic.invQParam 1 q).im ^ N *
      Real.exp (-2 * Real.pi * (Periodic.invQParam 1 q).im) := by
    filter_upwards [self_mem_nhdsWithin, hy.eventually (eventually_ge_atTop 1)] with q hq0 hq1
    have hz : Periodic.qParam 1 (Periodic.invQParam 1 q) = q := Periodic.qParam_right_inv one_ne_zero hq0
    rw [norm_mul, show G q = ψ (Periodic.invQParam 1 q) from Periodic.cuspFunction_eq_of_nonzero _ _ hq0]
    have hqn : ‖q‖ = Real.exp (-2 * Real.pi * (Periodic.invQParam 1 q).im) := by
      conv_lhs => rw [← hz]
      rw [Periodic.norm_qParam, div_one]
    rw [hqn]
    exact mul_le_mul_of_nonneg_right (hg _ hq1) (Real.exp_pos _).le
  have hlim1 : Tendsto (fun q => G q * q) (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero_norm' hbd ((growth_lim C N).comp hy)
  have hlim2 : Tendsto (fun q : ℂ => G 0 * q) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun q : ℂ => G 0 * q) (𝓝 0) (𝓝 (G 0 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact tendsto_nhdsWithin_of_tendsto_nhds this
  have ho : (fun q => G q - G 0) =o[𝓝[≠] (0 : ℂ)] fun q => (q - 0)⁻¹ := by
    rw [isLittleO_iff_tendsto']
    · refine ((hlim1.sub hlim2).congr' ?_).trans (by rw [sub_zero])
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [sub_zero, div_inv_eq_mul]; ring
    · filter_upwards [self_mem_nhdsWithin] with q hq h
      simp at h; exact absurd h hq
  have hGd' := differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds 0 one_pos) hGd ho
  rw [hG, ← Periodic.cuspFunction_zero_eq_limUnder_nhds_ne, update_eq_self] at hGd'
  have hcont : ContinuousAt G 0 := (hGd'.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have hq : Tendsto (Periodic.qParam 1) (comap im atTop) (𝓝 0) :=
    (Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds
  have hψG : ∀ w, ψ w = G (Periodic.qParam 1 w) := fun w => (Periodic.eq_cuspFunction one_ne_zero (periodic_one_of_add_one hper) w).symm
  have hyI : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_id.congr fun y => by simp)
  have hG0 : G 0 = 0 := by
    have h1 : Tendsto (fun y : ℝ => ψ (y * I)) atTop (𝓝 (G 0)) := by
      simp only [hψG]; exact hcont.tendsto.comp (hq.comp hyI)
    exact tendsto_nhds_unique h1 hray
  have := hcont.tendsto.comp hq
  rw [hG0] at this
  exact this.congr fun w => (hψG w).symm

end DiscMaximumDecay
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem decArc_of (hD : TDecay) (hMon : DiscMonodromyDichotomy₂ F) (hP : UnipotentDiscEstimates F) : TDecArcU F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  obtain ⟨κ, hκ, hP'⟩ := hP
  refine ⟨4 * Real.pi * κ, by positivity, ?_⟩
  intro Γ Λ n hA k f hf hG hV Zf c γ harc hγ g one T hg hT hW
  obtain ⟨b, C, c', y₀, hu⟩ := hP' Γ Λ n hA k f hf hG hV Zf c γ harc hγ g one T hg hT hW
  have hE : (γ.1.val - 1) * (γ.1.val - 1) = 0 := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1.2.1
  refine ⟨max C 0 * Real.exp (4 * Real.pi * b), c', max y₀ (max (c + 1) 1), fun u hu1 hu2 => ?_⟩
  have hy₀ : y₀ ≤ u.im := le_trans (le_max_left _ _) hu1
  have hyc : c < u.im := by linarith [le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu1)]
  have hy1 : 1 ≤ u.im := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu1)
  obtain ⟨hY, hneg, hbd, hlim⟩ := hu u hy₀ hu2
  set Y := κ * (T : ℝ) ^ 2 * u.im - b with hYdef
  set Φ := DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u with hΦ
  have hp : 0 < petF (Zf u) ^ k := pow_pos (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ (harc.neg u hyc)) k
  set M := Real.sqrt (max C 0 * u.im ^ c' / petF (Zf u) ^ k) with hM
  let ψ : ℂ → ℂ := fun w => if -Y ≤ w.im then f (Φ w) else 0
  have hψ : ∀ w, -Y ≤ w.im → ψ w = f (Φ w) := fun w h => if_pos h
  set P := actF (leviMatrix₂ g one T) (Zf u) with hP
  set Q : Frame₃ F := fun pl => (γ.1.val - 1).map pl.embedding * actF (leviMatrix₂ g one T) (Zf u) pl with hQ
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => DiscMaximumDecay.arcFr_eq _ _ _ _ _
  have hcomp : ContinuousOn (fun w => f (Φ w)) {w : ℂ | -Y ≤ w.im} :=
    (DiscMaximumDecay.cont_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w hw).congr fun w _ => by rw [hΦe]
  have hdec := hD ψ Y M hY
    (fun w => by
      by_cases h : -Y ≤ w.im
      · have h' : -Y ≤ (w + 1).im := by simpa using h
        rw [hψ w h, hψ _ h', hΦ, DiscMaximumDecay.arcFr_succ _ _ hE]
        have e1 : (1 : Matrix RankFourIndex RankFourIndex F) + (γ.1.val - 1) = (γ : GL RankFourIndex F).val := by abel
        rw [e1]; exact hf.inv _ γ.2 _ (hneg w h)
      · have h' : ¬ -Y ≤ (w + 1).im := by simpa using h
        simp only [ψ, if_neg h, if_neg h'])
    (by
      refine DifferentiableOn.congr (f := fun w => f (Φ w)) ?_ fun w hw => hψ w (le_of_lt hw)
      exact (DiscMaximumDecay.comp_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w (le_of_lt hw)).congr
        fun w _ => by rw [hΦe])
    (hcomp.congr fun w hw => hψ w hw)
    (fun w hw => by
      rw [hψ w hw.ge, hM]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hp]
      exact le_trans (hbd w hw) (by gcongr; exact le_max_left _ _))
    (by
      refine hlim.congr' ?_
      have : ∀ᶠ w in comap Complex.im atTop, -Y ≤ w.im := tendsto_comap.eventually (eventually_ge_atTop (-Y))
      exact this.mono fun w hw => (hψ w hw).symm)
    0 (by simp; linarith)
  rw [hψ 0 (by simp; linarith), hΦ, DiscMaximumDecay.arcFr_zero] at hdec
  simp only [Complex.zero_im, zero_add] at hdec
  have hM2 : M ^ 2 = max C 0 * u.im ^ c' / petF (Zf u) ^ k :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)) hp.le)
  have hsq : ‖f (actF (leviMatrix₂ g one T) (Zf u))‖ ^ 2 ≤ (M * Real.exp (-2 * Real.pi * Y)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdec 2
  have hexp : Real.exp (-2 * Real.pi * Y) ^ 2 =
      Real.exp (4 * Real.pi * b) * Real.exp (-(4 * Real.pi * κ) * (T : ℝ) ^ 2 * u.im) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hYdef]; ring_nf
  calc ‖f (actF (leviMatrix₂ g one T) (Zf u))‖ ^ 2 * petF (Zf u) ^ k
      ≤ (M * Real.exp (-2 * Real.pi * Y)) ^ 2 * petF (Zf u) ^ k := by gcongr
    _ = M ^ 2 * petF (Zf u) ^ k * Real.exp (-2 * Real.pi * Y) ^ 2 := by ring
    _ = _ := by rw [hM2, div_mul_cancel₀ _ hp.ne', hexp]; ring

theorem uniformArcDecay_of_arcEstimates (_hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (_hWitt : WittIsotropicSubspaceIsCusp₂ F) (_hHt : THtInf F) (_hSieg : TSiegA F)
    (hP : UnipotentDiscEstimates F) : TDecArcU F :=
  decArc_of decayA hMon hP

theorem decArcA (hDisc : MajorantGrowthAlongDisc F) (hMon : DiscMonodromyDichotomy₂ F) (hWitt : WittIsotropicSubspaceIsCusp₂ F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hP : UnipotentDiscEstimates F) : TDecArc F := by
  obtain ⟨c₁, hc₁, h⟩ := uniformArcDecay_of_arcEstimates hDisc hMon hWitt hHt hSieg hP
  exact fun Γ Λ n hA => ⟨c₁, hc₁, h Γ Λ n hA⟩

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AutomorphyFactorAction

def szF (f : Frame₃ F → ℂ) (k : ℕ) (Z : Frame₃ F) : ℝ := ‖f Z‖ ^ 2 * petF Z ^ k

lemma peterssonFactor_act_of_isUni {g : GL RankFourIndex F} (hg : IsUni g) (Z : Frame₃ F) : petF (actF g.val Z) = petF Z := by
  unfold petF
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [actF]
  rw [MajorantStandardSequence.form_act _ (MajorantStandardSequence.uni_place hg w)]

lemma peterssonFactor_changeFrame₂ (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) : petF (changeFrame₃ Z h) = petF Z * ‖detProd h‖ ^ 2 := by
  unfold petF detProd
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [changeFrame₃]
  have e : -((Z w * h w)ᴴ * Sfm ℂ * (Z w * h w)) = (h w)ᴴ * (-((Z w)ᴴ * Sfm ℂ * Z w)) * h w := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  have e2 : star (h w).det * (h w).det = ((‖(h w).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  rw [e, det_mul, det_mul, det_conjTranspose]
  have e3 : star (h w).det * (-((Z w)ᴴ * Sfm ℂ * Z w)).det * (h w).det =
      (-((Z w)ᴴ * Sfm ℂ * Z w)).det * (star (h w).det * (h w).det) := by ring
  rw [e3, e2, Complex.re_mul_ofReal]

variable {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n k : ℕ} {f : Frame₃ F → ℂ}

lemma sz_chg (hf : IsHermitianModularForm Γ k f) {Z : Frame₃ F} (hZ : IsNeg Z) {h : PlacewiseMatrixTwo F} (hh : detProd h ≠ 0) :
    szF f k (changeFrame₃ Z h) = szF f k Z := by
  have e := hf.hom Z h hZ hh
  unfold szF
  rw [peterssonFactor_changeFrame₂, ← e, norm_mul, norm_pow]
  ring

lemma sz_act (hA : Arith Γ Λ n) (hf : IsHermitianModularForm Γ k f) {γ : GL RankFourIndex F} (hγ : γ ∈ Γ) {Z : Frame₃ F} (hZ : IsNeg Z) :
    szF f k (actF γ.val Z) = szF f k Z := by
  unfold szF
  rw [hf.inv γ hγ Z hZ, peterssonFactor_act_of_isUni (hA.uni γ hγ)]

lemma sz_pow (e : ℕ) (Z : Frame₃ F) : szF (fun Z => f Z ^ e) (k * e) Z = szF f k Z ^ e := by
  unfold szF
  rw [norm_pow]
  ring

lemma sz_nonneg {Z : Frame₃ F} (hZ : IsNeg Z) : 0 ≤ szF f k Z := by
  have := DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hZ
  unfold szF
  positivity

lemma modularForm_pow (hf : IsHermitianModularForm Γ k f) (e : ℕ) : IsHermitianModularForm Γ (k * e) (fun Z => f Z ^ e) := by
  letI : NormedAddCommGroup (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedSpace
  refine ⟨hf.hol.pow e, fun Z h hZ hd => ?_, fun γ hγ Z hZ => ?_⟩
  · have := hf.hom Z h hZ hd
    rw [← this, mul_pow, pow_mul]
  · rw [hf.inv γ hγ Z hZ]

lemma mod_pow (hf : HasModerateGrowth₂ Λ k f) (e : ℕ) : HasModerateGrowth₂ Λ (k * e) (fun Z => f Z ^ e) := by
  obtain ⟨C, c, hb⟩ := hf
  refine ⟨C ^ e, c * e, fun Z hZ H hH hv => ?_⟩
  have h1 := hb Z hZ H hH hv
  have h0 : 0 ≤ ‖f Z‖ ^ 2 * petF Z ^ k := sz_nonneg hZ
  calc ‖f Z ^ e‖ ^ 2 * petF Z ^ (k * e) = (‖f Z‖ ^ 2 * petF Z ^ k) ^ e := by rw [norm_pow]; ring
    _ ≤ (C * H ^ c) ^ e := pow_le_pow_left₀ h0 h1 e
    _ = C ^ e * H ^ (c * e) := by
      rw [mul_pow, ← Real.rpow_natCast (H ^ c) e, ← Real.rpow_mul (by linarith)]

lemma hasBoundaryValuesOnFrames_pow (hf : HasBoundaryValuesOnFrames f) (e : ℕ) : HasBoundaryValuesOnFrames (fun Z => f Z ^ e) := fun g hg => by
  obtain ⟨v, hd, ht⟩ := hf g hg
  exact ⟨fun b => v b ^ e, hd.pow e, fun ζ δ h => (ht ζ δ h).pow e⟩

lemma peterssonFactor_standardFrame₂ (ζ : PlacewiseMatrixTwo F) : petF (standardFrame₂ ζ) = ∏ w, (-(ζ w + (ζ w)ᴴ)).det.re := by
  unfold petF
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [standardFrame₂]
  rw [MajorantStandardSequence.std_form]

lemma det_re (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (-(M + Mᴴ)).det.re = 4 * (M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1 + star (M 1 0)) := by
  rw [det_fin_two]
  simp [conjTranspose_apply, Complex.normSq_apply]
  ring

lemma eventually_one_le_det_klingen {ζ : ℕ → PlacewiseMatrixTwo F} {z : InfinitePlace F → ℂ} (h : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) :
    ∀ᶠ m in atTop, 1 ≤ (-(ζ m w + (ζ m w)ᴴ)).det.re := by
  obtain ⟨C, hC⟩ := h.bdd
  have hz := h.neg w
  set r := -(z w).re / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have h1 : ∀ᶠ m in atTop, (ζ m w 1 1).re < -r := by
    have t := (Complex.continuous_re.tendsto (z w)).comp (h.lim w)
    exact t.eventually (gt_mem_nhds (by rw [hr]; linarith))
  have h2 := (h.top w).eventually (eventually_le_atBot (-((4 * (2 * C) ^ 2 + 1) / (4 * r))))
  filter_upwards [h1, h2] with m a1 a2
  obtain ⟨b1, b2, -⟩ := hC m w
  rw [det_re]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans b1
  have hn : Complex.normSq (ζ m w 0 1 + star (ζ m w 1 0)) ≤ (2 * C) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    have : ‖ζ m w 0 1 + star (ζ m w 1 0)‖ ≤ 2 * C := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]; linarith
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  set T := (4 * (2 * C) ^ 2 + 1) / (4 * r) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hTr : T * (4 * r) = 4 * (2 * C) ^ 2 + 1 := by rw [hT]; field_simp
  have h3 : T * r ≤ (-(ζ m w 0 0).re) * (-(ζ m w 1 1).re) :=
    mul_le_mul (by linarith) (by linarith) hr0.le (by linarith)
  nlinarith

lemma eventually_one_le_det_siegel {ζ : ℕ → PlacewiseMatrixTwo F} (h : IsSiegelStandardSeq ζ) (w : InfinitePlace F) :
    ∀ᶠ m in atTop, 1 ≤ (-(ζ m w + (ζ m w)ᴴ)).det.re := by
  filter_upwards [h.top w 1] with m hm
  set M := ζ m w
  set M' : Matrix (Fin 2) (Fin 2) ℂ := M + (1 / 2 : ℂ) • 1 with hM'
  have e : -(M + Mᴴ) - (((1 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = -(M' + M'ᴴ) := by
    rw [hM']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply] <;> ring_nf
  rw [e] at hm
  have d0 : 0 < ((-(M' + M'ᴴ)) 0 0).re := (Complex.lt_def.1 (hm.diag_pos (i := 0))).1
  have d1 : 0 < ((-(M' + M'ᴴ)) 1 1).re := (Complex.lt_def.1 (hm.diag_pos (i := 1))).1
  have dd : 0 < (-(M' + M'ᴴ)).det.re := (Complex.lt_def.1 hm.det_pos).1
  rw [MajorantStandardSequence.diag_re] at d0 d1
  rw [det_re] at dd
  rw [det_re]
  have a0 : (M' 0 0).re = (M 0 0).re + 1 / 2 := by simp [hM']
  have a1 : (M' 1 1).re = (M 1 1).re + 1 / 2 := by simp [hM']
  have a2 : M' 0 1 = M 0 1 := by simp [hM']
  have a3 : M' 1 0 = M 1 0 := by simp [hM']
  rw [a0] at d0
  rw [a1] at d1
  rw [a0, a1, a2, a3] at dd
  nlinarith

lemma eventually_one_le_peterssonFactor₂ {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) : ∀ᶠ m in atTop, 1 ≤ petF (standardFrame₂ (ζ m)) := by
  have hp : ∀ w, ∀ᶠ m in atTop, 1 ≤ (-(ζ m w + (ζ m w)ᴴ)).det.re := by
    cases δ with
    | some z => exact eventually_one_le_det_klingen h
    | none => exact eventually_one_le_det_siegel h
  filter_upwards [eventually_all.2 hp] with m hm
  rw [peterssonFactor_standardFrame₂]
  calc (1 : ℝ) = ∏ _w : InfinitePlace F, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => hm w)

end AutomorphyFactorAction
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AutomorphyFactorAction

lemma countable_field : Countable F := by
  have e := (Module.finBasis ℚ F).equivFun
  exact e.toEquiv.injective.countable

lemma countable_pairs : Countable (Matrix RankFourIndex (Fin 2) F × ℕ) := by
  have : Countable F := countable_field
  have : Countable (Matrix RankFourIndex (Fin 2) F) := inferInstanceAs (Countable (RankFourIndex → Fin 2 → F))
  infer_instance

lemma act_std_cont (g : Matrix RankFourIndex RankFourIndex F) : Continuous (fun ζ : PlacewiseMatrixTwo F => actF g (standardFrame₂ ζ)) := by
  refine continuous_pi fun w => ?_
  simp only [actF, standardFrame₂]
  refine continuous_const.matrix_mul ?_
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · simp only [fromRows_apply_inl]
    exact (continuous_apply_apply i j).comp (continuous_apply w)
  · simpa using continuous_const

lemma continuous_peterssonFactor₂ : Continuous (petF : Frame₃ F → ℝ) := by
  unfold petF
  refine continuous_finsetProd _ fun w _ => Complex.continuous_re.comp (Continuous.matrix_det ?_)
  exact ((((continuous_apply w).matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
    (continuous_apply w)).neg

variable {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ}

lemma seq_red {G₀ : Finset (GL RankFourIndex F)} {𝔖 : Set (PlacewiseMatrixTwo F)} (hS : IsSieg Γ G₀ 𝔖) {Zs : ℕ → Frame₃ F}
    (hZ : ∀ m, IsNeg (Zs m)) :
    ∃ (g : GL RankFourIndex F) (ζ : ℕ → PlacewiseMatrixTwo F) (θ : ℕ → ℕ), g ∈ G₀ ∧ StrictMono θ ∧
      (∀ m, ∃ γ ∈ Γ, ∃ h, detProd h ≠ 0 ∧ actF γ.val (Zs (θ m)) = changeFrame₃ (actF g.val (standardFrame₂ (ζ m))) h) ∧
      (∀ m, InDom (ζ m)) ∧ ((∃ ζ₀, InDom ζ₀ ∧ Tendsto ζ atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardSeq ζ δ) := by
  choose γ hγ g hg ζ hζ h hh e using fun m => hS.cov (Zs m) (hZ m)
  have hfr : ∃ g₀ ∈ G₀, ∃ᶠ m in atTop, g m = g₀ := by
    by_contra hc
    push Not at hc
    have h1 : ∀ᶠ m in atTop, ∀ g₀ ∈ G₀, g m ≠ g₀ :=
      (Filter.eventually_all_finset G₀).2 fun g₀ h₀ => by simpa using hc g₀ h₀
    obtain ⟨m, hm⟩ := h1.exists
    exact hm _ (hg m) rfl
  obtain ⟨g₀, hg₀, hf⟩ := hfr
  obtain ⟨θ₁, hθ₁, hs₁⟩ := extraction_of_frequently_atTop hf
  obtain ⟨φ, hφ, halt⟩ := hS.sub (ζ ∘ θ₁) fun m => hζ _
  refine ⟨g₀, ζ ∘ θ₁ ∘ φ, θ₁ ∘ φ, hg₀, hθ₁.comp hφ, fun m => ?_, fun m => hS.dom _ (hζ _), halt⟩
  refine ⟨γ (θ₁ (φ m)), hγ _, h (θ₁ (φ m)), hh _, ?_⟩
  have := e (θ₁ (φ m))
  rw [hs₁] at this
  exact this

theorem low_exists {G₀ : Finset (GL RankFourIndex F)} {𝔖 : Set (PlacewiseMatrixTwo F)} (hA : Arith Γ Λ n) (hS : IsSieg Γ G₀ 𝔖)
    (hE : ∀ L, IsSemi L → ∀ k, IsWt k → IsHermitianModularForm Γ k (poincareEisenstein Γ L k)) (hNz : TNz F) (hNzI : InteriorNonvanishingSeparation₂ F) :
    ∃ (S : Finset (Matrix RankFourIndex (Fin 2) F × ℕ)) (c : ℝ), 0 < c ∧ (∀ p ∈ S, IsSemi p.1 ∧ IsWt p.2) ∧
      ∀ Z, IsNeg Z → ∃ p ∈ S, c ≤ szF (poincareEisenstein Γ p.1 p.2) p.2 Z := by
  classical
  have := countable_pairs (F := F)
  obtain ⟨e, he⟩ := exists_surjective_nat (Matrix RankFourIndex (Fin 2) F × ℕ)
  by_contra hcon
  push Not at hcon
  let Sn : ℕ → Finset (Matrix RankFourIndex (Fin 2) F × ℕ) := fun N =>
    ((Finset.range N).image e).filter (fun p => IsSemi p.1 ∧ IsWt p.2)
  have step : ∀ N : ℕ, ∃ Z, IsNeg Z ∧ ∀ p ∈ Sn N, szF (poincareEisenstein Γ p.1 p.2) p.2 Z < 1 / ((N : ℝ) + 1) :=
    fun N => hcon (Sn N) (1 / ((N : ℝ) + 1)) (by positivity) (fun p hp => (Finset.mem_filter.1 hp).2)
  choose Zs hZ hsm using step
  obtain ⟨g, ζ, θ, hg, hθ, hrel, hdom, halt⟩ := seq_red hS hZ
  have hgU := hS.uni g hg
  have hW : ∀ m, IsNeg (actF g.val (standardFrame₂ (ζ m))) := fun m => MajorantStandardSequence.act_neg hgU (MajorantStandardSequence.std_neg (hdom m))
  have hto : ∀ L k, IsSemi L → IsWt k →
      Tendsto (fun m => szF (poincareEisenstein Γ L k) k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0) := by
    intro L k h1 h2
    obtain ⟨j, hj⟩ := he (L, k)
    have hmf := hE L h1 k h2
    have hbd : ∀ m, j < m → szF (poincareEisenstein Γ L k) k (actF g.val (standardFrame₂ (ζ m))) ≤ 1 / ((m : ℝ) + 1) := by
      intro m hm
      obtain ⟨γ, hγ, h, hh, e1⟩ := hrel m
      have e2 : szF (poincareEisenstein Γ L k) k (actF g.val (standardFrame₂ (ζ m))) = szF (poincareEisenstein Γ L k) k (Zs (θ m)) := by
        rw [← sz_chg hmf (hW m) hh, ← e1, sz_act hA hmf hγ (hZ _)]
      rw [e2]
      have hjm : j < θ m := lt_of_lt_of_le hm (hθ.id_le m)
      have hmem : (L, k) ∈ Sn (θ m) :=
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjm, hj⟩, h1, h2⟩
      refine (hsm (θ m) _ hmem).le.trans ?_
      have : (m : ℝ) ≤ θ m := by exact_mod_cast hθ.id_le m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine squeeze_zero' (Eventually.of_forall fun m => sz_nonneg (hW m)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop j] with m hm using hbd m hm
  rcases halt with ⟨ζ₀, hd₀, ht⟩ | ⟨δ, hδ⟩
  · have hW₀ : IsNeg (actF g.val (standardFrame₂ ζ₀)) := MajorantStandardSequence.act_neg hgU (MajorantStandardSequence.std_neg hd₀)
    have hWt : Tendsto (fun m => actF g.val (standardFrame₂ (ζ m))) atTop (𝓝 (actF g.val (standardFrame₂ ζ₀))) :=
      ((act_std_cont g.val).tendsto ζ₀).comp ht
    obtain ⟨⟨L, hL, k₀, hk⟩, -⟩ := hNzI Γ Λ n hA _ hW₀
    have hkw : IsWt (2 * (k₀ + 7)) := ⟨even_two_mul _, by omega⟩
    have hne := hk _ (by omega) hkw
    have hmf := hE L hL _ hkw
    have h1 : Tendsto (fun m => poincareEisenstein Γ L (2 * (k₀ + 7)) (actF g.val (standardFrame₂ (ζ m)))) atTop
        (𝓝 (poincareEisenstein Γ L (2 * (k₀ + 7)) (actF g.val (standardFrame₂ ζ₀)))) :=
      (hmf.hol.continuousOn _ hW₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hWt, Eventually.of_forall hW⟩)
    have h2 := (h1.norm.pow 2).mul (((continuous_peterssonFactor₂.tendsto _).comp hWt).pow (2 * (k₀ + 7)))
    have h3 := tendsto_nhds_unique h2 (hto L _ hL hkw)
    have h4 := DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hW₀
    have h5 : 0 < ‖poincareEisenstein Γ L (2 * (k₀ + 7)) (actF g.val (standardFrame₂ ζ₀))‖ := norm_pos_iff.2 hne
    have h6 := mul_pos (pow_pos h5 2) (pow_pos h4 (2 * (k₀ + 7)))
    linarith
  · obtain ⟨L, k₀, hL, -, hk⟩ := hNz Γ Λ n hA g hgU ζ δ hδ
    have hkw : IsWt (2 * (k₀ + 7)) := ⟨even_two_mul _, by omega⟩
    refine hk _ (by omega) hkw ?_
    have h1 : Tendsto (fun m => ‖poincareEisenstein Γ L (2 * (k₀ + 7)) (actF g.val (standardFrame₂ (ζ m)))‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ (hto L _ hL hkw)
      filter_upwards [eventually_one_le_peterssonFactor₂ hδ] with m hm
      unfold szF
      rw [peterssonFactor_act_of_isUni hgU]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
    exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using h2)

end AutomorphyFactorAction
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AutomorphyFactorAction

lemma exists_near : ∃ α : F, ∀ w : InfinitePlace F, ‖w.embedding α - Complex.I‖ < 1 / 2 := by
  have hc : ∀ w : InfinitePlace F, w.IsComplex := IsTotallyComplex.isComplex
  let t : InfiniteAdeleRing F := fun v =>
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (hc v)).symm Complex.I
  let U : Set (InfiniteAdeleRing F) :=
    {x | ∀ v, ‖InfinitePlace.Completion.extensionEmbedding v (x v) - Complex.I‖ < 1 / 2}
  have hU : IsOpen U := by
    have : U = ⋂ v, {x | ‖InfinitePlace.Completion.extensionEmbedding v (x v) - Complex.I‖ < 1 / 2} := by
      ext x; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun v => isOpen_lt ?_ continuous_const
    have h1 : Continuous fun x : InfiniteAdeleRing F => x v := continuous_apply v
    exact (((InfinitePlace.Completion.isometry_extensionEmbedding v).continuous.comp h1).sub
      continuous_const).norm
  have hne : U.Nonempty := by
    refine ⟨t, fun v => ?_⟩
    have : InfinitePlace.Completion.extensionEmbedding v (t v) = Complex.I :=
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (hc v)).apply_symm_apply Complex.I
    rw [this]
    norm_num
  obtain ⟨y, hy⟩ := (InfiniteAdeleRing.denseRange_algebraMap F).exists_mem_open hU hne
  refine ⟨y, fun w => ?_⟩
  have h := hy w
  simpa [InfiniteAdeleRing.algebraMap_apply] using h

lemma conj_conj (x : F) : cmConj F (cmConj F x) = x := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  apply w.embedding.injective
  rw [MajorantStandardSequence.conj_place, MajorantStandardSequence.conj_place, star_star]

lemma exists_beta : ∃ β : F, cmConj F β = -β ∧ ∀ w : InfinitePlace F, 0 < (w.embedding β).im := by
  obtain ⟨α, hα⟩ := exists_near (F := F)
  refine ⟨α - cmConj F α, ?_, fun w => ?_⟩
  · rw [map_sub, conj_conj]; ring
  · rw [map_sub, MajorantStandardSequence.conj_place, Complex.sub_im, Complex.star_def, Complex.conj_im]
    have h1 := (Complex.abs_im_le_norm _).trans_lt (hα w)
    have h2 := (abs_lt.1 h1).1
    simp only [Complex.sub_im, Complex.I_im] at h2
    linarith

lemma nat_mem {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤)
    (x : RankFourIndex → F) : ∃ t : ℕ, 0 < t ∧ t • x ∈ Λ := by
  obtain ⟨d, hd, hx⟩ := MajorantStandardSequence.lat_mul hs x
  have hI : Ideal.span {d} ≠ ⊥ := by simpa using hd
  have h1 := Ideal.absNorm_mem (Ideal.span {d})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  refine ⟨Ideal.absNorm (Ideal.span {d}), Nat.pos_of_ne_zero (by simpa using hI), ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (𝓞 F), ← hc, mul_smul]
  exact Λ.smul_mem _ hx

lemma exists_scale {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG)
    (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) (A : Matrix RankFourIndex RankFourIndex F) :
    ∃ T : ℕ, 0 < T ∧ ∀ v ∈ Λ, T • (A *ᵥ v) ∈ Λ := by
  classical
  obtain ⟨s, hsp⟩ := hfg
  choose t ht hm using fun x : RankFourIndex → F => nat_mem hs (A *ᵥ x)
  refine ⟨∏ x ∈ s, t x, Finset.prod_pos fun x _ => ht x, fun v hv => ?_⟩
  rw [← hsp] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    have e : (∏ y ∈ s, t y) = (∏ y ∈ s.erase x, t y) * t x := by
      rw [mul_comm, Finset.mul_prod_erase s t hx]
    rw [e, mul_smul]
    exact nsmul_mem (hm x) _
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [mulVec_add, smul_add]
    exact Λ.add_mem ihx ihy
  | smul c x _ ih =>
    rw [mulVec_smul, smul_comm]
    exact Λ.smul_mem _ ih

def TranslationBlock₂ (one : Bool) (β : F) : Matrix (Fin 2) (Fin 2) F := !![β, 0; 0, if one then 0 else β]

def CentralUnipotentMatrix₂ (one : Bool) (β : F) : Matrix RankFourIndex RankFourIndex F := fromBlocks 1 (TranslationBlock₂ one β) 0 1

lemma translationBlock_neg₂ (one : Bool) (β : F) : TranslationBlock₂ one (-β) = -TranslationBlock₂ one β := by
  ext i j; fin_cases i <;> fin_cases j <;> cases one <;> simp [TranslationBlock₂]

lemma translationBlock_nsmul₂ (one : Bool) (T : ℕ) (β : F) : TranslationBlock₂ one (T • β) = T • TranslationBlock₂ one β := by
  ext i j; fin_cases i <;> fin_cases j <;> cases one <;> simp [TranslationBlock₂]

lemma centralUnipotent_mul_neg (one : Bool) (β : F) : CentralUnipotentMatrix₂ one β * CentralUnipotentMatrix₂ one (-β) = 1 := by
  simp [CentralUnipotentMatrix₂, fromBlocks_multiply, translationBlock_neg₂, ← fromBlocks_one]

lemma centralUnipotent_neg_mul (one : Bool) (β : F) : CentralUnipotentMatrix₂ one (-β) * CentralUnipotentMatrix₂ one β = 1 := by
  simp [CentralUnipotentMatrix₂, fromBlocks_multiply, translationBlock_neg₂, ← fromBlocks_one]

def CentralUnipotentUnit₂ (one : Bool) (β : F) : GL RankFourIndex F := ⟨CentralUnipotentMatrix₂ one β, CentralUnipotentMatrix₂ one (-β), centralUnipotent_mul_neg one β, centralUnipotent_neg_mul one β⟩

lemma centralUnipotentUnit_unitary₂ (one : Bool) {β : F} (hβ : cmConj F β = -β) : IsUni (CentralUnipotentUnit₂ one β) := by
  have e : ((CentralUnipotentMatrix₂ one β).map (cmConj F))ᵀ = fromBlocks 1 0 (TranslationBlock₂ one (-β)) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> cases one <;>
      simp [CentralUnipotentMatrix₂, TranslationBlock₂, hβ]
  show ((CentralUnipotentMatrix₂ one β).map (cmConj F))ᵀ * Sfm F * CentralUnipotentMatrix₂ one β = Sfm F
  rw [e]
  simp [CentralUnipotentMatrix₂, Sfm, fromBlocks_multiply, translationBlock_neg₂]

variable {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ}

theorem exists_gamma (hA : Arith Γ Λ n) {g : GL RankFourIndex F} (hg : IsUni g) (one : Bool) :
    ∃ β : F, cmConj F β = -β ∧ (∀ w : InfinitePlace F, 0 < (w.embedding β).im) ∧
      g * CentralUnipotentUnit₂ one β * g⁻¹ ∈ Γ := by
  obtain ⟨β₀, hc, hp⟩ := exists_beta (F := F)
  obtain ⟨m, hm0, hm⟩ := hA.cong
  set A : Matrix RankFourIndex RankFourIndex F := g.val * fromBlocks 0 (TranslationBlock₂ one β₀) 0 0 * g⁻¹.val with hAdef
  obtain ⟨T₀, hT₀, hsc⟩ := exists_scale hA.fg hA.span A
  have hcT : cmConj F ((m * T₀) • β₀) = -((m * T₀) • β₀) := by
    rw [map_nsmul, hc, smul_neg]
  refine ⟨(m * T₀) • β₀, hcT, fun w => ?_, ?_⟩
  · have hpos : 0 < m * T₀ := Nat.mul_pos hm0 hT₀
    have e : (w.embedding ((m * T₀) • β₀)).im = ((m * T₀ : ℕ) : ℝ) * (w.embedding β₀).im := by
      rw [map_nsmul, nsmul_eq_mul]; simp
    rw [e]
    exact mul_pos (by exact_mod_cast hpos) (hp w)
  · refine hm _ (MajorantStandardSequence.uni_prod (MajorantStandardSequence.uni_prod hg (centralUnipotentUnit_unitary₂ one hcT)) (MajorantStandardSequence.uni_inverse hg)) fun v hv => ?_
    refine ⟨T₀ • (A *ᵥ v), hsc v hv, ?_⟩
    have eU : CentralUnipotentMatrix₂ one ((m * T₀) • β₀) = 1 + (m * T₀) • fromBlocks 0 (TranslationBlock₂ one β₀) 0 0 := by
      have e1 : (1 : Matrix RankFourIndex RankFourIndex F) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      rw [CentralUnipotentMatrix₂, translationBlock_nsmul₂, e1, fromBlocks_smul, fromBlocks_add]
      simp
    have eG : (g * CentralUnipotentUnit₂ one ((m * T₀) • β₀) * g⁻¹).val = 1 + (m * T₀) • A := by
      show g.val * CentralUnipotentMatrix₂ one ((m * T₀) • β₀) * g⁻¹.val = _
      rw [eU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, MajorantStandardSequence.val_mul_inv, hAdef]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [eG, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_left, mul_smul]

end AutomorphyFactorAction
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AutomorphyFactorAction

variable {Γ : Subgroup (GL RankFourIndex F)} {k : ℕ} {f : Frame₃ F → ℂ}

lemma per_red {ψ : ℂ → ℂ} (hper : ∀ w, ψ (w + 1) = ψ w) (u : ℂ) :
    ∃ u' : ℂ, ψ u' = ψ u ∧ u'.im = u.im ∧ 0 ≤ u'.re ∧ u'.re ≤ 1 := by
  have hp : Function.Periodic ψ 1 := hper
  refine ⟨u - (⌊u.re⌋ : ℂ), ?_, by simp, ?_, ?_⟩
  · have := hp.sub_zsmul_eq (x := u) ⌊u.re⌋
    simp at this ⊢
    exact this
  · simpa using Int.fract_nonneg u.re
  · have : u.re - ⌊u.re⌋ ≤ 1 := (Int.fract_lt_one u.re).le
    simpa using this

theorem decay_line (hf : IsHermitianModularForm Γ k f) {Z : ℂ → Frame₃ F} {P Q : Frame₃ F} (isAffineOpen_coverInter : ∀ u, Z u = P + u • Q)
    (hneg : ∀ u : ℂ, -1 ≤ u.im → IsNeg (Z u)) {γ : GL RankFourIndex F} (hγ : γ ∈ Γ)
    (hinv : ∀ u, actF γ.val (Z u) = Z (u + 1))
    (hlim : ∀ v : ℕ → ℂ, (∀ m, 0 ≤ (v m).im ∧ 0 ≤ (v m).re ∧ (v m).re ≤ 1) →
      Tendsto (fun m => (v m).im) atTop atTop → Tendsto (fun m => f (Z (v m))) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → ‖f (Z (y * Complex.I))‖ ≤ M * Real.exp (-2 * Real.pi * (y + 1)) := by
  classical
  let ψ : ℂ → ℂ := fun u => if -1 ≤ u.im then f (Z u) else 0
  have hψ : ∀ u : ℂ, -1 ≤ u.im → ψ u = f (Z u) := fun u h => if_pos h
  have hper : ∀ w, ψ (w + 1) = ψ w := by
    intro w
    by_cases h : -1 ≤ w.im
    · have h' : -1 ≤ (w + 1).im := by simpa using h
      rw [hψ _ h', hψ _ h, ← hinv, hf.inv γ hγ _ (hneg w h)]
    · have h' : ¬ -1 ≤ (w + 1).im := by simpa using h
      simp only [ψ, if_neg h, if_neg h']
  have hZP : ∀ w, f (Z w) = f (P + w • Q) := fun w => by rw [isAffineOpen_coverInter]
  have hdiff : DifferentiableOn ℂ ψ {w | -1 < w.im} := by
    have h1 := DiscMaximumDecay.comp_aff f hf.hol P Q {w | -1 < w.im} fun w hw => by
      rw [← isAffineOpen_coverInter]; exact hneg w (le_of_lt hw)
    exact h1.congr fun w hw => by rw [hψ w (le_of_lt hw), hZP]
  have hcont : ContinuousOn ψ {w | -1 ≤ w.im} := by
    have h1 := DiscMaximumDecay.cont_aff f hf.hol P Q {w | -1 ≤ w.im} fun w hw => by
      rw [← isAffineOpen_coverInter]; exact hneg w hw
    exact h1.congr fun w hw => by rw [hψ w hw, hZP]
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ {(-1 : ℝ)}) := isCompact_Icc.reProdIm isCompact_singleton
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := ψ) (hcont.mono fun w hw => by
    have := (Complex.mem_reProdIm.1 hw).2
    exact (le_of_eq (Set.mem_singleton_iff.1 this).symm))
  have hM' : ∀ w : ℂ, w.im = -1 → ‖ψ w‖ ≤ M := by
    intro w hw
    obtain ⟨u', e1, e2, e3, e4⟩ := per_red hper w
    rw [← e1]
    exact hM u' (Complex.mem_reProdIm.2 ⟨⟨e3, e4⟩, by rw [e2, hw]; rfl⟩)
  have ht : Tendsto ψ (comap Complex.im atTop) (𝓝 0) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have him : Tendsto (fun m => (u m).im) atTop atTop := tendsto_comap_iff.1 hu
    choose r r1 r2 r3 r4 using fun m => per_red hper (u m)
    let v : ℕ → ℂ := fun m => if 0 ≤ (r m).im then r m else Complex.I
    have hv : ∀ m, 0 ≤ (v m).im ∧ 0 ≤ (v m).re ∧ (v m).re ≤ 1 := by
      intro m
      by_cases h : 0 ≤ (r m).im
      · simp only [v, if_pos h]; exact ⟨h, r3 m, r4 m⟩
      · simp only [v, if_neg h]; simp
    have hev : ∀ᶠ m in atTop, v m = r m ∧ 0 ≤ (r m).im := by
      filter_upwards [him.eventually_ge_atTop 0] with m hm
      have h : 0 ≤ (r m).im := by rw [r2]; exact hm
      exact ⟨if_pos h, h⟩
    have hvt : Tendsto (fun m => (v m).im) atTop atTop := by
      refine him.congr' ?_
      filter_upwards [hev] with m hm
      rw [hm.1, r2]
    refine (hlim v hv hvt).congr' ?_
    filter_upwards [hev] with m hm
    show f (Z (v m)) = ψ (u m)
    rw [hm.1, ← r1, hψ _ (by linarith [hm.2])]
  have hdec := DiscMaximumDecay.decayA_aux ψ 1 M one_pos hper hdiff hcont hM' ht
  refine ⟨M, fun y hy => ?_⟩
  have him : (((y : ℂ) * Complex.I)).im = y := by simp
  have h1 := hdec (y * Complex.I) (by rw [him]; linarith)
  rw [him, hψ _ (by rw [him]; linarith)] at h1
  exact h1

end AutomorphyFactorAction
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AutomorphyFactorAction

def aL (t : ℝ) (u : ℂ) : ℂ := -(1 + (t : ℂ)) + u * (Complex.I * t)

lemma affineLineCoord_re (t : ℝ) (u : ℂ) : (aL t u).re = -(1 + t) - t * u.im := by
  simp [aL]; ring

lemma affineLineCoord_im (t : ℝ) (u : ℂ) : (aL t u).im = t * u.re := by
  simp [aL]; ring

def cuspLine₂ (b : InfinitePlace F → ℝ) (δ : BoundaryDatum F) (u : ℂ) : PlacewiseMatrixTwo F :=
  fun w => !![aL (b w) u, 0; 0, δ.elim (aL (b w) u) (fun z => z w)]

lemma linePoint_add {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (δ : BoundaryDatum F) (u v : ℂ) (w : InfinitePlace F) :
    cuspLine₂ b δ (u + v) w = cuspLine₂ b δ u w + v • (TranslationBlock₂ δ.isSome β).map w.embedding := by
  cases δ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cuspLine₂, TranslationBlock₂, aL, hb] <;> ring

lemma std_add (ζ D : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ) :
    fromRows (ζ + v • D) (1 : Matrix (Fin 2) (Fin 2) ℂ) = fromRows ζ 1 + v • fromRows D 0 := by
  ext i j
  rcases i with i | i <;> simp

lemma blocks_rows (D ζ : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromBlocks 1 D 0 1 : Matrix RankFourIndex RankFourIndex ℂ) * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ) = fromRows (ζ + D) 1 := by
  ext i j
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.add_apply]

lemma act_mul (A B : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) : actF (A * B) Z = actF A (actF B Z) := by
  funext w
  simp [actF, Matrix.map_mul, Matrix.mul_assoc]

lemma act_one (Z : Frame₃ F) : actF (1 : Matrix RankFourIndex RankFourIndex F) Z = Z := by
  funext w
  simp [actF, Matrix.map_one]

lemma frame_aff {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (g : Matrix RankFourIndex RankFourIndex F) (δ : BoundaryDatum F) (u : ℂ) :
    actF g (standardFrame₂ (cuspLine₂ b δ u)) = actF g (standardFrame₂ (cuspLine₂ b δ 0)) +
      u • (fun w : InfinitePlace F => g.map w.embedding * fromRows ((TranslationBlock₂ δ.isSome β).map w.embedding) 0 :
        Frame₃ F) := by
  funext w
  have e := linePoint_add hb δ 0 u w
  rw [zero_add] at e
  simp only [actF, standardFrame₂, Pi.add_apply, Pi.smul_apply]
  rw [e, std_add, Matrix.mul_add, Matrix.mul_smul]
  rfl

lemma frame_step {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (δ : BoundaryDatum F) (u : ℂ) : actF (CentralUnipotentMatrix₂ δ.isSome β) (standardFrame₂ (cuspLine₂ b δ u)) = standardFrame₂ (cuspLine₂ b δ (u + 1)) := by
  funext w
  have e := linePoint_add hb δ u 1 w
  rw [one_smul] at e
  simp only [actF, standardFrame₂]
  rw [e, ← blocks_rows]
  congr 1
  simp [CentralUnipotentMatrix₂, fromBlocks_map]

lemma frame_inv {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (g : GL RankFourIndex F) (δ : BoundaryDatum F) (u : ℂ) :
    actF (g * CentralUnipotentUnit₂ δ.isSome β * g⁻¹).val (actF g.val (standardFrame₂ (cuspLine₂ b δ u))) = actF g.val (standardFrame₂ (cuspLine₂ b δ (u + 1))) := by
  have e : (g * CentralUnipotentUnit₂ δ.isSome β * g⁻¹).val = g.val * CentralUnipotentMatrix₂ δ.isSome β * g⁻¹.val := rfl
  rw [e, ← act_mul, Matrix.mul_assoc, MajorantStandardSequence.val_inv_mul, Matrix.mul_one, act_mul, frame_step hb]

lemma dom_diag {a d : ℂ} (ha : a.re < 0) (hd : d.re < 0) :
    (-((!![a, 0; 0, d] : Matrix (Fin 2) (Fin 2) ℂ) + (!![a, 0; 0, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)).PosDef := by
  have e : -((!![a, 0; 0, d] : Matrix (Fin 2) (Fin 2) ℂ) + (!![a, 0; 0, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      diagonal (fun i => (((![-2 * a.re, -2 * d.re] i : ℝ)) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, Complex.ext_iff] <;> ring_nf
  rw [e, posDef_diagonal_iff]
  intro i
  fin_cases i
  · show (0 : ℂ) < ((-2 * a.re : ℝ) : ℂ)
    exact Complex.zero_lt_real.2 (by linarith)
  · show (0 : ℂ) < ((-2 * d.re : ℝ) : ℂ)
    exact Complex.zero_lt_real.2 (by linarith)

variable {b : InfinitePlace F → ℝ} {δ : BoundaryDatum F}

lemma a_neg {t : ℝ} (ht : 0 < t) {u : ℂ} (hu : -1 ≤ u.im) : (aL t u).re < 0 := by
  rw [affineLineCoord_re]
  nlinarith [mul_nonneg ht.le (by linarith : 0 ≤ 1 + u.im)]

lemma linePoint_mem_domain (hb : ∀ w, 0 < b w) (hδ : ∀ z, δ = some z → ∀ w, (z w).re < 0) {u : ℂ} (hu : -1 ≤ u.im) :
    InDom (cuspLine₂ b δ u) := by
  intro w
  refine dom_diag (a_neg (hb w) hu) ?_
  cases δ with
  | none => exact a_neg (hb w) hu
  | some z => exact hδ z rfl w

lemma a_top {t : ℝ} (ht : 0 < t) {v : ℕ → ℂ} (hv : Tendsto (fun m => (v m).im) atTop atTop) :
    Tendsto (fun m => (aL t (v m)).re) atTop atBot := by
  have h1 : Tendsto (fun m => (-t) * (v m).im) atTop atBot := hv.const_mul_atTop_of_neg (by linarith)
  have h2 := tendsto_atBot_add_const_left atTop (-(1 + t)) h1
  refine h2.congr fun m => ?_
  rw [affineLineCoord_re]; ring

lemma line_std (hb : ∀ w, 0 < b w) (hδ : ∀ z, δ = some z → ∀ w, (z w).re < 0) {v : ℕ → ℂ}
    (hv : ∀ m, 0 ≤ (v m).im ∧ 0 ≤ (v m).re ∧ (v m).re ≤ 1) (ht : Tendsto (fun m => (v m).im) atTop atTop) :
    IsStandardSeq (fun m => cuspLine₂ b δ (v m)) δ := by
  have hdom : ∀ m, InDom (cuspLine₂ b δ (v m)) := fun m => linePoint_mem_domain hb hδ (by linarith [(hv m).1])
  obtain ⟨C, hC⟩ := MajorantStandardSequence.finite_bound b
  have him : ∀ m w, |(aL (b w) (v m)).im| ≤ C := by
    intro m w
    rw [affineLineCoord_im, abs_of_nonneg (mul_nonneg (hb w).le (hv m).2.1)]
    have := hC w
    nlinarith [hb w, (hv m).2.2]
  cases δ with
  | some z =>
    refine ⟨hdom, hδ z rfl, fun w => ?_, ⟨C, fun m w => ?_⟩, fun w => ?_⟩
    · simpa [cuspLine₂] using tendsto_const_nhds
    · have hC0 : 0 ≤ C := (hb w).le.trans (hC w)
      simpa [cuspLine₂, hC0] using him m w
    · simpa [cuspLine₂] using a_top (hb w) ht
  | none =>
    refine ⟨hdom, ⟨2 * C, fun m w i j => ?_⟩, fun w R => ?_⟩
    · have hC0 : 0 ≤ C := (hb w).le.trans (hC w)
      have h1 : ‖aL (b w) (v m) - star (aL (b w) (v m))‖ ≤ 2 * C := by
        rw [Complex.star_def, Complex.sub_conj]
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have := him m w
        norm_num
        linarith
      fin_cases i <;> fin_cases j <;> simp [cuspLine₂, conjTranspose_apply, hC0] <;> simpa using h1
    · have h1 := (a_top (hb w) ht).eventually (eventually_lt_atBot (-R / 2))
      filter_upwards [h1] with m hm
      have e : -(cuspLine₂ b none (v m) w + (cuspLine₂ b none (v m) w)ᴴ) - (R : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          -((!![aL (b w) (v m) + (R / 2 : ℝ), 0; 0, aL (b w) (v m) + (R / 2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℂ) +
            (!![aL (b w) (v m) + (R / 2 : ℝ), 0; 0, aL (b w) (v m) + (R / 2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [cuspLine₂, conjTranspose_apply] <;> ring
      rw [e]
      have h2 : (aL (b w) (v m) + ((R / 2 : ℝ) : ℂ)).re < 0 := by
        rw [Complex.add_re, Complex.ofReal_re]; linarith
      exact dom_diag h2 h2

lemma peterssonFactor_linePoint_le_pow (hb : ∀ w, 0 < b w) (hδ : ∀ z, δ = some z → ∀ w, (z w).re < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y →
      petF (standardFrame₂ (cuspLine₂ b δ ((y : ℂ) * Complex.I))) ≤ C * (1 + y) ^ (2 * Fintype.card (InfinitePlace F)) := by
  have hd : ∀ w, ∃ e : ℝ, 0 ≤ e ∧ ∀ y : ℝ, 0 ≤ y →
      0 ≤ -((δ.elim (aL (b w) ((y : ℂ) * Complex.I)) (fun z => z w) : ℂ)).re ∧
      -((δ.elim (aL (b w) ((y : ℂ) * Complex.I)) (fun z => z w) : ℂ)).re ≤ e * (1 + y) := by
    intro w
    have hbw := hb w
    cases δ with
    | none =>
      refine ⟨1 + b w, by linarith, fun y hy => ?_⟩
      simp only [Option.elim, affineLineCoord_re]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
      constructor <;> nlinarith [mul_nonneg hbw.le hy]
    | some z =>
      have h := hδ z rfl w
      refine ⟨-(z w).re, by linarith, fun y hy => ?_⟩
      simp only [Option.elim]
      constructor <;> nlinarith
  choose e he0 he using hd
  have hp : ∀ (y : ℝ), 0 ≤ y → ∀ w, 0 ≤ (-(cuspLine₂ b δ ((y : ℂ) * Complex.I) w + (cuspLine₂ b δ ((y : ℂ) * Complex.I) w)ᴴ)).det.re ∧
      (-(cuspLine₂ b δ ((y : ℂ) * Complex.I) w + (cuspLine₂ b δ ((y : ℂ) * Complex.I) w)ᴴ)).det.re ≤
        (4 * (1 + b w) * e w) * (1 + y) ^ 2 := by
    intro y hy w
    have hbw := hb w
    obtain ⟨d1, d2⟩ := he w y hy
    have hz : (cuspLine₂ b δ ((y : ℂ) * Complex.I) w) 0 1 + star ((cuspLine₂ b δ ((y : ℂ) * Complex.I) w) 1 0) = 0 := by
      simp [cuspLine₂]
    have h00 : ((cuspLine₂ b δ ((y : ℂ) * Complex.I) w) 0 0) = aL (b w) ((y : ℂ) * Complex.I) := by simp [cuspLine₂]
    have h11 : ((cuspLine₂ b δ ((y : ℂ) * Complex.I) w) 1 1) =
        δ.elim (aL (b w) ((y : ℂ) * Complex.I)) (fun z => z w) := by simp [cuspLine₂]
    rw [det_re, hz, h00, h11, map_zero, sub_zero]
    have ha : (aL (b w) ((y : ℂ) * Complex.I)).re = -(1 + b w) - b w * y := by rw [affineLineCoord_re]; simp
    rw [ha]
    set D := ((δ.elim (aL (b w) ((y : ℂ) * Complex.I)) (fun z => z w) : ℂ)).re
    have h1 : 0 ≤ 1 + b w + b w * y := by nlinarith [mul_nonneg hbw.le hy]
    have h2 : 1 + b w + b w * y ≤ (1 + b w) * (1 + y) := by nlinarith
    have h3 : (1 + b w + b w * y) * (-D) ≤ ((1 + b w) * (1 + y)) * (e w * (1 + y)) :=
      mul_le_mul h2 d2 d1 (by nlinarith)
    constructor
    · nlinarith [mul_nonneg h1 d1]
    · nlinarith
  refine ⟨∏ w, (4 * (1 + b w) * e w), Finset.prod_nonneg fun w _ => ?_, fun y hy => ?_⟩
  · have := hb w
    have := he0 w
    positivity
  · rw [peterssonFactor_standardFrame₂]
    calc ∏ w, (-(cuspLine₂ b δ ((y : ℂ) * Complex.I) w + (cuspLine₂ b δ ((y : ℂ) * Complex.I) w)ᴴ)).det.re
        ≤ ∏ w, ((4 * (1 + b w) * e w) * (1 + y) ^ 2) :=
          Finset.prod_le_prod₀ (fun w _ => (hp y hy w).1) (fun w _ => (hp y hy w).2)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]

end AutomorphyFactorAction
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AutomorphyFactorAction

variable {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ}

theorem exists_not_tendsto_zero_of_lower_bound (hA : Arith Γ Λ n) {M K : ℕ} {f : Fin M → Frame₃ F → ℂ} (hmf : ∀ i, IsHermitianModularForm Γ K (f i))
    (hbv : ∀ i, HasBoundaryValuesOnFrames (f i)) {c : ℝ} (hc : 0 < c) (hlow : ∀ Z, IsNeg Z → ∃ i, c ≤ szF (f i) K Z)
    {g : GL RankFourIndex F} (hg : IsUni g) {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (hs : IsStandardSeq ζ δ) :
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0) := by
  by_contra hcon
  push Not at hcon
  have hδ : ∀ z, δ = some z → ∀ w, (z w).re < 0 := by
    rintro z rfl
    exact (show IsKlingenStandardSeq ζ z from hs).neg
  obtain ⟨β, hcj, hp, hγ⟩ := exists_gamma hA hg δ.isSome
  set b : InfinitePlace F → ℝ := fun w => (w.embedding β).im with hbdef
  have hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w := by
    intro w
    have h1 := MajorantStandardSequence.conj_place w β
    rw [hcj, map_neg, Complex.star_def] at h1
    have h2 : (w.embedding β).re = 0 := by
      have := congrArg Complex.re h1
      simp only [Complex.neg_re, Complex.conj_re] at this
      linarith
    apply Complex.ext
    · simp [h2, hbdef]
    · simp [hbdef]
  have hneg : ∀ u : ℂ, -1 ≤ u.im → IsNeg (actF g.val (standardFrame₂ (cuspLine₂ b δ u))) := fun u hu =>
    MajorantStandardSequence.act_neg hg (MajorantStandardSequence.std_neg (linePoint_mem_domain hp hδ hu))
  have hdec : ∀ i, ∃ Mi : ℝ, ∀ y : ℝ, 0 ≤ y →
      ‖f i (actF g.val (standardFrame₂ (cuspLine₂ b δ ((y : ℂ) * Complex.I))))‖ ≤ Mi * Real.exp (-2 * Real.pi * (y + 1)) := by
    intro i
    refine decay_line (Z := fun u => actF g.val (standardFrame₂ (cuspLine₂ b δ u))) (hmf i) (frame_aff hb g.val δ) hneg hγ
      (frame_inv hb g δ) fun v hv ht => ?_
    obtain ⟨val, -, hval⟩ := hbv i g hg
    have h0 : val δ = 0 := tendsto_nhds_unique (hval ζ δ hs) (hcon i)
    have := hval _ δ (line_std hp hδ hv ht)
    rwa [h0] at this
  choose Mi hMi using hdec
  obtain ⟨C, hC0, hC⟩ := peterssonFactor_linePoint_le_pow hp hδ
  set d := 2 * Fintype.card (InfinitePlace F) with hd
  have hev : ∀ i, ∀ᶠ t : ℝ in atTop, (Mi i) ^ 2 * C ^ K * (t ^ (d * K) * Real.exp (-t)) < c := by
    intro i
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * K)).const_mul ((Mi i) ^ 2 * C ^ K)
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hc)
  obtain ⟨t, ht, ht1⟩ := ((eventually_all.2 hev).and (eventually_ge_atTop 1)).exists
  have hy : 0 ≤ t - 1 := by linarith
  have him : -1 ≤ (((t - 1 : ℝ) : ℂ) * Complex.I).im := by simp; linarith
  obtain ⟨i, hi⟩ := hlow _ (hneg _ him)
  have a1 := hMi i (t - 1) hy
  rw [sub_add_cancel] at a1
  have a2 : ‖f i (actF g.val (standardFrame₂ (cuspLine₂ b δ (((t - 1 : ℝ) : ℂ) * Complex.I))))‖ ^ 2 ≤ Mi i ^ 2 * Real.exp (-t) := by
    calc _ ≤ (Mi i * Real.exp (-2 * Real.pi * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      _ = Mi i ^ 2 * (Real.exp (-2 * Real.pi * t)) ^ 2 := mul_pow _ _ _
      _ ≤ Mi i ^ 2 * Real.exp (-t) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [sq, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [Real.pi_gt_three]
  have a3 : petF (actF g.val (standardFrame₂ (cuspLine₂ b δ (((t - 1 : ℝ) : ℂ) * Complex.I)))) ^ K ≤ C ^ K * t ^ (d * K) := by
    have h1 := hC (t - 1) hy
    have h2 : 1 + (t - 1) = t := by ring
    rw [h2] at h1
    rw [peterssonFactor_act_of_isUni hg, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ (MajorantStandardSequence.std_neg (linePoint_mem_domain hp hδ him))).le h1 K
  have a4 := mul_le_mul a2 a3 (pow_nonneg (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ (hneg _ him)).le K) (by positivity)
  have a5 := ht i
  have a6 : Mi i ^ 2 * Real.exp (-t) * (C ^ K * t ^ (d * K)) =
      Mi i ^ 2 * C ^ K * (t ^ (d * K) * Real.exp (-t)) := by ring
  unfold szF at hi
  linarith

lemma size_pow_div {k K : ℕ} {f : Frame₃ F → ℂ} (hk : k ∣ K) (Z : Frame₃ F) :
    szF (fun Z => f Z ^ (K / k)) K Z = szF f k Z ^ (K / k) := by
  have := sz_pow (f := f) (k := k) (K / k) Z
  rwa [Nat.mul_div_cancel' hk] at this

lemma modularForm_pow_div {k K : ℕ} {f : Frame₃ F → ℂ} (hf : IsHermitianModularForm Γ k f) (hk : k ∣ K) :
    IsHermitianModularForm Γ K (fun Z => f Z ^ (K / k)) := by
  have := modularForm_pow hf (K / k)
  rwa [Nat.mul_div_cancel' hk] at this

lemma moderateGrowth_pow_div {k K : ℕ} {f : Frame₃ F → ℂ} (hf : HasModerateGrowth₂ Λ k f) (hk : k ∣ K) :
    HasModerateGrowth₂ Λ K (fun Z => f Z ^ (K / k)) := by
  have := mod_pow hf (K / k)
  rwa [Nat.mul_div_cancel' hk] at this

end AutomorphyFactorAction

open AutomorphyFactorAction in
theorem exists_family_of_series_products (F : Type) [Field F] [NumberField F] [IsCMField F] :
    EisensteinModerateGrowth₂ F → SeriesBoundaryValues₂ F → TNz F → InteriorNonvanishingSeparation₂ F → StandardSequencePropertiesOver F → WittIsotropicSubspaceIsCusp₂ F → FreeProperlyDiscontinuous F → ExistsSeriesProductFamily₂ F := by
  intro hEis hBV hNz hNzI _ _ _ hSieg Γ Λ n hA K₀ hK₀
  classical
  obtain ⟨G₀, 𝔖, hS⟩ := hSieg Γ Λ n hA
  have hE := hEis hSieg Γ Λ n hA
  obtain ⟨S, c, hc, hSp, hlow⟩ := low_exists hA hS (fun L hL k hk => (hE L hL k hk).1) hNz hNzI
  have hKpos : 0 < K₀ * ∏ p ∈ S, p.2 := Nat.mul_pos hK₀ (Finset.prod_pos fun p hp => by
    have := (hSp p hp).2.2
    omega)
  obtain ⟨K, hK⟩ : ∃ K, K = K₀ * ∏ p ∈ S, p.2 := ⟨_, rfl⟩
  rw [← hK] at hKpos
  have hdiv : ∀ p ∈ S, p.2 ∣ K := fun p hp => by
    rw [hK]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
  let idx : Fin S.card ≃ S := S.equivFin.symm
  have hp : ∀ i, (idx i).1 ∈ S := fun i => (idx i).2
  refine ⟨S.card, K, fun i => (idx i).1.1, fun i => (idx i).1.2, hKpos, ⟨_, hK⟩,
    fun i => ⟨(hSp _ (hp i)).1, (hSp _ (hp i)).2, hdiv _ (hp i)⟩, ?_⟩
  have hmf : ∀ i, IsHermitianModularForm Γ K (fun Z => poincareEisenstein Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)) := fun i =>
    modularForm_pow_div (hE _ (hSp _ (hp i)).1 _ (hSp _ (hp i)).2).1 (hdiv _ (hp i))
  have hbv : ∀ i, HasBoundaryValuesOnFrames (fun Z => poincareEisenstein Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)) := fun i =>
    hasBoundaryValuesOnFrames_pow (hBV Γ Λ n hA _ (hSp _ (hp i)).1 _ (hSp _ (hp i)).2).1 _
  have hc' : 0 < (min c 1) ^ K := pow_pos (lt_min hc one_pos) K
  have hlow' : ∀ Z, IsNeg Z → ∃ i, (min c 1) ^ K ≤
      szF (fun Z => poincareEisenstein Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)) K Z := by
    intro Z hZ
    obtain ⟨p, hpS, hle⟩ := hlow Z hZ
    refine ⟨S.equivFin ⟨p, hpS⟩, ?_⟩
    have e : idx (S.equivFin ⟨p, hpS⟩) = ⟨p, hpS⟩ := Equiv.symm_apply_apply _ _
    rw [e, size_pow_div (hdiv p hpS)]
    have h0 : 0 ≤ min c 1 := (lt_min hc one_pos).le
    calc (min c 1) ^ K ≤ (min c 1) ^ (K / p.2) :=
          pow_le_pow_of_le_one h0 (min_le_right _ _) (Nat.div_le_self _ _)
      _ ≤ _ := pow_le_pow_left₀ h0 ((min_le_left _ _).trans hle) _
  refine ⟨hmf, ⟨Λ, hA.fg, hA.span, fun i => moderateGrowth_pow_div (hE _ (hSp _ (hp i)).1 _ (hSp _ (hp i)).2).2
    (hdiv _ (hp i))⟩, hbv, fun Z hZ => ?_, fun g hg ζ δ hs => exists_not_tendsto_zero_of_lower_bound hA hmf hbv hc' hlow' hg hs,
    ⟨_, hc', fun Z hZ => hlow' Z hZ⟩⟩
  obtain ⟨i, hi⟩ := hlow' Z hZ
  refine ⟨i, fun h0 => ?_⟩
  have hz : ‖poincareEisenstein Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)‖ = 0 := norm_eq_zero.2 h0
  have hi' : (min c 1) ^ K ≤ ‖poincareEisenstein Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)‖ ^ 2 * petF Z ^ K := hi
  rw [hz] at hi'
  have : (0 : ℝ) ^ 2 * petF Z ^ K = 0 := by simp
  linarith

end UniformisedCompactification
end
end
