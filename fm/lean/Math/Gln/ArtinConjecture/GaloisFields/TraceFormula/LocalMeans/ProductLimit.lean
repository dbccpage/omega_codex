import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.ContinuationAlongLine
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit

theorem choose_continuation_halfPlane_eq {ϑ : ℝ} (hϑ : 0 < ϑ) (P : ℂ → ℂ) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F {u : ℂ | -(ϑ / 8) < u.re}) (hFP : ∀ u : ℂ, |u.re| < ϑ / 8 → F u = P u) (M : ℝ)
    (hM : -(ϑ / 8) < M) :
    (if h : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -ϑ / 8 < u.re} ∧ ∀ u : ℂ, |u.re| < ϑ / 8 → G u = P u
      then h.choose M else 0) = F M := by
  have hs : {u : ℂ | -ϑ / 8 < u.re} = {u : ℂ | -(ϑ / 8) < u.re} := by ext u; simp [neg_div]
  have hex : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -ϑ / 8 < u.re} ∧ ∀ u : ℂ, |u.re| < ϑ / 8 → G u = P u :=
    ⟨F, hs ▸ hF, hFP⟩
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have h1' : DifferentiableOn ℂ hex.choose {u : ℂ | -(ϑ / 8) < u.re} := h1.mono (by rw [hs])
  exact hp_unique (a := ϑ / 8) (by positivity) h1' hF (fun u hu => (h2 u hu).trans (hFP u hu).symm) M (by simpa using hM)

theorem continuous_shiftedAntidiagonalLine {m : ℕ} (M : ℝ) : Continuous fun t : Fin m → ℝ => shiftedAntidiagonalLine t (M : ℂ) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun a => continuous_const.add ((continuous_ofReal.comp (continuous_apply a)).mul continuous_const)
  · exact continuous_pi fun a => (continuous_const.add ((continuous_ofReal.comp (continuous_apply a)).mul continuous_const)).neg

section pl
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def LocContB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R n : ℕ) (Tw : Tower2 k) (r : ℕ) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    ∀ c : Cf (base T) r,
    (∃ G, IsMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (fun a => (base T).star (c.2.1 a)) G) ∧
    ∃ (hv : (places k).V → (Fin c.1 → ℂ) × (Fin c.1 → ℂ) → ℂ) (u : (places k).V → ℝ), Summable u ∧
      (∀ v, DifferentiableOn ℂ (hv v) (Uset (th R) c.1 c.1)) ∧
      (∀ v z, Reg (th R) 0 z → hv v z = ∫ g, f v (g v) * LocalExponentialFactor₂ (W0 T Tw n gc) i v
        (dz (W0 T Tw n gc) c.2.1 (fun a => (base T).star (c.2.1 a)) z) g ∂(W0 T Tw n gc).μK) ∧
      (∀ᶠ v in Filter.cofinite, ∀ z ∈ Uset (th R) c.1 c.1, ‖hv v z - 1‖ ≤ u v) ∧
      ∀ z, Reg (th R) 0 z → ∏' v, hv v z =
        (W0 T Tw n gc).placewiseMean i (mon T Tw n gc i μ) (dz (W0 T Tw n gc) c.2.1 (fun a => (base T).star (c.2.1 a)) z)

end pl
end ArtinGaloisProofs.a12_l7n_norm7

namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
section pl2
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity

theorem prodLim_of (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (Tw : Tower2 k) (M : ℝ)
    (hM : 0 ≤ M) (r : ℕ) (hP : LocContB T gc R n Tw r) : ProdLimB T gc g R n Tw M r := by
  intro i μ hμ f hmono hone c
  obtain ⟨hex, hv, u, hu, hd, hstrip, hbd, hprod⟩ := hP i μ hμ f hmono hone c
  have hϑ := th_pos R
  have hUl : ∀ t (w : ℂ), -(th R / 8) < w.re → shiftedAntidiagonalLine t w ∈ Uset (th R) c.1 c.1 := fun t w hw => exists_reg_shiftedAntidiagonalLine hϑ t w hw
  have hMl : ∀ t, shiftedAntidiagonalLine t (M : ℂ) ∈ Uset (th R) c.1 c.1 := fun t => hUl t _ (by simp; linarith)
  have hH : ∀ v t, HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M = hv v (shiftedAntidiagonalLine t (M : ℂ)) := by
    intro v t
    have hM8 : -(th R / 8) < M := by have := hϑ; linarith
    have hDv : DifferentiableOn ℂ (fun w => hv v (shiftedAntidiagonalLine t w)) {w : ℂ | -(th R / 8) < w.re} :=
      (hd v).comp (differentiable_shiftedAntidiagonalLine t).differentiableOn fun w hw => hUl t w hw
    exact choose_continuation_halfPlane_eq hϑ _ (fun w => hv v (shiftedAntidiagonalLine t w)) hDv
      (fun w hw => hstrip v (shiftedAntidiagonalLine t w) (reg_zero_shiftedAntidiagonalLine t w hw)) M hM8
  have hcont : ∀ v, Continuous fun t : Fin c.1 → ℝ => hv v (shiftedAntidiagonalLine t (M : ℂ)) := fun v =>
    (hd v).continuousOn.comp_continuous (continuous_shiftedAntidiagonalLine M) hMl
  have hlim : ∀ t, ∏' v, hv v (shiftedAntidiagonalLine t (M : ℂ)) = ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t) := by
    intro t
    set U : Set ℂ := {w : ℂ | -(th R / 8) < w.re}
    have hUo : IsOpen U := hp_open _
    have hLU := Summable.hasProdLocallyUniformlyOn_one_add (f := fun v w => hv v (shiftedAntidiagonalLine t w) - 1) hUo hu
      (by filter_upwards [hbd] with v hv' w hw using hv' _ (hUl t w hw))
      (fun v => ((hd v).continuousOn.comp (differentiable_shiftedAntidiagonalLine t).continuous.continuousOn fun w hw => hUl t w hw).sub
        continuousOn_const)
    simp only [add_sub_cancel] at hLU
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hLU
    have hDF : DifferentiableOn ℂ (fun w => ∏' v, hv v (shiftedAntidiagonalLine t w)) U :=
      hLU.differentiableOn (Filter.Eventually.of_forall fun P =>
        DifferentiableOn.fun_finsetProd fun v _ => (hd v).comp (differentiable_shiftedAntidiagonalLine t).differentiableOn fun w hw => hUl t w hw) hUo
    exact (mean_line_eq_continuation (W0 T Tw n gc) hϑ i _ c.2.1 hex t _ hDF (fun w hw => hprod _ (reg_zero_shiftedAntidiagonalLine t w hw)) M hM).symm
  refine ⟨fun v => (hcont v).congr fun t => (hH v t).symm, fun Kc hK => ?_, fun Kc hK => ?_⟩
  ·
    obtain ⟨Z0, hZ0⟩ : ∃ Z0 : Finset (places k).V, ∀ v ∉ Z0, ∀ z ∈ Uset (th R) c.1 c.1, ‖hv v z - 1‖ ≤ u v := by
      have hfin := Filter.eventually_cofinite.mp hbd
      refine ⟨hfin.toFinset, fun v hv' => ?_⟩
      simpa using hv'
    have hb : ∀ v, ∃ b : ℝ, 1 ≤ b ∧ ∀ t ∈ Kc, ‖hv v (shiftedAntidiagonalLine t (M : ℂ))‖ ≤ b := by
      intro v
      obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (hcont v).continuousOn
      exact ⟨max b 1, le_max_right _ _, fun t ht => (hb t ht).trans (le_max_left _ _)⟩
    choose b hb1 hb2 using hb
    have hu0 : ∀ v ∉ Z0, 0 ≤ u v := fun v hv' => by
      obtain ⟨t, -⟩ : ∃ t : Fin c.1 → ℝ, True := ⟨0, trivial⟩
      exact (norm_nonneg _).trans (hZ0 v hv' _ (hMl 0))
    refine ⟨(∏ v ∈ Z0, b v) * Real.exp (∑' v, |u v|), fun P t ht => ?_⟩
    have e := Finset.prod_congr (s₁ := P) rfl (fun v _ => hH v t)
    refine (le_of_eq (congrArg norm e)).trans ?_
    rw [← Finset.prod_filter_mul_prod_filter_not P (· ∈ Z0), norm_mul]
    have hA : ‖∏ v ∈ P.filter (· ∈ Z0), hv v (shiftedAntidiagonalLine t (M : ℂ))‖ ≤ ∏ v ∈ Z0, b v := by
      rw [norm_prod]
      calc ∏ v ∈ P.filter (· ∈ Z0), ‖hv v (shiftedAntidiagonalLine t (M : ℂ))‖ ≤ ∏ v ∈ P.filter (· ∈ Z0), b v :=
            Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => hb2 v t ht
        _ ≤ ∏ v ∈ Z0, b v := Finset.prod_le_prod_of_subset_of_one_le₀
            (fun v hv' => (Finset.mem_filter.mp hv').2) (fun v _ => zero_le_one.trans (hb1 v)) fun v _ _ => hb1 v
    have hB : ‖∏ v ∈ P.filter (· ∉ Z0), hv v (shiftedAntidiagonalLine t (M : ℂ))‖ ≤ Real.exp (∑' v, |u v|) := by
      rw [norm_prod]
      calc ∏ v ∈ P.filter (· ∉ Z0), ‖hv v (shiftedAntidiagonalLine t (M : ℂ))‖ ≤ ∏ v ∈ P.filter (· ∉ Z0), Real.exp (|u v|) := by
            refine Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v hv' => ?_
            have hvZ := (Finset.mem_filter.mp hv').2
            have h1 : ‖hv v (shiftedAntidiagonalLine t (M : ℂ))‖ ≤ 1 + u v := by
              calc ‖hv v (shiftedAntidiagonalLine t (M : ℂ))‖ = ‖1 + (hv v (shiftedAntidiagonalLine t (M : ℂ)) - 1)‖ := by ring_nf
                _ ≤ ‖(1 : ℂ)‖ + ‖hv v (shiftedAntidiagonalLine t (M : ℂ)) - 1‖ := norm_add_le _ _
                _ ≤ 1 + u v := by rw [norm_one]; linarith [hZ0 v hvZ _ (hMl t)]
            calc ‖hv v (shiftedAntidiagonalLine t (M : ℂ))‖ ≤ 1 + u v := h1
              _ ≤ 1 + |u v| := by linarith [le_abs_self (u v)]
              _ ≤ Real.exp |u v| := by linarith [Real.add_one_le_exp |u v|]
        _ = Real.exp (∑ v ∈ P.filter (· ∉ Z0), |u v|) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' v, |u v|) := Real.exp_le_exp.mpr
            (hu.abs.sum_le_tsum _ fun v _ => abs_nonneg _)
    exact mul_le_mul hA hB (norm_nonneg _) (Finset.prod_nonneg fun v _ => zero_le_one.trans (hb1 v))
  ·
    have hUK := Summable.hasProdUniformlyOn_one_add (f := fun v t => hv v (shiftedAntidiagonalLine t (M : ℂ)) - 1) hK hu
      (by filter_upwards [hbd] with v hv' t ht using hv' _ (hMl t))
      (fun v => ((hcont v).sub continuous_const).continuousOn)
    simp only [add_sub_cancel] at hUK
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hUK
    refine (hUK.congr_right fun t ht => hlim t).congr (Filter.Eventually.of_forall fun P t ht => ?_)
    simp only
    exact Finset.prod_congr rfl fun v _ => (hH v t).symm
end pl2
end ArtinGaloisProofs.a12_l7n_norm7

namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
def LocCont9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocContB T gc R n Tw r

theorem prodLim9_of (h : LocCont9) : ProdLim9 := by
  intro k _ _ k' L K _ _ hS T gc hk g R
  obtain ⟨n0, H⟩ := h k k' L K hS T gc hk g R
  refine ⟨n0, fun n hn O => ?_⟩
  obtain ⟨M1, H⟩ := H n hn O
  refine ⟨max M1 0, fun M0 hM0 => ?_⟩
  obtain ⟨κ0, H⟩ := H M0 (le_of_max_le_left hM0)
  exact ⟨κ0, fun κ hκ Tw hTw S M hSU hM hM' r hr =>
    prodLim_of T gc g R n Tw M (by linarith [le_of_max_le_right hM0]) r (H κ hκ Tw hTw S M hSU hM hM' r hr)⟩
end ArtinGaloisProofs.a12_l7n_norm7
