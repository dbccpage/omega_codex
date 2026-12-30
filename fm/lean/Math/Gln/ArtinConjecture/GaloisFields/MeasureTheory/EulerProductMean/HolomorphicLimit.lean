import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanProductFormula
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_l6

lemma cauchy_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → ℂ} {U : Set E}
    (hG : DifferentiableOn ℂ G U) (hU : IsOpen U) (x v : E) (s ε : ℝ) (hs : 0 < s)
    (hsub : ∀ w : ℂ, ‖w‖ ≤ s → x + w • v ∈ U) (hb : ∀ w : ℂ, ‖w‖ ≤ s → ‖G (x + w • v)‖ ≤ ε) :
    ‖fderiv ℂ G x v‖ ≤ ε / s := by
  have hdiffAt : ∀ w : ℂ, ‖w‖ ≤ s → DifferentiableAt ℂ G (x + w • v) := fun w hw =>
    (hG _ (hsub w hw)).differentiableAt (hU.mem_nhds (hsub w hw))
  have hline : ∀ w : ℂ, HasDerivAt (fun w : ℂ => x + w • v) v w := by
    intro w; simpa using ((hasDerivAt_id w).smul_const v).const_add x
  have hgd : ∀ w : ℂ, ‖w‖ ≤ s → HasDerivAt (fun w : ℂ => G (x + w • v)) (fderiv ℂ G (x + w • v) v) w :=
    fun w hw => (hdiffAt w hw).hasFDerivAt.comp_hasDerivAt w (hline w)
  have h0 : deriv (fun w : ℂ => G (x + w • v)) 0 = fderiv ℂ G x v := by
    have := (hgd 0 (by simp; exact hs.le)).deriv
    simpa using this
  rw [← h0]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hs.ne']
    intro w hw
    exact (hgd w (mem_closedBall_zero_iff.mp hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    exact hb w (mem_sphere_zero_iff_norm.mp hw).le

lemma weier {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
    [SemilatticeSup ι] [Nonempty ι] {F : ι → E → ℂ} {f : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U) (hd : ∀ n, DifferentiableOn ℂ (F n) U) :
    DifferentiableOn ℂ f U := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set ρ := r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hKU : Metric.closedBall x₀ (2 * ρ) ⊆ U := fun y hy => hball (by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith)
  have hK : TendstoUniformlyOn F f atTop (Metric.closedBall x₀ (2 * ρ)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hF _ hKU (isCompact_closedBall _ _)
  set b := Module.finBasis ℂ E
  obtain ⟨C, hC, hop⟩ := b.exists_opNorm_le (F := ℂ)
  set Mb : ℝ := ∑ k, ‖b k‖
  have hMb : 0 ≤ Mb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set s : ℝ := ρ / (Mb + 1)
  have hs : 0 < s := by positivity
  have hbk : ∀ k, ‖b k‖ ≤ Mb := fun k =>
    Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ k)
  have hsub : ∀ x ∈ Metric.closedBall x₀ ρ, ∀ k, ∀ w : ℂ, ‖w‖ ≤ s →
      x + w • b k ∈ Metric.closedBall x₀ (2 * ρ) := by
    intro x hx k w hw
    rw [Metric.mem_closedBall] at hx ⊢
    have h1 : ‖w • b k‖ ≤ ρ := by
      rw [norm_smul]
      calc ‖w‖ * ‖b k‖ ≤ s * (Mb + 1) := mul_le_mul hw (by linarith [hbk k]) (norm_nonneg _) hs.le
        _ = ρ := div_mul_cancel₀ ρ (ne_of_gt (by linarith))
    calc dist (x + w • b k) x₀ ≤ dist (x + w • b k) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖w • b k‖ + dist x x₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ 2 * ρ := by linarith
  have hin : ∀ x ∈ Metric.closedBall x₀ ρ, x ∈ U := fun x hx => hKU (by
    rw [Metric.mem_closedBall] at hx ⊢; linarith)
  have hcau : UniformCauchySeqOn (fun n x => fderiv ℂ (F n) x) atTop (Metric.closedBall x₀ ρ) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hK.uniformCauchySeqOn (ε * s / (2 * C)) (by positivity)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [dist_eq_norm]
    have hxU := hin x hx
    have hdm := (hd m).differentiableAt (hU.mem_nhds hxU)
    have hdn := (hd n).differentiableAt (hU.mem_nhds hxU)
    have hdir : ∀ k, ‖(fderiv ℂ (F m) x - fderiv ℂ (F n) x) (b k)‖ ≤ (ε * s / (2 * C)) / s := by
      intro k
      have := cauchy_dir (G := fun y => F m y - F n y) ((hd m).sub (hd n)) hU x (b k) s _ hs (fun w hw => hKU (hsub x hx k w hw))
        (fun w hw => by
          show ‖F m (x + w • b k) - F n (x + w • b k)‖ ≤ _
          rw [← dist_eq_norm]; exact (hN m hm n hn _ (hsub x hx k w hw)).le)
      rwa [fderiv_fun_sub hdm hdn] at this
    calc _ ≤ C * ((ε * s / (2 * C)) / s) := hop (by positivity) hdir
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hlim : ∀ x ∈ Metric.closedBall x₀ ρ, Tendsto (fun n => fderiv ℂ (F n) x) atTop
      (𝓝 (limUnder atTop fun n => fderiv ℂ (F n) x)) := fun x hx => by
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hcau.cauchySeq hx)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have hTU := hcau.tendstoUniformlyOn_of_tendsto hlim
  have hbc : Metric.ball x₀ ρ ⊆ Metric.closedBall x₀ (2 * ρ) := fun y hy => by
    rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall]; linarith
  have hfd := hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) Metric.isOpen_ball
    ((hTU.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn)
    (fun n x hx => ((hd n).differentiableAt (hU.mem_nhds (hin x (Metric.ball_subset_closedBall hx)))).hasFDerivAt)
    (fun x hx => hK.tendsto_at (hbc hx)) (Metric.mem_ball_self hρ0)
  exact hfd.differentiableAt.differentiableWithinAt

theorem prod_piece : ArtinGalois.AutomorphicHeckeAnalysis.L6.PProd := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L6.PProd
  intro E _ _ _ ι U h c hU hc hd hb
  classical
  rcases U.eq_empty_or_nonempty with hU0 | ⟨z₀, hz₀⟩
  · subst hU0; exact ⟨differentiableOn_empty, fun z hz => absurd hz (Set.notMem_empty z)⟩
  have hc0 : ∀ v, 0 ≤ c v := fun v => (norm_nonneg _).trans (hb v z₀ hz₀)
  have hP : ProperSpace E := FiniteDimensional.proper ℂ E
  have hcont : ∀ v, ContinuousOn (fun z => h v z - 1) U := fun v => ((hd v).sub_const 1).continuousOn
  have hloc0 : HasProdLocallyUniformlyOn (fun v z => 1 + (h v z - 1)) (fun z => ∏' v, (1 + (h v z - 1))) U :=
    Summable.hasProdLocallyUniformlyOn_one_add hU hc (Filter.Eventually.of_forall fun v z hz => hb v z hz) hcont
  have e1 : (fun v z => 1 + (h v z - 1)) = h := by funext v z; ring
  have e2 : (fun z => ∏' v, (1 + (h v z - 1))) = fun z => ∏' v, h v z := by
    funext z; exact tprod_congr fun v => by ring
  rw [e1, e2] at hloc0
  have hloc : TendstoLocallyUniformlyOn (fun s z => ∏ i ∈ s, h i z) (fun z => ∏' v, h v z) atTop U :=
    hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc0
  have hfin : ∀ s : Finset ι, DifferentiableOn ℂ (fun z => ∏ i ∈ s, h i z) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ : E => (1 : ℂ)) U)
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hd a).mul ih
  refine ⟨weier hU hloc hfin, fun z hz => ?_⟩
  have ht := hloc.tendsto_at hz
  refine le_of_tendsto' ht.norm fun s => ?_
  have hs1 : ∀ i ∈ s, ‖h i z‖ ≤ Real.exp (c i) := fun i _ => by
    have h1 : ‖h i z‖ ≤ c i + 1 := by
      calc ‖h i z‖ = ‖(h i z - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖h i z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ c i + 1 := by rw [norm_one]; linarith [hb i z hz]
    linarith [Real.add_one_le_exp (c i)]
  calc ‖∏ i ∈ s, h i z‖ = ∏ i ∈ s, ‖h i z‖ := norm_prod _ _
    _ ≤ ∏ i ∈ s, Real.exp (c i) := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hs1
    _ = Real.exp (∑ i ∈ s, c i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' i, c i) := Real.exp_le_exp.mpr (hc.sum_le_tsum s (fun i _ => hc0 i))


end ArtinGaloisProofs.a12_l6

theorem ArtinGalois.AutomorphicHeckeAnalysis.L6.xProd_holds : ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanProductInput := ArtinGaloisProofs.a12_l6.prod_piece
