import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLastOrbit.UnipotentUnfolding
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeLimit
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
open ArtinGaloisProofs.TestFunctionAverage (test_weightedAverage_split)
open ArtinGaloisProofs.a5y_x1j (q_gt lev_ex)
open ArtinGaloisProofs.SplitUnfoldingJoin (isCompact_pairBox measurableSet_pairBox latAvg_level splitOrbitalZetaIntegral_eq₂)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem main (h1 : SplitIterationQuadraticLatticeGrowth (F := F) (k := k)) (h2 : SplitUnfoldingUnitary (F := F) (k := k)) (h3 : SplitFubiniUnitary (F := F) (k := k)) :
    SplitUnfoldingQuadraticLatticeGrowth (F := F) (k := k) := by
  intro G m r' hodd hr Q a εf rr hL hx hy
  obtain ⟨c, M, hu⟩ := h2 G m r' hodd hr Q a εf rr hL hx hy
  obtain ⟨M', hf⟩ := h3 G m r' hr Q hx hy
  obtain ⟨c', L₀, hit⟩ := h1 G m r' hr Q a εf rr hL hx hy
  refine ⟨![c 0 * c', c 1, c 2], max M M', ?_⟩
  intro ω Φ hΦ hω σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ hE₁ hE₂ hc₁ hc₂ V _ _ _ _ W₁ hW₁ W₂ hW₂ _ _
  obtain ⟨V', hV', hinvV⟩ := hΦ.1
  have hdet : {g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K | g.det ≠ 0} ∈ 𝓝 1 :=
    IsOpen.mem_nhds (isOpen_ne_fun (continuous_id.matrix_det) continuous_const) (by simp)
  obtain ⟨lev, hlev⟩ := lev_ex (Filter.inter_mem hV' hdet)
  refine ⟨lev + L₀, fun lv hlv s hs => ?_⟩
  obtain ⟨J, hJ, hint, hJeq⟩ := hu ω Φ hΦ hω σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ hE₁ hE₂ hc₁ hc₂ W₁ hW₁ W₂ hW₂ s
    (le_trans (le_max_left _ _) hs)
  refine ⟨J, hJ, ?_⟩
  have hn : ∀ u : kˣ, ((‖algebraMap k Q.x.K u‖ * ‖algebraMap k Q.x.K (G.c.σ u)‖ : ℝ) : ℂ) ≠ 0 := fun u => by
    simp [map_eq_zero]
  set κ : ℂ := ((‖algebraMap k Q.x.K c'‖ * ‖algebraMap k Q.x.K (G.c.σ c')‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) with hκ
  have hκ0 : κ ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (hn c')
  have hd0 : Q.splitProportionalityFactor c ω₁ ω₂ s ≠ 0 := by
    have hp : ∀ u : kˣ, ∀ w : ℂ, ((‖algebraMap k Q.x.K u‖ * ‖algebraMap k Q.x.K (G.c.σ u)‖ : ℝ) : ℂ) ^ w ≠ 0 :=
      fun u w h => hn u (Complex.cpow_eq_zero_iff _ _ |>.1 h).1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hp _ _) (hp _ _)) (Units.ne_zero _)) (Units.ne_zero _)
  have hd : Q.splitProportionalityFactor ![c 0 * c', c 1, c 2] ω₁ ω₂ s = Q.splitProportionalityFactor c ω₁ ω₂ s * κ := by
    simp only [QS.splitProportionalityFactor, hκ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Units.val_mul, map_mul, norm_mul]
    rw [show ‖algebraMap k Q.x.K (c 0)‖ * ‖algebraMap k Q.x.K c'‖ *
        (‖algebraMap k Q.x.K (G.c.σ (c 0))‖ * ‖algebraMap k Q.x.K (G.c.σ c')‖) =
        (‖algebraMap k Q.x.K (c 0)‖ * ‖algebraMap k Q.x.K (G.c.σ (c 0))‖) *
        (‖algebraMap k Q.x.K c'‖ * ‖algebraMap k Q.x.K (G.c.σ c')‖) by ring,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    ring
  set μ := (Measure.pi fun _ : Fin (r' + 1) => Q.D.dx).prod (Measure.pi fun _ : Fin (r' + 1) => Q.D.dx) with hμ
  set f : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) → ℂ := fun z =>
    Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ)
      W₁ W₂ s * (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) with hf'
  set S : ℕ → Set ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) := fun L =>
    {z | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ L ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ L} with hS
  have hmono : Monotone S := fun L L' hLL z hz i =>
    ⟨(hz i).1.trans (pow_le_pow_right₀ (q_gt Q.x).le hLL), (hz i).2.trans (pow_le_pow_right₀ (q_gt Q.x).le hLL)⟩
  have hU : (⋃ L, S L) = Set.univ := Set.eq_univ_of_forall fun z => by
    obtain ⟨L, hL'⟩ := pow_unbounded_of_one_lt ‖z‖ (q_gt Q.x)
    exact Set.mem_iUnion.2 ⟨L, fun i => ⟨(norm_le_pi_norm z.1 i).trans ((norm_fst_le z).trans hL'.le),
      (norm_le_pi_norm z.2 i).trans ((norm_snd_le z).trans hL'.le)⟩⟩
  have ht := tendsto_setIntegral_of_monotone (fun L => measurableSet_pairBox Q (r' + 1) L) hmono
    (show IntegrableOn f (⋃ L, S L) μ from hint.integrableOn)
  rw [hU, setIntegral_univ] at ht
  have key : ∀ L, Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) (lv L) (Q.latAvg (m + 1) r' L Φ)) W₁ W₂ s =
      (∫ z in S L, f z ∂μ) / κ := by
    intro L
    have htest : Q.Test ω (Q.latAvg (m + 1) r' L Φ) :=
      test_weightedAverage_split Q le_rfl hΦ (isCompact_pairBox Q (r' + 1) L) (measurableSet_pairBox Q (r' + 1) L)
        (fun z => (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ)) μ
    have hor := hit ω (Q.latAvg (m + 1) r' L Φ) (2 * L + lev) htest
      (latAvg_level Q (fun s' g₁ g₂ h₁ h₂ => hinvV s' g₁ g₂ (hlev g₁ h₁).1 (hlev g₂ h₂).1
        (isUnit_iff_ne_zero.2 (hlev g₁ h₁).2) (isUnit_iff_ne_zero.2 (hlev g₂ h₂).2)) L)
      (lv L) (by have := (hlv L).1; omega) (fun i => by have := (hlv L).2 i; omega)
    rw [eq_div_iff hκ0, ← hf ω Φ hΦ hω σ₁ σ₂ hg₁ hg₂ hE₁ hE₂ W₁ hW₁ W₂ hW₂ L s (le_trans (le_max_right _ _) hs),
      splitOrbitalZetaIntegral_eq₂ Q hW₁ κ s (fun g₁ g₂ => by rw [hor g₁ g₂]; push_cast; ring), mul_comm]
  simp only [key]
  rw [hd, hJeq, mul_div_mul_left _ _ hd0]
  exact ht.div_const κ

end ArtinGaloisProofs.SplitLatticeLimit

theorem ArtinGalois.EllipticWhittakerLocal.splitUnfoldingQuadraticGrowthOfParts_holds : ArtinGalois.EllipticWhittakerLocal.SplitUnfoldingQuadraticGrowthOfParts := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitUnfoldingQuadraticGrowthOfParts
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.SplitLatticeLimit.main
