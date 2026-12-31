import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.OneLine
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicMeanGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.BlockUnfolding (co_mulC)

theorem near_one {A : Type} [NormedRing A] [CompleteSpace A] (f : Aˣ → ℂ) {ε₀ d : ℝ} (h0 : 0 < ε₀) (hd : 0 < d)
    (cont : ContinuousOn f {t | ‖t.val - 1‖ ≤ ε₀}) : ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ t : Aˣ, ‖t.val - 1‖ ≤ ε → ‖f t - f 1‖ ≤ d := by
  have h1 : (1 : Aˣ) ∈ {t : Aˣ | ‖t.val - 1‖ ≤ ε₀} := by simp [h0.le]
  have ev : ∀ᶠ t in 𝓝[{t : Aˣ | ‖t.val - 1‖ ≤ ε₀}] 1, ‖f t - f 1‖ ≤ d := by
    have := (cont 1 h1).eventually (Metric.closedBall_mem_nhds (f 1) hd)
    filter_upwards [this] with t ht
    simpa [dist_eq_norm] using ht
  rw [eventually_nhdsWithin_iff, Units.isOpenEmbedding_val.isInducing.nhds_eq_comap, eventually_comap] at ev
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ev
  refine ⟨min δ ε₀, lt_min d0 h0, min_le_right _ _, fun t ht => ?_⟩
  refine hδ (x := t.val) ?_ t rfl (ht.trans (min_le_right _ _))
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact ht.trans (min_le_left _ _)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem weightedMean_differentiable_bounded_ne_zero {c : k} {r : ℕ} {ε ε₀ : ℝ} {ν : Measure (GL (Fin (m + 1)) (EE k))} {β κ ak} (KD : ArchimedeanKernelData c r ε ν β κ ak)
    {Wf : ℂ → GL (Fin (m + 1)) (EE k) → ℂ} (W : WhittakerFamilyData ε₀ Wf) (e0 : ε ≤ ε₀)
    (nr : ∀ t : GL (Fin (m + 1)) (EE k), ‖t.val - 1‖ ≤ ε → ‖Wf 0 t - Wf 0 1‖ ≤ ‖Wf 0 1‖ / 2) :
    Differentiable ℂ (wI ν β Wf) ∧ (∀ R : ℝ, ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖wI ν β Wf z‖ ≤ B) ∧ wI ν β Wf 0 ≠ 0 := by
  have sp : ∀ t, β t ≠ 0 → ‖t.val - 1‖ ≤ ε₀ := fun t ht => (KD.sup t ht).trans e0
  have bd : ∀ R : ℝ, ∃ B, ∀ (z : ℂ) t, |z.re| ≤ R → β t ≠ 0 → ‖Wf z t‖ ≤ B := fun R => by
    obtain ⟨B, hB⟩ := W.bd R
    exact ⟨B, fun z t hz ht => hB z t hz (sp t ht)⟩
  have ct : ∀ z, ContinuousOn (Wf z) {t | β t ≠ 0} := fun z => (W.cont z).mono fun t ht => sp t ht
  refine ⟨differentiable_weightedMean KD.mb KD.pos KD.int (fun t ht => W.ent t (sp t ht)) bd ct, weightedMean_bounded_on_strip KD.pos KD.int bd, fun h => ?_⟩
  have := norm_weightedMean_sub_le KD.mb KD.pos KD.int 0 (ct 0) (Wf 0 1) (‖Wf 0 1‖ / 2) fun t ht => nr t (KD.sup t ht)
  rw [h, zero_sub, norm_neg] at this
  have p : 0 < ‖Wf 0 1‖ := norm_pos_iff.2 W.ne
  linarith

theorem sbd {w cc : ℂ} {B : ℝ} (hw : ‖w‖ ≤ B) (hc : 1 / 2 ≤ ‖cc‖) : ‖w / cc‖ ≤ 2 * B := by
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg w]

def gluing₂ (R : ℝ) (G1 G2 : ℂ → G k n → ℂ) (z : ℂ) : G k n → ℂ := if z.re = R then G1 z else G2 z

theorem glue_eq_left_or_right_of_abs_re_eq {R : ℝ} (hR : 0 < R) (G1 G2 : ℂ → G k n → ℂ) {z : ℂ} (hz : |z.re| = R) :
    (z.re = R ∧ gluing₂ R G1 G2 z = G1 z) ∨ (z.re = -R ∧ gluing₂ R G1 G2 z = G2 z) := by
  rcases eq_or_eq_neg_of_abs_eq hz with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg (by rw [h]; linarith)⟩

theorem glue [AdeleTopologyProperties k] (ht : AdelicHeightRules k n) {c : k} {S : Finset (Pl k)} {a b : Sys k} {R : ℝ} (hR : 0 < R) {M' : (Ad k)ˣ} {r l : ℕ} {ω ω' : (Ad k)ˣ → ℂ}
    {G1 G2 : ℂ → G k n → ℂ} (P1 : VerticalLineProperties S a b R M' r l ω ω' G1) (P2 : VerticalLineProperties S a b (-R) M' r l ω ω' G2) (md : IsModulus₂ S M')
    {F : G k n → ℂ → ℂ} {W : ℂ → ℂ} {D : Set (G k n)} (dense : Dense D)
    (ent : ∀ g ∈ D, Differentiable ℂ (F g) ∧ (∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖F g z‖ ≤ B) ∧ ∀ z : ℂ, |z.re| = R → F g z = gluing₂ R G1 G2 z g)
    (one : Differentiable ℂ W ∧ (∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖W z‖ ≤ B) ∧ W 0 ≠ 0 ∧ ∀ z : ℂ, |z.re| = R → co c 0 (gluing₂ R G1 G2 z) 1 = W z) :
    TwoLineAutomorphicFamily c S a b R (gluing₂ R G1 G2) F W D := by
  have p : ∀ x : G k n, 0 ≤ hh x ^ r := fun x => pow_nonneg (zero_le_one.trans (ht.one x).1) r
  refine ⟨dense, ent, ?_, fun g₀ ε hε => ?_, fun z hz => ?_, ⟨M', md, fun z hz => ?_⟩, fun z hz => ?_, fun t => ?_, one⟩
  · obtain ⟨C1, h1⟩ := P1.mg
    obtain ⟨C2, h2⟩ := P2.mg
    refine ⟨max C1 C2, r, fun z hz g => ?_⟩
    rcases glue_eq_left_or_right_of_abs_re_eq hR G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact (h1 z h g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (p g))
    · exact (h2 z h g).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (p g))
  · obtain ⟨U1, u1, h1⟩ := P1.eqc g₀ ε hε
    obtain ⟨U2, u2, h2⟩ := P2.eqc g₀ ε hε
    refine ⟨U1 ∩ U2, inter_mem u1 u2, fun g hg z hz => ?_⟩
    rcases glue_eq_left_or_right_of_abs_re_eq hR G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact h1 g hg.1 z h
    · exact h2 g hg.2 z h
  · rcases glue_eq_left_or_right_of_abs_re_eq hR G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact P1.inv z h
    · exact P2.inv z h
  · rcases glue_eq_left_or_right_of_abs_re_eq hR G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact P1.lev z h
    · exact P2.lev z h
  · rcases glue_eq_left_or_right_of_abs_re_eq hR G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact P1.sat z h
    · exact P2.sat z h
  · refine ⟨ω t * ω' t, l * ln t, fun z hz g => ?_⟩
    have ee : exp (-z * ((l * ln t : ℝ) : ℂ)) = exp (-z * l * ln t) := by push_cast; rw [mul_assoc]
    rw [ee]
    rcases glue_eq_left_or_right_of_abs_re_eq hR G1 G2 hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact P1.cen z h t g
    · exact P2.cen z h t g

theorem val2 [AdeleTopologyProperties k] {c : k} {μ : G k (m + 1) →₀ ℂ} {Φ : G k (m + 1) → ℂ} {cc w w' : ℂ} {Sr : G k (m + 1) → ℂ} {P : G k (m + 1) → Prop} (hcc : 1 / 2 ≤ ‖cc‖)
    (h : co c 0 (act μ Φ) 1 = cc * w ∧ ∀ x, P x → act μ Φ x = cc * w * Sr x) :
    co c 0 (fun g => act μ Φ g * (w' / cc)) 1 = w * w' ∧ ∀ x, P x → act μ Φ x * (w' / cc) = w * w' * Sr x := by
  have c0 : cc ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨?_, fun x hx => ?_⟩
  · rw [co_mulC, h.1]; field_simp
  · rw [h.2 x hx]; field_simp

end GeneralLinearForms.Proofs₂.HolomorphicMeanGluing
