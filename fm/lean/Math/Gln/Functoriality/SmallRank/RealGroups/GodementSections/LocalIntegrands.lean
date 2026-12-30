import Gln.Functoriality.SmallRank.RealGroups.GodementSections.Density
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.UnipotentCoordinates
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.ArchimedeanLocalAssembly
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem em_cont : Continuous (em : G 𝕜 n → G 𝕜 (n + 1)) :=
  have c : Continuous fun g : Matrix (Fin n) (Fin n) 𝕜 => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) g := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
theorem tr_cont : Continuous (tr : G 𝕜 n → G 𝕜 n) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
theorem continuous_glDet₄ : Continuous (dt : G 𝕜 n → 𝕜) := Units.continuous_val.matrix_det
theorem ab_cont (s : ℂ) : Continuous fun h : G 𝕜 n => ab (dt h) s :=
  (Complex.continuous_ofReal.comp continuous_glDet₄.norm).cpow continuous_const fun h =>
    Or.inl (by simpa using glDet_ne_zero₂ h)
theorem ab_norm (h : G 𝕜 n) (s : ℂ) : ‖ab (dt h) s‖ = ‖dt h‖ ^ (dk 𝕜 * s.re) := by
  rw [ab, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (glDet_ne_zero₂ h))]; simp
theorem glDet_unipotent_mul₂ {u : G 𝕜 n} (hu : SymplecticTransfer.UniT u) (g) : dt (u * g) = dt g := by
  have : dt u = 1 := by
    rw [← Jac.uG_cU_of_uniT hu]; exact Jac.det_one_add_strictUpper _
  rw [determinant_mul_eq, this, one_mul]
theorem em_mul (a b : G 𝕜 n) : em (a * b) = em a * em b := map_mul _ _ _
theorem ps_not (b : Bool) (x : 𝕜) : ps b x * ps (!b) x = 1 := by
  rw [ps, ps, ← Complex.exp_add]; cases b <;> simp
theorem gauge_nonneg_gl₄ (β N) (g : G 𝕜 n) : 0 ≤ gg β N g := by
  have := fun a => (L.iwasawaDiag_pos g a).le
  refine mul_nonneg (Finset.prod_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (this a) _)
    (Real.rpow_nonneg (le_max_of_le_left (this a)) _)) (Finset.prod_nonneg fun p _ => ?_)
  have h1 := this p.1.1; have h2 := this p.1.2
  positivity
def AdjacentRankIntegrand (s : ℂ) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ) (h : G 𝕜 n) : ℂ := W (em h) * w h * ab (dt h) (s - 1 / 2)
theorem IA_mul_left_of_uniT {b : Bool} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ} (hW : GodementSections.IsUnipotentEquivariant b W) (hw : GodementSections.IsUnipotentEquivariant (!b) w) (s) (u) (hu : SymplecticTransfer.UniT u) (g) :
    AdjacentRankIntegrand s W w (u * g) = AdjacentRankIntegrand s W w g := by
  have e := ps_not b (SymplecticTransfer.supA u.val)
  have e2 : SymplecticTransfer.supA (em u).val = SymplecticTransfer.supA u.val := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup _ _
  rw [AdjacentRankIntegrand, AdjacentRankIntegrand, em_mul, hW (em u) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu), hw _ hu, glDet_unipotent_mul₂ hu, e2]
  linear_combination (W (em g) * w g * ab (dt g) (s - 1 / 2)) * e
def HasIntegrableMajorant (s : ℂ) (S : Set (G 𝕜 (n + 1))) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ) : Prop :=
  ∃ H : G 𝕜 n → ℝ, Continuous H ∧ (∀ u, SymplecticTransfer.UniT u → ∀ g, H (u * g) = H g) ∧ Integrable H (νS 𝕜 n) ∧ ∀ x ∈ S, ∀ h,
    ‖AdjacentRankIntegrand s (SymplecticTransfer.rt x W) w h‖ ≤ H h ∧ ‖AdjacentRankIntegrand (1 - s) (contragredientWhittaker (SymplecticTransfer.rt x W)) (contragredientWhittaker w) h‖ ≤ H h
theorem exists_integrable_gauge_majorant (hB : WhB) (hI : GaugeIntegrability₂) {β β' σ : ℝ} (b0 : 0 ≤ β) (b0' : 0 ≤ β') (h : β + β' < σ) : ∃ N, ∃ H : G 𝕜 n → ℝ,
    Continuous H ∧ (∀ u, SymplecticTransfer.UniT u → ∀ g, H (u * g) = H g) ∧ Integrable H (νS 𝕜 n) ∧
      ∀ h, H h = gg β N (em h) * gg β' 0 h * ‖dt h‖ ^ (dk 𝕜 * (σ - 1 / 2)) := by
  obtain ⟨N, i, -⟩ := (hI 𝕜 n β β' σ b0 b0').1 h
  have a := (hB 𝕜 (n + 1)).2.2.1 β N
  have b := (hB 𝕜 n).2.2.1 β' 0
  refine ⟨N, fun h => gg β N (em h) * gg β' 0 h * ‖dt h‖ ^ (dk 𝕜 * (σ - 1 / 2)), ((a.1.comp em_cont).mul b.1).mul (continuous_glDet₄.norm.rpow_const fun g => .inl (norm_ne_zero_iff.2 (glDet_ne_zero₂ g))),
    fun u hu g => ?_, i, fun _ => rfl⟩
  dsimp only
  rw [em_mul, a.2 (em u) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu), b.2 _ hu, glDet_unipotent_mul₂ hu]
theorem hasIntegrableMajorant_of_whittaker (hB : WhB) (hI : GaugeIntegrability₂) {α α' : ℝ} {s : ℂ} {S} (hS : IsCompact S) {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ}
    (a0 : 0 ≤ α) (a0' : 0 ≤ α') (h1 : α + α' < s.re) (h2 : s.re < 1 - α - α') (hW : WhittakerWithSharpGauge true α W) (hw : WhittakerWithSharpGauge false α' w) :
    HasIntegrableMajorant s S W w := by
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε > 0, α + ε + (α' + ε) < s.re ∧ α + ε + (α' + ε) < 1 - s.re :=
    ⟨min (s.re - α - α') (1 - s.re - α - α') / 3, by have := lt_min (a := 0) (b := s.re - α - α') (c := 1 - s.re - α - α') (by linarith) (by linarith); linarith,
      by have := min_le_left (s.re - α - α') (1 - s.re - α - α'); linarith,
      by have := min_le_right (s.re - α - α') (1 - s.re - α - α'); linarith⟩
  have key : ∀ σ : ℝ, α + ε + (α' + ε) < σ → ∃ H : G 𝕜 n → ℝ, Continuous H ∧ (∀ u, SymplecticTransfer.UniT u → ∀ g, H (u * g) = H g) ∧
      Integrable H (νS 𝕜 n) ∧ (∀ h, 0 ≤ H h) ∧ ∀ x ∈ S, ∀ h g g', (∀ N, gg (α + ε) N g = gg (α + ε) N (em h)) →
        gg (α' + ε) 0 g' = gg (α' + ε) 0 h → ‖W (g * x)‖ * ‖w g'‖ * ‖dt h‖ ^ (dk 𝕜 * (σ - 1 / 2)) ≤ H h := fun σ hσ => by
    obtain ⟨N, H, c, i, j, e⟩ := exists_integrable_gauge_majorant (𝕜 := 𝕜) (n := n) hB hI (by linarith) (by linarith) hσ
    obtain ⟨C, hC⟩ := hW.bd ε e0 N
    obtain ⟨C', hC'⟩ := hw.bd ε e0 0
    obtain ⟨D, hD⟩ := (hB 𝕜 (n + 1)).2.1 (α + ε) N (by linarith) S hS
    have H0 : ∀ h, 0 ≤ H h := fun h => by
      rw [e]; exact mul_nonneg (mul_nonneg (gauge_nonneg_gl₄ _ _ _) (gauge_nonneg_gl₄ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
    refine ⟨fun h => |C| * |D| * |C'| * H h, continuous_const.mul c, fun u hu g => by simp only [i u hu], j.const_mul _,
      fun h => mul_nonneg (by positivity) (H0 h), fun x hx h g g' eg eg' => ?_⟩
    have p1 : ‖W (g * x)‖ ≤ |C| * (|D| * gg (α + ε) N (em h)) := by
      refine (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (gauge_nonneg_gl₄ _ _ _)).trans
        (mul_le_mul_of_nonneg_left ((hD x hx g).trans ?_) (abs_nonneg _)))
      rw [eg]; exact mul_le_mul_of_nonneg_right (le_abs_self D) (gauge_nonneg_gl₄ _ _ _)
    have p2 : ‖w g'‖ ≤ |C'| * gg (α' + ε) 0 h := by
      rw [← eg']; exact (hC' _).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (gauge_nonneg_gl₄ _ _ _))
    have := mul_le_mul_of_nonneg_right (mul_le_mul p1 p2 (norm_nonneg _) ((norm_nonneg _).trans p1))
      (Real.rpow_nonneg (norm_nonneg (dt h)) (dk 𝕜 * (σ - 1 / 2)))
    refine this.trans (le_of_eq ?_)
    simp only [e]; ring
  obtain ⟨H, c, i, j, p, q⟩ := key _ e1
  obtain ⟨H', c', i', j', p', q'⟩ := key _ e2
  refine ⟨fun h => H h + H' h, c.add c', fun u hu g => by simp only [i u hu, i' u hu], j.add j', fun x hx h => ⟨?_, ?_⟩⟩
  · have := q x hx h (em h) h (fun _ => rfl) rfl
    rw [AdjacentRankIntegrand, norm_mul, norm_mul, ab_norm, show (s - 1 / 2).re = s.re - 1 / 2 by simp]
    exact this.trans (le_add_of_nonneg_right (p' h))
  · have := q' x hx h _ _ (fun N => (hB 𝕜 (n + 1)).1 _ N (em h)) ((hB 𝕜 n).1 _ 0 h)
    rw [AdjacentRankIntegrand, norm_mul, norm_mul, ab_norm, show (1 - s - 1 / 2).re = 1 - s.re - 1 / 2 by simp]
    exact this.trans (le_add_of_nonneg_left (p h))
theorem IA_mul_tw_tw (s c c' a : ℂ) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ) (h) :
    AdjacentRankIntegrand s (fun g => a * tw c W g) (tw c' w) h = a * AdjacentRankIntegrand (s + c + c') W w h := by
  have e : dt (em h) = dt h := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det _ _
  simp only [AdjacentRankIntegrand, tw, e]
  rw [show s + c + c' - 1 / 2 = c + c' + (s - 1 / 2) by ring, ab_add (glDet_ne_zero₂ h), ab_add (glDet_ne_zero₂ h)]
  ring
theorem hasIntegrableMajorant_detTwist {s c c' : ℂ} {S} (hS : IsCompact S) {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ} (h : HasIntegrableMajorant (s + c + c') S W w) :
    HasIntegrableMajorant s S (tw c W) (tw c' w) := by
  obtain ⟨H, c1, i, j, q⟩ := h
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (ab_cont (𝕜 := 𝕜) (n := n + 1) c).continuousOn
  refine ⟨fun h => B * H h, continuous_const.mul c1, fun u hu g => by simp only [i u hu], j.const_mul _, fun x hx h => ⟨?_, ?_⟩⟩
  · rw [rightTranslate_detTwist, IA_mul_tw_tw, norm_mul]
    exact mul_le_mul (hB x hx) (q x hx h).1 (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))
  · have e : contragredientWhittaker (SymplecticTransfer.rt x (tw c W)) = fun g => ab (dt x) c * tw (-c) (contragredientWhittaker (SymplecticTransfer.rt x W)) g := by
      rw [rightTranslate_detTwist, ← contragredientWhittaker_detTwist]; rfl
    rw [e, contragredientWhittaker_detTwist, IA_mul_tw_tw, norm_mul, show 1 - s + -c + -c' = 1 - (s + c + c') by ring]
    exact mul_le_mul (hB x hx) (q x hx h).2 (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))
variable (C : CF 𝕜)
theorem majorant_iterated_godement (hB : WhB) (hI : GaugeIntegrability₂) (hK : GodementStepPreservesGauge) (hT : GodementTranslationProperty) {m : ℕ} (Φ i μ Φ' i' μ') (s : ℂ) {S} (hS : IsCompact S)
    (hμ : Sh μ (m + 1 + 1)) (hμ' : Sh μ' (m + 1))
    (hs : ∀ a < m + 1 + 1, ∀ b < m + 1, 0 < (s + μ a + μ' b).re ∧ (s + μ a + μ' b).re < 1) :
    HasIntegrableMajorant s S (GodementTower C true Φ i μ (m + 1 + 1)) (GodementTower C false Φ' i' μ' (m + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((μ 0).re + (μ (m + 1)).re) / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℂ, c = (((μ' 0).re + (μ' m).re) / 2 : ℝ) := ⟨_, rfl⟩
  have hcr : c.re = ((μ 0).re + (μ (m + 1)).re) / 2 := by rw [hc]; exact Complex.ofReal_re _
  have hcr' : c'.re = ((μ' 0).re + (μ' m).re) / 2 := by rw [hc']; exact Complex.ofReal_re _
  have r0 := sh_rng (t := m + 1) hμ (a := m + 1) (by omega)
  have r0' := sh_rng (t := m) hμ' (a := m) (by omega)
  have s1 := hs 0 (by omega) 0 (by omega)
  have s2 := hs (m + 1) (by omega) m (by omega)
  simp only [Complex.add_re] at s1 s2
  have key := hasIntegrableMajorant_of_whittaker hB hI (s := s + c + c') hS (α := ((μ (m + 1)).re - (μ 0).re) / 2) (α' := ((μ' m).re - (μ' 0).re) / 2)
    (by linarith [r0.1]) (by linarith [r0'.1])
    (by simp only [Complex.add_re]; linarith) (by simp only [Complex.add_re]; linarith)
    (whittakerWithSharpGauge_godementTower C hK true Φ i (fun a => μ a + -c) _ (m + 1 + 1) fun a ha => by
      have := sh_rng (t := m + 1) hμ ha
      simp only [Complex.add_re, Complex.neg_re]
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    (whittakerWithSharpGauge_godementTower C hK false Φ' i' (fun a => μ' a + -c') _ (m + 1) fun a ha => by
      have := sh_rng (t := m) hμ' ha
      simp only [Complex.add_re, Complex.neg_re]
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
  have t := hasIntegrableMajorant_detTwist hS key
  have e1 : tw c (GodementTower C true Φ i (fun a => μ a + -c) (m + 1 + 1)) = GodementTower C true Φ i μ (m + 1 + 1) := by
    rw [← gt_tw C hT]; congr 1; funext a; simp
  have e2 : tw c' (GodementTower C false Φ' i' (fun a => μ' a + -c') (m + 1)) = GodementTower C false Φ' i' μ' (m + 1) := by
    rw [← gt_tw C hT]; congr 1; funext a; simp
  rwa [e1, e2] at t
theorem iterated_godement_isWhittaker (hK : GodementStepPreservesGauge) (b Φ i μ n) : ∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge b α (GodementTower C b Φ i μ n) :=
  ⟨∑ a ∈ Finset.range n, |(μ a).re|, Finset.sum_nonneg fun _ _ => abs_nonneg _, whittakerWithSharpGauge_godementTower C hK b Φ i μ _ n fun a ha =>
    Finset.single_le_sum (f := fun a => |(μ a).re|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 ha)⟩
theorem GT_congr (b i μ) {Φ Φ' : Tw 𝕜} (n : ℕ) (h : ∀ j < n, Φ j = Φ' j) : GodementTower C b Φ i μ n = GodementTower C b Φ' i μ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GodementTower, GodementTower, ih fun j hj => h j (by omega), h n (by omega)]
theorem rightTranslate_godementTower (hT : GodementTranslationProperty) (b Φ i μ n) (x) : ∃ Φ', SymplecticTransfer.rt x (GodementTower C b Φ i μ (n + 1)) = GodementTower C b Φ' i μ (n + 1) := by
  obtain ⟨Ψ, h⟩ := (hT 𝕜 C n b (i n) (μ n) (GodementTower C b Φ i μ n) (Φ n)).1 x
  refine ⟨Function.update Φ n Ψ, ?_⟩
  rw [GodementTower, GodementTower, h, Function.update_self, GT_congr C b i μ (Φ := Φ) (Φ' := Function.update Φ n Ψ) n fun j hj =>
    (Function.update_of_ne hj.ne _ _).symm]
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.ArchimedeanLocalAssembly
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem unipotentOfCoordinates_eq₂ (Y : NP n → 𝕜) : uN Y = Jac.uG Y := by
  have e : (of fun a c => if h : a < c then Y ⟨(a, c), h⟩ else if a = c then 1 else 0 : Matrix (Fin n) (Fin n) 𝕜) = (Jac.uG Y).val := by
    ext a c
    rw [Jac.unitriangularOf_val]
    by_cases h : a < c
    · simp [h, Jac.sU, Matrix.one_apply_ne h.ne]
    · simp [h, Jac.sU, Matrix.one_apply]
  rw [uN, e]
  exact Units.ext (Classical.epsilon_spec (p := fun g : G 𝕜 n => g.val = (Jac.uG Y).val) ⟨_, rfl⟩)
theorem ps_cont (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by unfold ps; fun_prop
theorem sup_cont : Continuous fun g : G 𝕜 n => SymplecticTransfer.supA g.val := by
  unfold SymplecticTransfer.supA
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact Units.continuous_val.matrix_elem _ _
  · exact continuous_const
def sY (Y : NP n → 𝕜) : NP n → 𝕜 := fun p => (-1) ^ (p.1.1.val + p.1.2.val) * Y p
theorem measurePreserving_sY : MeasurePreserving (sY : (NP n → 𝕜) → _) volume volume := by
  refine measurePreserving_pi (fun _ => volume) (fun _ => volume)
    (f := fun (p : NP n) (y : 𝕜) => (-1) ^ (p.1.1.val + p.1.2.val) * y) fun p => ?_
  rcases neg_one_pow_eq_or 𝕜 (p.1.1.val + p.1.2.val) with h | h
  · simp only [h, one_mul]; exact MeasurePreserving.id (volume : Measure 𝕜)
  · simpa [h] using Measure.measurePreserving_neg (volume : Measure 𝕜)
theorem sq1 (a : ℕ) : (-1 : 𝕜) ^ a * (-1) ^ a = 1 := by rw [← mul_pow]; simp
theorem uN_mul_eq_mul_uN_sY {e : G 𝕜 n} (he : e.val = diagonal fun a => (-1) ^ a.val) (Y) : uN Y * e = e * uN (sY Y) := Units.ext (by
  rw [unipotentOfCoordinates_eq₂, unipotentOfCoordinates_eq₂, Units.val_mul, Units.val_mul, he, Jac.unitriangularOf_val, Jac.unitriangularOf_val]
  ext a c
  rw [mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.add_apply]
  by_cases h : a < c
  · simp only [Jac.sU, dif_pos h, Matrix.one_apply_ne h.ne, sY, pow_add, zero_add]
    linear_combination (-(Y ⟨(a, c), h⟩ * (-1) ^ c.val)) * sq1 (𝕜 := 𝕜) a.val
  · simp only [Jac.sU, dif_neg h, add_zero, Matrix.one_apply]
    split_ifs with e
    · subst e; ring
    · simp)
theorem supA_uN_sY_eq_neg (Y : NP n → 𝕜) : SymplecticTransfer.supA (uN (sY Y)).val = -SymplecticTransfer.supA (uN Y).val := by
  rw [unipotentOfCoordinates_eq₂, unipotentOfCoordinates_eq₂, SymplecticTransfer.supA, SymplecticTransfer.supA, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · have e : c.val = a.val + 1 := by
      have := Fin.covBy_iff.1 h
      exact (Order.covBy_iff_add_one_eq.1 this).symm
    simp only [Jac.unitriangularOf_val, Matrix.add_apply, Jac.sU, dif_pos h.lt, Matrix.one_apply_ne h.lt.ne, sY, zero_add, e, pow_add]
    linear_combination (-(Y ⟨(a, c), h.lt⟩)) * sq1 (𝕜 := 𝕜) a.val
  · simp
theorem jac_sign {χ} {e : G 𝕜 n} (he : e.val = diagonal fun a => (-1) ^ a.val) : ∃ κ : ℂ, ∀ F, IsLowerBorelSection χ F → ∀ x g,
    LowerBorelJacquetIntegral false F (e * g * x) = κ * LowerBorelJacquetIntegral true F (g * x) := by
  refine ⟨∏ a, χ a (e.val a a) * ab (e.val a a) (-rhoB n a), fun F hF x g => ?_⟩
  have t : e.valᵀ.BlockTriangular id := by rw [he, diagonal_transpose]; exact blockTriangular_diagonal _
  have u : Continuous (uN : (NP n → 𝕜) → G 𝕜 n) := by rw [funext unipotentOfCoordinates_eq₂]; exact Jac.continuous_unitriangularOf
  have c : Continuous fun Y : NP n → 𝕜 => F (uN Y * (g * x)) * ps (!true) (SymplecticTransfer.supA (uN Y).val) :=
    (hF.1.comp (u.mul continuous_const)).mul ((ps_cont _).comp (sup_cont.comp u))
  have := integral_map (μ := volume) (measurePreserving_sY (𝕜 := 𝕜) (n := n)).measurable.aemeasurable (f := _) c.aestronglyMeasurable
  rw [measurePreserving_sY.map_eq] at this
  rw [LowerBorelJacquetIntegral, LowerBorelJacquetIntegral, this, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  dsimp only
  rw [supA_uN_sY_eq_neg, mul_assoc e, ← mul_assoc (uN Y), uN_mul_eq_mul_uN_sY he, mul_assoc e, hF.2 _ _ t, mul_assoc]
  congr 2
  simp [ps]
def rv {α : Type} [Zero α] (u : Fin n → α) (a : ℕ) : α := if h : a < n then u (Fin.rev ⟨a, h⟩) else 0
theorem reversedSeq_val {α : Type} [Zero α] (u : Fin n → α) (a : Fin n) : rv u a = u a.rev := by simp [rv]
theorem reversedSeq_of_lt {α : Type} [Zero α] (u : Fin n → α) {a : ℕ} (h : a < n) : rv u a = u (Fin.rev ⟨a, h⟩) := dif_pos h
theorem JbJ (b : G 𝕜 n) (a c) : (SymplecticTransfer.Jn n 𝕜 * b * SymplecticTransfer.Jn n 𝕜).val a c = b.val a.rev c.rev := by
  have e : ∀ x : Fin n, c = x.rev ↔ x = c.rev := fun x => by rw [eq_comm, Fin.rev_eq_iff]
  simp [Matrix.mul_apply, SymplecticTransfer.Jn_val, e]
theorem antidiagonal_mul_antidiagonal_mul_cancel (g : G 𝕜 n) : SymplecticTransfer.Jn n 𝕜 * (SymplecticTransfer.Jn n 𝕜 * g) = g := by rw [← mul_assoc, SymplecticTransfer.Jn_mul_self_eq_one, one_mul]
theorem cB_Jn_mul_mul_Jn_eq_prod (χ : Fin n → 𝕜 → ℂ) (b : G 𝕜 n) : BadulescuRenardClassification.cB χ (SymplecticTransfer.Jn n 𝕜 * b * SymplecticTransfer.Jn n 𝕜) =
    ∏ a, χ a.rev (b.val a a) * ab (b.val a a) (-rhoB n a) := by
  rw [BadulescuRenardClassification.cB, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun a _ => ?_
  have : rhoB n a.rev = -rhoB n a := by
    rw [rhoB, rhoB, Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  simp only [JbJ, Fin.revPerm_apply, Fin.rev_rev, this, ab]
theorem tri_rev {b : G 𝕜 n} : b.valᵀ.BlockTriangular id ↔ (SymplecticTransfer.Jn n 𝕜 * b * SymplecticTransfer.Jn n 𝕜).val.BlockTriangular id := by
  constructor
  · intro h a c l
    rw [JbJ]; exact h (i := c.rev) (j := a.rev) (Fin.rev_lt_rev.2 l)
  · intro h a c l
    have := h (i := c.rev) (j := a.rev) (Fin.rev_lt_rev.2 l)
    rwa [JbJ, Fin.rev_rev, Fin.rev_rev] at this
theorem lSec_rev_comp_Jn_mul {χ : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} (c : Continuous f)
    (h : ∀ b g : G 𝕜 n, b.val.BlockTriangular id → f (b * g) = BadulescuRenardClassification.cB χ b * f g) :
    IsLowerBorelSection (fun a => χ a.rev) fun g => f (SymplecticTransfer.Jn n 𝕜 * g) := ⟨c.comp (continuous_const.mul continuous_id), fun b g hb => by
  have := h _ (SymplecticTransfer.Jn n 𝕜 * g) (tri_rev.1 hb)
  rw [cB_Jn_mul_mul_Jn_eq_prod, mul_assoc, antidiagonal_mul_antidiagonal_mul_cancel, mul_assoc] at this
  exact this⟩
theorem imageSectionToRestrict_of {χ : Fin n → 𝕜 → ℂ} {F : G 𝕜 n → ℂ} (h : IsLowerBorelSection (fun a => χ a.rev) F) (b g : G 𝕜 n)
    (hb : b.val.BlockTriangular id) : F (SymplecticTransfer.Jn n 𝕜 * (b * g)) = BadulescuRenardClassification.cB χ b * F (SymplecticTransfer.Jn n 𝕜 * g) := by
  have e : SymplecticTransfer.Jn n 𝕜 * (SymplecticTransfer.Jn n 𝕜 * b * SymplecticTransfer.Jn n 𝕜) * SymplecticTransfer.Jn n 𝕜 = b := by
    rw [mul_assoc (SymplecticTransfer.Jn n 𝕜) b, antidiagonal_mul_antidiagonal_mul_cancel, mul_assoc, SymplecticTransfer.Jn_mul_self_eq_one, mul_one]
  have := h.2 (SymplecticTransfer.Jn n 𝕜 * b * SymplecticTransfer.Jn n 𝕜) (SymplecticTransfer.Jn n 𝕜 * g) (tri_rev.2 (by rwa [e]))
  rw [← cB_Jn_mul_mul_Jn_eq_prod, e, mul_assoc, antidiagonal_mul_antidiagonal_mul_cancel, mul_assoc] at this
  exact this
theorem dI_mul_left_of_norm_diag_eq_one {e : G 𝕜 n} (t : e.val.BlockTriangular id) (h : ∀ a, ‖e.val a a‖ = 1) (g) : dI (e * g) = dI g :=
  funext fun a => by rw [L.dI_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext t, h, one_mul]
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
end
end
