import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.PointwiseBound
import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_ptF
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.FiniteTemperedness_rec GeneralLinearForms.Proofs₂.FiniteTemperedness_ptF

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m n : ℕ} {δ : ℝ}

def HasTorusBoundAtEachPoint (δ : ℝ) (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) : Prop := ∀ σ : ℝ, δ < σ → ∀ g, ∃ C : ℝ, ∀ t, ‖w (up m.le_succ (dg t) * g)‖ ≤ C * bd 1 σ t

theorem HasTorusBoundAtEachPoint.act {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : HasTorusBoundAtEachPoint δ w) (μ) : HasTorusBoundAtEachPoint δ (act μ w) := fun σ hσ g => by
  choose C hC using h σ hσ
  refine ⟨∑ y ∈ μ.support, ‖μ y‖ * C (g * y), fun t => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ t) (norm_nonneg _)

theorem HasTorusBoundAtEachPoint.sum {ι : Type} (s : Finset ι) {w : ι → GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : ∀ i, HasTorusBoundAtEachPoint δ (w i)) : HasTorusBoundAtEachPoint δ fun g => ∑ i ∈ s, w i g := fun σ hσ g => by
  choose C hC using fun i => h i σ hσ g
  exact ⟨∑ i ∈ s, C i, fun t => (norm_sum_le _ _).trans (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hC i t)⟩

theorem HasTorusBoundAtEachPoint.mul {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : HasTorusBoundAtEachPoint δ w) (c : ℂ) : HasTorusBoundAtEachPoint δ fun g => w g * c := fun σ hσ g => by
  obtain ⟨C, hC⟩ := h σ hσ g
  exact ⟨‖c‖ * C, fun t => by rw [norm_mul, mul_comm, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)⟩

theorem HasTorusBoundAtEachPoint.pt (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : HasTorusBoundAtEachPoint δ w) {t : v.adicCompletion k} (t0 : t ≠ 0)
    (hl : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t, ∀ g, w (g * κ) = w g) (σ : ℝ) (hσ : δ < σ) : UniformTorusBound 1 σ fun _ : Unit => w := fun Ω hΩ => by
  choose D hD using h σ hσ
  obtain ⟨s, hs⟩ := hΩ.elim_finite_subcover (fun g => {x | g⁻¹ * x ∈ KlS B C v t}) (fun g => (isOpen_congruenceSubgroup₄ B C v t0).preimage (continuous_const.mul continuous_id))
    fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩
  refine ⟨∑ g ∈ s, |D g|, fun _ t o ho => ?_⟩
  obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.1 (hs ho)
  have := hl _ hx (up m.le_succ (dg t) * g)
  rw [mul_assoc, mul_inv_cancel_left] at this
  beta_reduce
  rw [this]
  exact (hD g t).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun g => |D g|) (fun _ _ => abs_nonneg _) hg)) (bd_pos _ _ _).le)

theorem td0 (w : GL (Fin (0 + 1)) (v.adicCompletion k) → ℂ) : HasTorusBoundAtEachPoint δ w := fun σ _ g =>
  ⟨‖w (up (Nat.le_succ 0) (dg 1) * g)‖, fun t => by rw [Subsingleton.elim t 1]; simp [bd]⟩

theorem denseD (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hi : LocalIwasawaDecomposition₃) {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hN : ∀ y g, Uni y → ‖w (y * g)‖ = ‖w g‖)
    (hZ : ∀ z, ∃ c : ℂ, ∀ g, w (blockScalarDiagonal (m + 1) z * g) = c * w g) {t : v.adicCompletion k} (t0 : t ≠ 0) (t1 : ‖t‖ ≤ 1) (hl : GammaMultiplicativity.IsCongruenceRightInvariant v t w)
    (hG : ∀ y, IsUnipotentTrivialColumns₂ m y → BoundedCoefficients.GdD δ v fun g => w (g * transposeInverse₃ y)) : HasTorusBoundAtEachPoint δ w := fun σ hσ g => by
  obtain ⟨u, hu, h⟩ := nudge (hb k) (hc k _) t0 t1 g
  obtain ⟨z, p, y, hp, hy, e⟩ := cell _ h
  obtain ⟨y', h, hy', rfl⟩ := ((hm _ _).qz m m.le_succ p).1 hp
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif v
  obtain ⟨l, ⟨y₁, x, h1, hx, rfl⟩, -⟩ := hi k v m ϖ hϖ h
  obtain ⟨D, hD⟩ := hG y hy σ hσ
  obtain ⟨c, hz⟩ := hZ z
  set s : Fin m → (v.adicCompletion k)ˣ := fun j => ϖ ^ l j
  refine ⟨‖c‖ * (D * bd 1 σ s), fun τ => ?_⟩
  have q1 : IsUnipotentFromRow m (up m.le_succ (dg τ))⁻¹ := ((hm _ _).qs m).2.2 _ ((((hm _ _).up m m.le_succ _).2.1 m le_rfl).2 ((hm _ m).z0 _).2.2.2.2.1)
  have u1 := (((hm _ _).nor m m _ y' le_rfl q1 hy').1).1
  rw [inv_inv] at u1
  have u2 : Uni (up m.le_succ (dg τ * y₁ * (dg τ)⁻¹)) :=
    ((hm _ _).z0 _).1.2 ((((hm _ _).up m m.le_succ _).2.1 0 (Nat.zero_le _)).2 (((hm _ _).z0 _).1.1 (TorusLaurentExpansion.unipotent_diagonal_conj₂ τ h1)))
  rw [← hl u hu.1 hu.2, mul_assoc, e, mul_assoc, ← mul_assoc _ (blockScalarDiagonal _ _), ← scalar_mul_comm_gl₂, mul_assoc, hz,
    show up m.le_succ (dg τ) * (y' * up m.le_succ (y₁ * dg s * x) * transposeInverse₃ y) = (up m.le_succ (dg τ) * y' * (up m.le_succ (dg τ))⁻¹) * (up m.le_succ (dg τ * y₁ * (dg τ)⁻¹) *
      (up m.le_succ (dg (τ * s) * x) * transposeInverse₃ y)) by rw [(hm _ _).dg.1]; simp only [map_mul, map_inv]; group, norm_mul, hN _ _ u1, hN _ _ u2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hD _ x hx).trans_eq ?_) (norm_nonneg _)
  rw [bd_mul]; ring

theorem exists_act_ne_zero_and_torusBound (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hi : LocalIwasawaDecomposition₃) (hcut : WhittakerRays.St_cut) (hF : AdicCompletionProperMeasure) (hthl : GammaMultiplicativity.InvolutionPreservesLocalWhittaker) (hactl : GammaMultiplicativity.TranslatesPreserveLocalWhittaker) (m0 : 0 < m)
    {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hw : GammaMultiplicativity.IsLocalWhittakerType v 1 w) {t : v.adicCompletion k} (t0 : t ≠ 0) (hl : GammaMultiplicativity.IsCongruenceRightInvariant v t w)
    (hZ : ∀ z, ∃ c : ℂ, ∀ g, w (blockScalarDiagonal (m + 1) z * g) = c * w g) (w0 : w ≠ 0)
    (hG : ∀ μ, HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → BoundedCoefficients.GdD δ v (act μ w)) : ∃ μ, act μ w ≠ 0 ∧ HasTorusBoundAtEachPoint δ (act μ w) := by
  have := (hF k v).1
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 w0
  set g₁ := (GammaMultiplicativity.th 1)⁻¹ * g₀
  have e1 : act ((Finsupp.single 1 1).mapDomain (· * g₁)) w = fun g => w (g * g₁) := by rw [GammaLocalIntegralEvaluation.act_tr, GammaLocalIntegralEvaluation.act_one]
  obtain ⟨a1, -, a2⟩ := hactl k v _ 1 t w ((Finsupp.single 1 1).mapDomain (· * g₁)) t0
  rw [e1] at a1 a2
  obtain ⟨t₁, b0, -, b2⟩ := a2 hl
  obtain ⟨t₂, c0, c1, c2⟩ := exists_integral_level b0 b2
  obtain ⟨μ, t₃, A, d0, d1, hA, -, H⟩ := CutoffVectorConstruction.exists_cutoff_act hb hc hp hm hcut v m 1 t₂ one_ne_zero m0 c0 c1 fun x hx => chi_one hb hp (Or.inl rfl) x (hx.trans c1)
  obtain ⟨f1, f2, -, -, f3⟩ := hthl k v _ 1 t₂ fun g => w (g * g₁)
  obtain ⟨H1, H2⟩ := H _ (f1 (a1 hw)) (f2 c2)
  have f4 := f3 μ
  rw [← GammaLocalIntegralEvaluation.act_tr] at f4
  set μ₀ := (μ.mapDomain transposeInverse₃).mapDomain (· * g₁)
  rw [← f4] at H1 H2
  have pn : ∀ x : Ad k, ‖psi x‖ = 1 := (hp k).2.1
  obtain ⟨g1, -, g2⟩ := hactl k v _ 1 t w μ₀ t0
  obtain ⟨t₄, g3, -, g4⟩ := g2 hl
  obtain ⟨t₅, g5, g6, g7⟩ := exists_integral_level g3 g4
  refine ⟨μ₀, fun h0 => ?_, denseD hb hc hm hi (fun y g hy => by rw [g1 hw y g hy, norm_mul, pn, one_mul]) (fun z => ?_) g5 g6 g7 fun y hy => ?_⟩
  · obtain ⟨b, η, -, -, -, e⟩ := H2 1 (hA 1 ⟨one_mem _, fun a b => by simp⟩)
    rw [h0] at e
    have e2 := congrArg norm e
    simp only [Function.comp_apply, Pi.zero_apply, norm_zero, norm_mul, pn, one_mul, g₁, mul_inv_cancel_left] at e2
    exact hg (norm_eq_zero.1 e2.symm)
  · obtain ⟨c, hz⟩ := hZ z
    exact ⟨c, fun g => by simp only [act, Finsupp.sum, mul_assoc, hz, Finset.mul_sum, mul_left_comm c]⟩
  · rw [← act_left]
    refine hG _ ⟨KO v m, ZonalSphericalFunction.isCompact_integralGL₈ (hc k m) v, fun x hx => ?_⟩
    rw [act_left] at hx
    beta_reduce at hx
    have q1 : IsUnipotentFromRow m (up m.le_succ x)⁻¹ := ((hm _ _).qs m).2.2 _ ((((hm _ _).up m m.le_succ _).2.1 m le_rfl).2 ((hm _ m).z0 _).2.2.2.2.1)
    have u1 := (((hm _ _).nor m m _ y le_rfl q1 hy).1).1
    have := (hthl k v _ 1 t _).1 (g1 hw) _ (up m.le_succ x) u1
    rw [inv_inv, inv_mul_cancel_right, Function.comp_apply, th_mul] at this
    rw [this] at hx
    obtain ⟨b, η, hb', hη, e, -⟩ := H2 x (by_contra fun h => hx (by rw [H1 x h, mul_zero]))
    exact ⟨b⁻¹, TorusLaurentExpansion.uni_inv hm hb', by rw [e, inv_mul_cancel_left]; exact hη.1⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → WhittakerRays.St_cut → GodementJacquet.AdicCompletionProperMeasure → GammaMultiplicativity.InvolutionPreservesLocalWhittaker → GammaMultiplicativity.TranslatesPreserveLocalWhittaker → GammaMultiplicativity.LocalWhittakerFactorHasLevel → MirabolicExpansion.St_co1 → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_irr → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.FinitePlaceFactorExists → FiniteTemperedness.LevelVectorSumOfSimpleVectors → BoundedCoefficients.St_ptF := by
  intro hb hc hp hm hi hcut hF hthl hactl hfkl h1 hL hlev hcl hirr hpc hpcF hssm k _ _ _ v m δ φ₀ hφ H ψ y hψ hy σ hσ
  have C := hc k (m + 1)
  obtain ⟨_, -, M, hM, hl⟩ := id hψ
  have hl' : Lev {v} M ψ := fun x g hx => hl x g ⟨hx.1, fun _ h => absurd trivial h, hx.2.2⟩
  have M0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  refine HasTorusBoundAtEachPoint.pt (hb k) C ?_ M0 (localWhittaker_mul_congruenceSubgroup h1 1 ((hlev k v _ M ψ).1 hl') y) σ hσ
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · exact td0 _
  obtain ⟨N, χ, rfl, hχ⟩ := hssm k v _ ψ M hψ (hM.2.1 v) hl'
  have : AdaptedFunctions.lw v 1 (∑ r, χ r) y = fun g => ∑ r, AdaptedFunctions.lw v 1 (χ r) y g := by
    funext g; unfold AdaptedFunctions.lw; rw [co_fin (h1 k _ 1) χ fun r => (hχ r).1.1, Finset.sum_apply]
  rw [this]
  refine HasTorusBoundAtEachPoint.sum _ fun r => ?_
  obtain ⟨c1, c2, c3⟩ := hχ r
  obtain ⟨w, κ, hw⟩ := c3 1 one_ne_zero
  have e : ∀ y, AdaptedFunctions.lw v 1 (χ r) y = fun x => w (gv v y * x) * κ y := fun y => funext fun x => by
    unfold AdaptedFunctions.lw; rw [hw.1, hw.2, map_mul, (C.jF v x).2.1]
  have tz : HasTorusBoundAtEachPoint δ fun _ : GL (Fin (m + 1)) (v.adicCompletion k) => (0 : ℂ) := fun _ _ _ => ⟨0, fun _ => by simp⟩
  by_cases k0 : κ y = 0
  · simpa only [e, k0, mul_zero] using tz
  by_cases w0 : w = 0
  · simpa only [e, w0, Pi.zero_apply, zero_mul] using tz
  obtain ⟨cf, -, M', -, hl₂⟩ := id c1
  obtain ⟨d1, t, t0, d2⟩ := hfkl k v _ 1 _ w κ M' cf.cont (fun γ g _ => cf.inv γ g) hl₂ hw fun h => k0 (congrFun h y)
  have e1 := e y
  simp only [hy, one_mul] at e1
  obtain ⟨μ, m1, m2⟩ := exists_act_ne_zero_and_torusBound hb hc hp hm hi hcut hF hthl hactl m0 d1 t0 d2 (fun z => by
    obtain ⟨P, -, p1, -⟩ := hpcF k v
    obtain ⟨c, hz⟩ := cf.cen (P.ι z)
    refine ⟨c, fun g => mul_right_cancel₀ k0 ?_⟩
    rw [mul_assoc, ← congrFun e1, ← congrFun e1]
    unfold AdaptedFunctions.lw
    rw [map_mul, ← (p1 _).1, (hpc k _ P _).dg.2.1, ← mul_assoc, ← scalar_mul_comm_gl₂, mul_assoc]
    exact (h1 k _ 1).cen 0 _ _ _ hz _) w0 fun μ => H m0 _ w κ μ c1 hw
  have e2 : AdaptedFunctions.lw v 1 (aJ v μ (χ r)) y = fun x => act μ w x * κ y := by
    rw [lw_aJ_eq_act_lw C hL _ cf.cont, e1]; funext x; simp only [act, Finsupp.sum, Finset.sum_mul, mul_assoc]
  have s1 : aJ v μ (χ r) ∈ spn {v} (χ r) := (mem_span_iff_exists_aJ_eq C).2 ⟨μ, rfl⟩
  have n0 : aJ v μ (χ r) ≠ 0 := fun h => m1 (funext fun x => by
    have z := congrFun e2 x
    have z0 : co 1 0 (0 : G k (m + 1) → ℂ) = 0 := hL k _ 1 0 0 _ cf.cont
    rw [h, AdaptedFunctions.lw, z0] at z
    exact (mul_eq_zero.1 z.symm).resolve_right k0)
  obtain ⟨ν, hν⟩ := (mem_span_iff_exists_aJ_eq C).1 (hirr k v _ _ M c1 (hM.2.1 v) c2 _ s1 n0)
  rw [← hν, lw_aJ_eq_act_lw C hL _ (hcl k _ _ _ _ c1 s1 n0).1.cont, e2]
  exact (m2.mul _).act ν

end GeneralLinearForms.Proofs₂.BoundedCoefficients_ptF
