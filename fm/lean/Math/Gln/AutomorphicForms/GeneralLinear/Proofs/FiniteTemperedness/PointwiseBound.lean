import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.TorusBound
import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.HalfPlaneBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_ptF
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.FiniteTemperedness_rec

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m n : ℕ}

theorem act_left {H : Type} [Group H] (μ : H →₀ ℂ) (z : H) (w : H → ℂ) : act (μ.mapDomain (z * ·)) w = fun g => act μ w (g * z) := by
  funext g
  unfold act
  rw [Finsupp.sum_mapDomain_index_inj (mul_right_injective z)]
  simp only [mul_assoc]

theorem th_mul {R : Type} [CommRing R] (g y : GL (Fin n) R) : GammaMultiplicativity.th (g * y) = GammaMultiplicativity.th g * transposeInverse₃ y := by
  unfold GammaMultiplicativity.th; rw [transposeInv_mul₄, mul_assoc, mul_assoc, mul_assoc]

theorem smoothOfLevel_of_norm_le {t t' : v.adicCompletion k} (h : ‖t'‖ ≤ ‖t‖) {w : GL (Fin n) (v.adicCompletion k) → ℂ} (hw : GammaMultiplicativity.IsCongruenceRightInvariant v t w) : GammaMultiplicativity.IsCongruenceRightInvariant v t' w :=
  fun κ h1 h2 => hw κ h1 fun a b => (h2 a b).trans h

theorem exists_integral_level {t : v.adicCompletion k} (t0 : t ≠ 0) {w : GL (Fin n) (v.adicCompletion k) → ℂ} (hw : GammaMultiplicativity.IsCongruenceRightInvariant v t w) : ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ 1 ∧ GammaMultiplicativity.IsCongruenceRightInvariant v t' w := by
  by_cases h : ‖t‖ ≤ 1
  · exact ⟨t, t0, h, hw⟩
  · exact ⟨1, one_ne_zero, by simp, smoothOfLevel_of_norm_le (by rw [norm_one]; exact (not_le.1 h).le) hw⟩

theorem loc (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hi : LocalIwasawaDecomposition₃) (hcut : WhittakerRays.St_cut) (hF : AdicCompletionProperMeasure) (hthl : GammaMultiplicativity.InvolutionPreservesLocalWhittaker) (hactl : GammaMultiplicativity.TranslatesPreserveLocalWhittaker) (m0 : 0 < m)
    {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hw : GammaMultiplicativity.IsLocalWhittakerType v 1 w) {t : v.adicCompletion k} (t0 : t ≠ 0) (hl : GammaMultiplicativity.IsCongruenceRightInvariant v t w)
    (hZ : ∀ z, ∃ c : ℂ, ∀ g, w (blockScalarDiagonal (m + 1) z * g) = c * w g) (w0 : w ≠ 0)
    (hG : ∀ μ, HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → HasTemperedWhittakerBound v (act μ w)) : ∃ μ, act μ w ≠ 0 ∧ HasTorusBound₂ (act μ w) := by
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
  refine ⟨μ₀, fun h0 => ?_, dense hb hc hm hi (fun y g hy => by rw [g1 hw y g hy, norm_mul, pn, one_mul]) (fun z => ?_) g5 g6 g7 fun y hy => ?_⟩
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

variable [AdeleTopologyProperties k]
theorem lw_aJ_eq_act_lw (C : AdelicGLComponentProperties k n) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (μ) {F : G k n → ℂ} (hF : Continuous F) (y) : AdaptedFunctions.lw v 1 (aJ v μ F) y = act μ (AdaptedFunctions.lw v 1 F y) := by
  funext x
  have inj : Function.Injective (finitePlaceEmbedding v : GL (Fin n) _ → G k n) := fun a b h => by rw [← (C.jF v a).2.1, h, (C.jF v b).2.1]
  unfold AdaptedFunctions.lw aJ
  rw [hL k n 1 0 _ _ hF]
  unfold act
  rw [Finsupp.sum_mapDomain_index_inj inj]
  simp only [map_mul, mul_assoc]

omit [AdeleTopologyProperties k] in
theorem mem_span_iff_exists_aJ_eq (C : AdelicGLComponentProperties k n) {F ψ : G k n → ℂ} : ψ ∈ spn {v} F ↔ ∃ μ, aJ v μ F = ψ := by
  have inj : Function.Injective (finitePlaceEmbedding v : GL (Fin n) _ → G k n) := fun a b h => by rw [← (C.jF v a).2.1, h, (C.jF v b).2.1]
  rw [← sp_eq C, Sp, Finsupp.mem_span_range_iff_exists_finsupp]
  refine exists_congr fun μ => Eq.congr_left (funext fun g => ?_)
  unfold aJ act
  rw [Finsupp.sum_mapDomain_index_inj inj]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, localRightTranslation_apply, smul_eq_mul]

theorem co_fin (A : MirabolicExpansion.CoefficientOperatorProperties k n 1) {N : ℕ} (ψ : Fin N → G k n → ℂ) (h : ∀ r, IsCuspForm (ψ r)) : co 1 0 (∑ r, ψ r) = ∑ r, co 1 0 (ψ r) := by
  obtain ⟨L, -, hL⟩ := A.clm 0
  choose B hB using fun r => (h r).bdd
  let φ : Fin N → AdelicBoundedContinuous k n := fun r => BoundedContinuousFunction.ofNormedAddCommGroup (ψ r) (h r).cont (B r) (hB r)
  have : ∀ r, ψ r = ⇑(φ r) := fun r => rfl
  simp only [this, ← BoundedContinuousFunction.coe_sum, ← hL, map_sum]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → WhittakerRays.St_cut → GodementJacquet.AdicCompletionProperMeasure → GammaMultiplicativity.InvolutionPreservesLocalWhittaker → GammaMultiplicativity.TranslatesPreserveLocalWhittaker → GammaMultiplicativity.LocalWhittakerFactorHasLevel → MirabolicExpansion.St_co1 → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_irr → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.FinitePlaceFactorExists → FiniteTemperedness.LevelVectorSumOfSimpleVectors → FiniteTemperedness.St_ptF := by
  intro hb hc hp hm hi hcut hF hthl hactl hfkl h1 hL hlev hcl hirr hpc hpcF hssm k _ _ _ v m φ₀ hφ H ψ y hψ hy σ hσ
  have C := hc k (m + 1)
  obtain ⟨_, -, M, hM, hl⟩ := id hψ
  have hl' : Lev {v} M ψ := fun x g hx => hl x g ⟨hx.1, fun _ h => absurd trivial h, hx.2.2⟩
  have M0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  refine HasTorusBound₂.pt (hb k) C ?_ M0 (localWhittaker_mul_congruenceSubgroup h1 1 ((hlev k v _ M ψ).1 hl') y) σ hσ
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · exact tb0 _
  obtain ⟨N, χ, rfl, hχ⟩ := hssm k v _ ψ M hψ (hM.2.1 v) hl'
  have : AdaptedFunctions.lw v 1 (∑ r, χ r) y = fun g => ∑ r, AdaptedFunctions.lw v 1 (χ r) y g := by
    funext g; unfold AdaptedFunctions.lw; rw [co_fin (h1 k _ 1) χ fun r => (hχ r).1.1, Finset.sum_apply]
  rw [this]
  refine HasTorusBound₂.sum _ fun r => ?_
  obtain ⟨c1, c2, c3⟩ := hχ r
  obtain ⟨w, κ, hw⟩ := c3 1 one_ne_zero
  have e : ∀ y, AdaptedFunctions.lw v 1 (χ r) y = fun x => w (gv v y * x) * κ y := fun y => funext fun x => by
    unfold AdaptedFunctions.lw; rw [hw.1, hw.2, map_mul, (C.jF v x).2.1]
  have tz : HasTorusBound₂ fun _ : GL (Fin (m + 1)) (v.adicCompletion k) => (0 : ℂ) := fun _ _ _ => ⟨0, fun _ => by simp⟩
  by_cases k0 : κ y = 0
  · simpa only [e, k0, mul_zero] using tz
  by_cases w0 : w = 0
  · simpa only [e, w0, Pi.zero_apply, zero_mul] using tz
  obtain ⟨cf, -, M', -, hl₂⟩ := id c1
  obtain ⟨d1, t, t0, d2⟩ := hfkl k v _ 1 _ w κ M' cf.cont (fun γ g _ => cf.inv γ g) hl₂ hw fun h => k0 (congrFun h y)
  have e1 := e y
  simp only [hy, one_mul] at e1
  obtain ⟨μ, m1, m2⟩ := loc hb hc hp hm hi hcut hF hthl hactl m0 d1 t0 d2 (fun z => by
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

end GeneralLinearForms.Proofs₂.FiniteTemperedness_ptF
