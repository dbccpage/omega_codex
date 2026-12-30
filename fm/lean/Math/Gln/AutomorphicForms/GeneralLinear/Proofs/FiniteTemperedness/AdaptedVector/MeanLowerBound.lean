import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.AdaptedVector.LevelFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.CompactMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_good
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.FactorisationAtPlaces

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {v : Pl k} [AdeleTopologyProperties k]

theorem intg (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) {A : G k m → ℂ} (c : Continuous A) (h : ∀ y g, Uni y → ‖A (y * g)‖ = ‖A g‖) (cn : HasCompactSupportModUnipotent A) : Integrable A (qm k m 0) := by
  obtain ⟨Ω, hΩ, hs⟩ := cn
  obtain ⟨M, hM⟩ := (hΩ.image c.norm).bddAbove
  rw [← integrableOn_iff_integrable_of_support_subset (s := UnipotentSaturation₂ Ω) fun g hg => hs g hg]
  refine Measure.integrableOn_of_bounded (M := max M 0) (hn k m Ω hΩ).1.ne c.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  by_cases e : A g = 0
  · rw [e, norm_zero]; exact le_max_right _ _
  · obtain ⟨y, hy, hg⟩ := hs g e
    rw [← h y g hy]
    exact (hM ⟨_, hg, rfl⟩).trans (le_max_left _ _)

theorem unipotent_localComponent₄ (B : St_base) {y : G k n} (hy : Uni y) : Uni (gv v y) := ((((B.mat (Ad k) n).map _ (pv v)).2.2.2 y).2.2.2 0 (((B.mat _ n).z0 y).2.1.1 hy)).1

theorem fac (B : St_base) (hP : GlobalIntegralFactorisation₂) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (ht : t ≠ 0) {f : GL (Fin m) (v.adicCompletion k) → ℂ} (f1 : IsLeftUnipotentInvariant f) (f2 : IsRightCongruenceInvariant t f)
    {Fo : G k m → ℂ} (c : Continuous Fo) (h1 : IsLeftUnipotentInvariant Fo) (h2 : ∀ x h, Fo (h * finitePlaceEmbedding v x) = Fo h) (hi : Integrable (fun g => f (gv v g) * Fo g) (qm k m 0)) :
    ∫ g, f (gv v g) * Fo g ∂qm k m 0 = LocalTorusSeries v ϖ f * ∫ h in {h | NK v h}, Fo h ∂qm k m 0 := by
  choose ϖ₀ hϖ₀ using fun u : Pl k => GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif u
  have hϖ₁ : ∀ u, Unif u (Function.update ϖ₀ v ϖ u) := fun u => by
    by_cases h : u = v
    · subst h; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hϖ₀ u
  have := hP k m {v} _ (fun g => f (gv v g) * Fo g) Fo (Function.update (β := fun u : Pl k => GL (Fin m) (u.adicCompletion k) → ℂ) (fun _ => 1) v f) hϖ₁
    ⟨fun h => by simp, fun u hu => by rw [Finset.mem_singleton.1 hu]; exact h2⟩
    (fun u hu => by rw [Finset.mem_singleton.1 hu, Function.update_self]; exact ⟨f1, t, ht, fun κ a b => f2 κ ⟨a, b⟩⟩)
    (((f2.cont B ht).comp ((B.cmp k m).cont.2.2 v)).mul c).measurable c.measurable (fun y g hy => h1 y g hy.1) hi
  simpa using this

theorem psi_mul_psi_neg_eq_one (B : St_base) (x : Ad k) : psi (algebraMap k (Ad k) 1 * x) * psi (algebraMap k (Ad k) (-1) * x) = 1 := by
  rw [← (B.psi k).1, ← add_mul, ← map_add, add_neg_cancel, map_zero, zero_mul]
  simpa using (B.psi k).2.2.2.1 0

theorem pair (B : St_base) (hP : GlobalIntegralFactorisation₂) (hwh : ConverseTheoremPreliminaries.WhittakerReplacementInIntegral) (hj : Continuous (finitePlaceEmbedding v : GL (Fin m) (v.adicCompletion k) → G k m)) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (ht : t ≠ 0)
    {ψ : G k m → ℂ} (hψ : IsCuspForm ψ) {w κ} (hF : WhittakerFactorsAtPlace₂ v (-1) ψ w κ) (hw0 : w ≠ 0) (hw1 : IsLocalWhittakerType v (-1) w) (hw2 : IsRightCongruenceInvariant t w)
    {b : G k m → ℂ} (b1 : Continuous b) (b2 : ∀ x h, b (h * finitePlaceEmbedding v x) = b h)
    (b3 : ∀ y g, Uni y → psi (algebraMap k (Ad k) 1 * ev v (sup 0 (gv v y))) * b (y * g) = psi (algebraMap k (Ad k) 1 * sup 0 y) * b g) :
    ∃ z : ℂ, ∀ f : GL (Fin m) (v.adicCompletion k) → ℂ, IsLocalWhittakerType v 1 f → IsRightCongruenceInvariant t f → Integrable (fun g => f (gv v g) * b g) (qm k m 0) →
      ∫ g, f (gv v g) * b g * ψ g ∂qm k m 0 = LocalTorusSeries v ϖ (fun h => f h * w h) * z := by
  have C := B.cmp k m
  obtain ⟨C0, hC0⟩ := hψ.bdd
  set φ : AdelicBoundedContinuous k m := BoundedContinuousFunction.ofNormedAddCommGroup ψ hψ.cont C0 hC0 with hφ
  have hinv : IsInvariantRationalUnipotentFromRow m φ := fun γ g _ => hψ.inv γ g
  obtain ⟨L, -, hL⟩ := (B.co1 k m (-1)).clm 0
  have cW : Continuous (co (-1) 0 ψ) := by have := (L φ).continuous; rwa [hL] at this
  have bW : ∀ g, ‖co (-1) 0 ψ g‖ ≤ ‖L φ‖ := fun g => by have := (L φ).norm_coe_le_norm g; rwa [hL] at this
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hw0
  have hx₀ : w x₀ ≠ 0 := hx₀
  have mv : ∀ g : G k m, gv v (g * finitePlaceEmbedding v ((gv v g)⁻¹ * x₀)) = x₀ := fun g => by rw [map_mul, (C.jF v _).2.1, mul_inv_cancel_left]
  have cκ : Continuous κ := by
    have : κ = fun g => co (-1) 0 ψ (g * finitePlaceEmbedding v ((gv v g)⁻¹ * x₀)) / w x₀ := by
      funext g; rw [hF.1, mv, hF.2, mul_div_cancel_left₀ _ hx₀]
    rw [this]
    exact (cW.comp (continuous_id.mul (hj.comp ((C.cont.2.2 v).inv.mul continuous_const)))).div_const _
  have tκ : ∀ y g, Uni y → psi (algebraMap k (Ad k) (-1) * ev v (sup 0 (gv v y))) * κ (y * g) = psi (algebraMap k (Ad k) (-1) * sup 0 y) * κ g := fun y g hy => by
    have e := (B.co2 k m (-1) φ hinv 0).2.1 y (g * finitePlaceEmbedding v ((gv v g)⁻¹ * x₀)) (((B.mat _ m).z0 y).2.2.1.1 hy)
    change co (-1) 0 ψ _ = _ * co (-1) 0 ψ _ at e
    rw [hF.1, hF.1, map_mul, mv, hw1 _ _ (unipotent_localComponent₄ B hy), hF.2, ← mul_assoc y, hF.2] at e
    apply mul_left_cancel₀ hx₀
    linear_combination e
  refine ⟨∫ h in {h | NK v h}, b h * κ h ∂qm k m 0, fun f f1 f2 hi => ?_⟩
  have cf : Continuous fun g : G k m => f (gv v g) * b g := ((f2.cont B ht).comp (C.cont.2.2 v)).mul b1
  have e1 := hwh k m 1 _ φ cf.measurable (fun y g hy => by
    beta_reduce
    rw [map_mul, f1 _ _ (unipotent_localComponent₄ B hy)]
    linear_combination f (gv v g) * b3 y g hy) hinv hi
  change ∫ g, f (gv v g) * b g * ψ g ∂_ = ∫ g, f (gv v g) * b g * co (-1) 0 ψ g ∂_ at e1
  have e2 : ∀ g, f (gv v g) * b g * co (-1) 0 ψ g = (fun h => f h * w h) (gv v g) * (b g * κ g) := fun g => by rw [hF.1]; ring
  have hi2 := hi.mul_bdd cW.aestronglyMeasurable (Eventually.of_forall bW)
  simp only [e2] at hi2
  rw [e1]
  simp only [e2]
  refine fac B hP hϖ ht (f := fun h => f h * w h) (fun y g hy => ?_) (fun x hx g => by beta_reduce; rw [f2 x hx, hw2 x hx]) (b1.mul cκ) (fun y g hy => ?_) (fun x h => by beta_reduce; rw [b2, hF.2]) hi2
  · beta_reduce
    rw [f1 y g hy, hw1 y g hy]
    linear_combination f g * w g * psi_mul_psi_neg_eq_one B (ev v (sup 0 y))
  · have p1 := psi_mul_psi_neg_eq_one B (ev v (sup 0 (gv v y)))
    have p2 := psi_mul_psi_neg_eq_one B (sup 0 y)
    have := congrArg₂ (· * ·) (b3 y g hy) (tκ y g hy)
    beta_reduce at this ⊢
    linear_combination this - b (y * g) * κ (y * g) * p1 + b g * κ g * p2

theorem compactMean_ofReal (g : GL (Fin m) (v.adicCompletion k) → ℝ) : mK v (fun x => (g x : ℂ)) = ((∫ y in B0 k m, g (gv v y) ∂Measure.haar) / ((Measure.haar : Measure (G k m)) (B0 k m)).toReal : ℝ) := by
  unfold mK
  rw [integral_complex_ofReal]; push_cast; rfl

theorem exists_mul_le_re_compactMean (B : St_base) {t : v.adicCompletion k} (ht : t ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ g : GL (Fin m) (v.adicCompletion k) → ℝ, IsRightCongruenceInvariant t g → (∀ x, 0 ≤ g x) → ∀ κ ∈ KO v m,
    c * g κ ≤ (mK v fun x => (g x : ℂ)).re := by
  have C := B.cmp k m
  set U : Set (G k m) := B0 k m ∩ gv v ⁻¹' (KlS (B.bas k) C v t : Set _) with hU
  have ho := (isOpen_congruenceSubgroup₄ (B.bas k) C v ht).preimage (C.cont.2.2 v)
  have hUn : U ∈ 𝓝 (1 : G k m) := inter_mem (B0_nhd C) (ho.mem_nhds (by simp))
  have fin := B0_fin (B.om k m) C
  have hB : IsCompact (B0 k m) := ((B.om k m).cpt 2).of_isClosed_subset (GeneralLinearForms.Proofs₂.LocallyConstantCompactMean.B0_closed B.cmp) (baseSet_subset_omega_two C)
  have U0 : 0 < (Measure.haar : Measure (G k m)).real U :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ hUn).ne' ((measure_mono Set.inter_subset_left).trans_lt fin).ne
  have V0 : 0 < ((Measure.haar : Measure (G k m)) (B0 k m)).toReal := ENNReal.toReal_pos (B0_pos C).ne' fin.ne
  refine ⟨_, div_pos U0 V0, fun g g1 g2 κ hκ => ?_⟩
  rw [← compactMean_mul_left B.cmp v hκ, compactMean_ofReal fun x => g (κ * x), ofReal_re, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ V0.le
  have c : Continuous fun y : G k m => g (κ * gv v y) := (g1.cont B ht).comp (continuous_const.mul (C.cont.2.2 v))
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set (s := U) (c.continuousOn.integrableOn_compact hB) (Eventually.of_forall fun y => g2 _) Set.inter_subset_left.eventuallyLE)
  rw [setIntegral_congr_fun ((B0_meas B.cmp).inter ho.measurableSet) (g := fun _ => g κ) fun y hy => g1 _ hy.2 κ, setIntegral_const, smul_eq_mul]

end GeneralLinearForms.Proofs₂.FiniteTemperedness_good
