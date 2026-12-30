import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.TateMethod
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc glOneEntry_mul continuous_glOneEntry)
def TotallyComplexSumsConverge : Prop := ∀ (k : Fld) [NumberField k] (D : FiniteSchwartzBruhatData k) (F : CP k → ℂ → ℂ), IsTotallyComplex k →
  (∀ w, Continuous (fun g : GL (Fin 1) ℂ => F w (en g)) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖F w y‖ * (1 + ‖y‖) ^ N ≤ C) →
  (∀ x, Summable fun a : kˣ => IdelicSchwartzBruhatFunction D F (sc a * x)) ∧ Continuous (fun y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 => ∑' a : kˣ, IdelicSchwartzBruhatFunction D F (sc a * (y, 1))) ∧
  ∀ᶠ z in 𝓝 (1 : GL (Fin 1) (FiniteAdeles₄ k)), ∀ g : _root_.RankinSelbergTheory.G k 1, IdelicSchwartzBruhatFunction D F (g.1, g.2 * z) = IdelicSchwartzBruhatFunction D F g
namespace SchwartzBruhatLocalData
variable {k : Fld} [NumberField k] (D : FiniteSchwartzBruhatData k)
theorem entry_scalar_eq_complex_embedding (a : kˣ) (w : CP k) : en ((sc a).1.2 w) = coE w (a : k) := by
  simp [sc, rationalToAdelicGL₄, en]
theorem entry_one₂ : en (1 : GL (Fin 1) ℂ) = 1 := by simp [en]
theorem complex_embedding_eq_entry_mul_entry_inv (a : kˣ) (y : GL (Fin 1) ℂ) (w : CP k) : coE w (a : k) = en ((sc a).1.2 w * y) * en y⁻¹ := by
  rw [glOneEntry_mul, mul_assoc, ← glOneEntry_mul, mul_inv_cancel, entry_one₂, mul_one, entry_scalar_eq_complex_embedding]
theorem P_y (a : kˣ) (y y' : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1) (z : GL (Fin 1) (FiniteAdeles₄ k)) : P D (sc a * (y, z)) = P D (sc a * (y', z)) := rfl
section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable (s : Finset (CP k)) (hs : ∀ w, w ∈ s)
include hs
theorem mix (tc : IsTotallyComplex k) {M : ℝ} (M0 : 0 ≤ M) (x : k) (b : CP k → ℂ) (h : ∀ w, ‖coE w x‖ ≤ M * ‖b w‖) :
    ‖mixedEmbedding k x‖ ≤ M * ∏ w ∈ s, (1 + ‖b w‖) := by
  have pos : 0 ≤ M * ∏ w ∈ s, (1 + ‖b w‖) := mul_nonneg M0 (Finset.prod_nonneg fun _ _ => by positivity)
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg pos).2 fun w => absurd w.2 ?_) ((pi_norm_le_iff_of_nonneg pos).2 fun w => ?_)
  · exact InfinitePlace.not_isReal_iff_isComplex.2 (tc.isComplex w.1)
  · have e : (mixedEmbedding k x).2 w = coE w x := rfl
    rw [e]
    have h' : ∏ w' ∈ s, (if w' = w then 1 + ‖b w‖ else 1) ≤ ∏ w' ∈ s, (1 + ‖b w'‖) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) fun w' _ => ?_
      split_ifs with c
      · rw [c]
      · linarith [norm_nonneg (b w')]
    simp only [Finset.prod_ite_eq', hs, if_true] at h'
    refine (h w).trans (mul_le_mul_of_nonneg_left ?_ M0)
    linarith
theorem arch (tc : IsTotallyComplex k) {F : CP k → ℂ → ℂ} {C : CP k → ℝ} {n : ℕ} (hC : ∀ w y, ‖F w y‖ * (1 + ‖y‖) ^ n ≤ C w)
    {M : ℝ} (M0 : 0 ≤ M) (a : kˣ) (y : CP k → GL (Fin 1) ℂ) (hy : ∀ w, ‖en (y w)⁻¹‖ ≤ M) :
    ‖∏ w ∈ s, F w (en ((sc a).1.2 w * y w))‖ * ‖mixedEmbedding k (a : k)‖ ^ n ≤ M ^ n * ∏ w ∈ s, C w := by
  set b : CP k → ℂ := fun w => en ((sc a).1.2 w * y w)
  have h1 := mix s hs tc M0 (a : k) b fun w => by
    rw [complex_embedding_eq_entry_mul_entry_inv a (y w) w, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hy w) (norm_nonneg _)
  set Q := ∏ w ∈ s, (1 + ‖b w‖)
  have h2 : ‖∏ w ∈ s, F w (b w)‖ * Q ^ n ≤ ∏ w ∈ s, C w := by
    rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => hC w _
  calc ‖∏ w ∈ s, F w (b w)‖ * ‖mixedEmbedding k (a : k)‖ ^ n
      ≤ ‖∏ w ∈ s, F w (b w)‖ * (M * Q) ^ n := by gcongr
    _ = M ^ n * (‖∏ w ∈ s, F w (b w)‖ * Q ^ n) := by rw [mul_pow]; ring
    _ ≤ M ^ n * ∏ w ∈ s, C w := by gcongr
omit hs in
theorem summable_norm_finitePart_mul_rpow_neg (x : _root_.RankinSelbergTheory.G k 1) {b : ℝ} (hb : Module.finrank ℚ k < b) :
    Summable fun a : kˣ => ‖P D (sc a * x)‖ * ‖mixedEmbedding k (a : k)‖ ^ (-b) := by
  obtain ⟨N, N0, hN⟩ := P_sup D x
  obtain ⟨M, hM⟩ := P_bd D
  let B : k → ℂ := fun c => if h : c = 0 then 0 else P D (sc (Units.mk0 c h) * x)
  have eB : ∀ a : kˣ, B a = P D (sc a * x) := fun a => by simp [B, a.ne_zero]
  have good : ClassFieldsTheory.Th.Good B := by
    refine ⟨⟨N, N0, fun c hc => ?_⟩, M ⊔ 0, fun c => ?_⟩
    · have c0 : c ≠ 0 := by rintro rfl; simp [B] at hc
      have := hN (Units.mk0 c c0) (by rw [← eB]; simpa using hc)
      simpa using this
    · by_cases c0 : c = 0
      · simp [B, c0]
      · simpa [B, c0] using Or.inl (hM _)
  exact ((good.sum hb).comp_injective Units.val_injective).congr fun a => by
    simp only [Function.comp, eB]
theorem dom (tc : IsTotallyComplex k) {F : CP k → ℂ → ℂ} (hF : ∀ w, ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖F w y‖ * (1 + ‖y‖) ^ N ≤ C)
    (z : GL (Fin 1) (FiniteAdeles₄ k)) {M : ℝ} (M0 : 0 ≤ M) : ∃ u : kˣ → ℝ, Summable u ∧ ∀ (a : kˣ) (y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1),
      (∀ w, ‖en (y.2 w)⁻¹‖ ≤ M) → ‖(∏ w ∈ s, F w (en ((sc a).1.2 w * y.2 w))) * P D (sc a * (y, z))‖ ≤ u a := by
  set n : ℕ := Module.finrank ℚ k + 1 with hn
  have hb : (Module.finrank ℚ k : ℝ) < (n : ℝ) := by rw [hn]; push_cast; linarith
  choose C hC using fun w => hF w n
  refine ⟨_, (summable_norm_finitePart_mul_rpow_neg D (1, z) hb).mul_left (M ^ n * ∏ w ∈ s, C w), fun a y hy => ?_⟩
  have h := arch s hs tc hC M0 a y.2 hy
  have m0 : 0 < ‖mixedEmbedding k (a : k)‖ := norm_pos_iff.2 ((map_ne_zero _).2 a.ne_zero)
  rw [Real.rpow_neg m0.le, Real.rpow_natCast, norm_mul, P_y D a y 1 z]
  have hX : 0 < ‖mixedEmbedding k (a : k)‖ ^ n := pow_pos m0 n
  have h3 : ‖∏ w ∈ s, F w (en ((sc a).1.2 w * y.2 w))‖ ≤ (M ^ n * ∏ w ∈ s, C w) * (‖mixedEmbedding k (a : k)‖ ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hX]; exact h
  refine (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans_eq ?_
  ring
end
end SchwartzBruhatLocalData
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc glOneEntry_mul continuous_glOneEntry)
namespace SchwartzBruhatLocalData
variable {k : Fld} [NumberField k] (D : FiniteSchwartzBruhatData k) (F : CP k → ℂ → ℂ)
theorem integrand_eq_prod_mul_finitePart (x : _root_.RankinSelbergTheory.G k 1) : IdelicSchwartzBruhatFunction D F x = (∏ w, F w (en (x.1.2 w))) * P D x := by
  simp [IdelicSchwartzBruhatFunction, _root_.RankinSelbergTheory.pW, fA, P]
theorem integrand_scalar_mul_eq_prod_mul_finitePart (a : kˣ) (y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1) (z : GL (Fin 1) (FiniteAdeles₄ k)) :
    IdelicSchwartzBruhatFunction D F (sc a * (y, z)) = (∏ w, F w (en ((sc a).1.2 w * y.2 w))) * P D (sc a * (y, z)) := integrand_eq_prod_mul_finitePart D F _
end SchwartzBruhatLocalData
theorem fourier_rapid_decay_of_test_function : FourierTransformRapidDecay := SchwartzBruhatLocalData.fourierTransformRapidDecay_holds
theorem totallyComplexSumsConverge_holds : TotallyComplexSumsConverge := fun k _ D F tc hF => by
  have dom := fun (z : GL (Fin 1) (FiniteAdeles₄ k)) (M : ℝ) (M0 : 0 ≤ M) =>
    SchwartzBruhatLocalData.dom D Finset.univ (fun _ => Finset.mem_univ _) tc (fun w => (hF w).2) z M0
  have ic : ∀ (w : CP k), Continuous fun y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 => en (y.2 w)⁻¹ := fun w =>
    continuous_glOneEntry.comp (((continuous_apply w).comp continuous_snd).inv)
  refine ⟨?_, continuous_iff_continuousAt.2 fun y₀ => ?_, ?_⟩
  · rintro ⟨y, z⟩
    obtain ⟨u, hu, hb⟩ := dom z (∑ w, ‖en (y.2 w)⁻¹‖) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine .of_norm_bounded hu fun a => ?_
    rw [SchwartzBruhatLocalData.integrand_scalar_mul_eq_prod_mul_finitePart]
    exact hb a y fun w => Finset.single_le_sum (f := fun w => ‖en (y.2 w)⁻¹‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
  · obtain ⟨Ω, c, n⟩ := exists_compact_mem_nhds y₀
    have fc : Continuous fun y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 => ∑ w, ‖en (y.2 w)⁻¹‖ :=
      continuous_finsetSum _ fun w _ => (ic w).norm
    obtain ⟨M, hM⟩ := c.exists_bound_of_continuousOn fc.continuousOn
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_of_mem_nhds n))
    obtain ⟨u, hu, hb⟩ := dom 1 M M0
    refine (continuousOn_tsum (s := Ω) (u := u) (fun a => ?_) hu fun a y m => ?_).continuousAt n
    · have e : (fun y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 => IdelicSchwartzBruhatFunction D F (sc a * (y, 1))) =
          fun y => (∏ w, F w (en ((sc a).1.2 w * y.2 w))) * SchwartzBruhatLocalData.P D (sc a * (1, 1)) :=
        funext fun y => SchwartzBruhatLocalData.integrand_scalar_mul_eq_prod_mul_finitePart D F a y 1
      rw [e]
      refine Continuous.continuousOn (Continuous.mul (continuous_finsetProd _ fun w _ => ?_) continuous_const)
      exact (hF w).1.comp (continuous_const.mul ((continuous_apply w).comp continuous_snd))
    · rw [SchwartzBruhatLocalData.integrand_scalar_mul_eq_prod_mul_finitePart]
      refine hb a y fun w => ?_
      have h1 := Finset.single_le_sum (f := fun w => ‖en (y.2 w)⁻¹‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
      exact h1.trans ((le_abs_self _).trans (hM y m))
  · filter_upwards [SchwartzBruhatLocalData.P_inv D] with z hz g
    rw [SchwartzBruhatLocalData.integrand_eq_prod_mul_finitePart, SchwartzBruhatLocalData.integrand_eq_prod_mul_finitePart, hz]
end SolubleTowers.RankOneConverseTate
end
end
