import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.TateMethod
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.TwoVariableEquation
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.HeckeCharacters
section
open NumberField Filter Complex MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis BaseChangeAndInduction.Pc Matrix
variable {k : Fld} [NumberField k]
theorem en_ne_zero_complex_gl_one (g : GL (Fin 1) ℂ) : en g ≠ 0 := BaseChangeAndInduction.GL2ConverseAnalysis.glOneEntry_ne_zero g
theorem wI_eq_co_of_ne_zero (ω : Hecke k) (w) {x : ℂ} (h : x ≠ 0) : wI ω w x = ω.co w (Units.mk0 x h) := by simp [wI, h]
theorem wI_eq_chC_of_atInf {ω : Hecke k} {e t l r} (a : AtInf ω e t l r) (w) {x : ℂ} (h : x ≠ 0) : wI ω w x = chC (l w) (r w * I) x := by
  rw [wI_eq_co_of_ne_zero ω w h, a.2 w]; simp
theorem wI_en_eq_co_det (ω : Hecke k) (w) (g : GL (Fin 1) ℂ) : wI ω w (en g) = ω.co w (GeneralLinearGroup.det g) := by
  rw [wI_eq_co_of_ne_zero ω w (en_ne_zero_complex_gl_one g)]; congr 2; ext; simp [en]
theorem continuous_wI_en (ω : Hecke k) (w) : Continuous fun g : GL (Fin 1) ℂ => wI ω w (en g) := by
  simp only [wI_en_eq_co_det]
  exact Units.continuous_val.comp ((BaseChangeAndInduction.GL2ConverseAnalysis.co_cont ω w).comp GeneralLinearGroup.continuous_det)
theorem norm_wI_eq_one_of_ne_zero {ω : Hecke k} (u : UH ω) (w) {x : ℂ} (h : x ≠ 0) : ‖wI ω w x‖ = 1 := by
  rw [wI_eq_co_of_ne_zero ω w h]; exact u _
theorem norm_complex_component_le_one {ω : Hecke k} (u : UH ω) (w) (x : ℂ) : ‖wI ω w x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [wI, h]
  · exact (norm_wI_eq_one_of_ne_zero u w h).le
theorem norm_inv_wI_le_one {ω : Hecke k} (u : UH ω) (w) (x : ℂ) : ‖(wI ω w x)⁻¹‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [wI, h]
  · rw [norm_inv, norm_wI_eq_one_of_ne_zero u w h, inv_one]
theorem T0.dec {Φ : ℂ → ℂ} (h : T0 Φ) (N : ℕ) : ∃ C : ℝ, ∀ y, ‖Φ y‖ * (1 + ‖y‖) ^ N ≤ C := by
  have c : Continuous fun y => ‖Φ y‖ * (1 + ‖y‖) ^ N := by have := h.1.continuous; fun_prop
  have s : HasCompactSupport fun y => ‖Φ y‖ * (1 + ‖y‖) ^ N := (h.2.1.norm).mul_right
  obtain ⟨C, hC⟩ := c.bounded_above_of_compact_support s
  exact ⟨C, fun y => (le_abs_self _).trans (by simpa using hC y)⟩
theorem kf_of {f β : ℂ → ℂ} (cf : Continuous fun g : GL (Fin 1) ℂ => f (en g)) (cβ : Continuous fun g : GL (Fin 1) ℂ => β (en g))
    (hβ : ∀ x, ‖β x‖ ≤ 1) (dec : ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖f y‖ * (1 + ‖y‖) ^ N ≤ C) : IsKirillovFunction (1 / 2) fun x => f x * β x := by
  refine ⟨cf.mul cβ, fun σ h => ?_⟩
  have mf := aestronglyMeasurable_of_continuous_glOne cf
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * σ - 1)
  obtain ⟨C, hC⟩ := dec M
  have i := (int_dec mf hC 0 (v := ((σ - 3 / 2 : ℝ) : ℂ)) (by simp; linarith) (by simp; linarith)).norm
  refine i.mono' (((mf.mul (aestronglyMeasurable_of_continuous_glOne cβ)).norm).mul ?_) ?_
  · exact ((measurable_norm.pow_const _).aestronglyMeasurable)
  · filter_upwards [ae0 (𝕜 := ℂ)] with x hx
    have p : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg p.le _)), norm_mul, norm_mul]
    simp only [dk, Complex.finrank_real_complex, chC, zpow_zero, _root_.one_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos p]
    have e : (2 * ((σ - 3 / 2 : ℝ) : ℂ)).re = ((2 : ℕ) : ℝ) * (σ - 1 / 2) - ((2 : ℕ) : ℝ) := by simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hβ x)) (Real.rpow_nonneg p.le _)
theorem zetaIntegral_eq_twoCharacterSums_integral {f β : ℂ → ℂ} {l l' : ℤ} {r r' : ℝ} (hβ : ∀ x, x ≠ 0 → β x = chC l (r * I) x) (s : ℂ) :
    Zk (fun x => f x * β x) (chC l' (r' * I)) (s + 1 / 2) = BaseChangeAndInduction.Pc.TT (l + l') (s + ((r + r' : ℝ) : ℂ) * I) f := by
  refine integral_congr_ae ?_
  filter_upwards [ae0 (𝕜 := ℂ)] with x hx
  have p : (‖x‖ : ℂ) ≠ 0 := by simpa using hx
  have e : (‖x‖ : ℂ) ^ ((dk ℂ : ℂ) * (s + 1 / 2 - 1 / 2) - dk ℂ) = chC 0 (s - 1) x := by
    simp only [chC, zpow_zero, one_mul, dk, Complex.finrank_real_complex]
    congr 1; push_cast; ring
  rw [e, hβ x hx, mul_assoc, mul_assoc, AutomorphicRepresentationsGL.Loc.chC_mul _ _ _ _ hx, AutomorphicRepresentationsGL.Loc.chC_mul _ _ _ _ hx]
  congr 2
  · simp
  · push_cast; ring
theorem complex_local_functionalEquation {Φ β : ℂ → ℂ} {l l' : ℤ} {r r' : ℝ} (hT : T0 Φ) (hF : Continuous (ComplexFourierTransform Φ)) (dF : ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖ComplexFourierTransform Φ y‖ * (1 + ‖y‖) ^ N ≤ C)
    (hβ : ∀ x, x ≠ 0 → β x = chC l (r * I) x) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    Zk (fun x => ComplexFourierTransform Φ x * (β x)⁻¹) (chC (-l') (((-r' : ℝ) : ℂ) * I)) (1 - s + 1 / 2) =
      gC (l + l') (((r + r' : ℝ) : ℂ) * I) s / 2 * Zk (fun x => Φ x * β x) (chC l' (r' * I)) (s + 1 / 2) := by
  have tc : BaseChangeAndInduction.Pc.TC Φ := ⟨hT.1.continuous.measurable, hT.dec 3⟩
  have tc' : BaseChangeAndInduction.Pc.TC (BaseChangeAndInduction.Pc.FT Φ) := ⟨hF.measurable, dF 3⟩
  have b' : ∀ x, x ≠ 0 → (β x)⁻¹ = chC (-l) (((-r : ℝ) : ℂ) * I) x := fun x hx => by
    rw [hβ x hx]
    refine inv_eq_of_mul_eq_one_right ?_
    have e : (((-r : ℝ) : ℂ) * I) = -(r * I) := by push_cast; ring
    rw [e, AutomorphicRepresentationsGL.Loc.chC_mul _ _ _ _ hx]; simp [chC]
  rw [zetaIntegral_eq_twoCharacterSums_integral hβ, zetaIntegral_eq_twoCharacterSums_integral b', complexGamma_shift]
  have := BaseChangeAndInduction.Pc.tate tc tc' (l + l') (w := s + ((r + r' : ℝ) : ℂ) * I) (by simpa using h0) (by simpa using h1)
  rw [← this]
  congr 1
  · ring
  · push_cast; ring
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis BaseChangeAndInduction.Pc Matrix
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)
variable {k : Fld} [NumberField k]
theorem empty_case (tc : IsTotallyComplex k) : IsEmpty (RP k) :=
  ⟨fun w => by have := tc.isComplex w.1; exact (InfinitePlace.not_isReal_iff_isComplex.2 this) w.2⟩
theorem holomorphicBound_shift_half {f : ℂ → ℂ} (h : PolyBoundedInVerticalStrips (1 / 2) f) : PolyBoundedInVerticalStrips 0 fun s => f (s + 1 / 2) := by
  refine ⟨fun s hs => ?_, fun a b p => ?_⟩
  · have : DifferentiableAt ℂ f (s + 1 / 2) := h.1.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds (by
      simp at hs ⊢; linarith))
    exact (this.comp s (differentiableAt_id.add_const _)).differentiableWithinAt
  · obtain ⟨C, N, hC⟩ := h.2 (a + 1 / 2) (b + 1 / 2) (by linarith)
    exact ⟨C, N, fun s p q => by simpa using hC (s + 1 / 2) (by simpa using p) (by simpa using q)⟩
section
variable {F : CP k → ℂ → ℂ} {μ : CP k → ℂ → ℂ} {χ : Hecke k} {ν : Measure (_root_.RankinSelbergTheory.ArchimedeanGL₃ k 1)}
theorem archimedean_zeta_eq_prod [IsEmpty (RP k)] (f : ∀ w, IsKirillovFunction (1 / 2) (F w)) (h : ∀ w x, (χ.co w x : ℂ) = μ w x) (u : UH χ)
    (N : ∀ (F : RP k → ℝ → ℂ) (F' : CP k → ℂ → ℂ), (∀ w, Integrable fun x => F w x * (‖x‖ ^ (-dk ℝ) : ℝ)) →
      (∀ w, Integrable fun x => F' w x * (‖x‖ ^ (-dk ℂ) : ℝ)) →
      Integrable (fun g : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 => (∏ w, F w (en (g.1 w))) * ∏ w, F' w (en (g.2 w))) ν ∧
      ∫ g : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1, (∏ w, F w (en (g.1 w))) * ∏ w, F' w (en (g.2 w)) ∂ν =
        (∏ w, ∫ x, F w x * (‖x‖ ^ (-dk ℝ) : ℝ)) * ∏ w, ∫ x, F' w x * (‖x‖ ^ (-dk ℂ) : ℝ)) :
    PolyBoundedInVerticalStrips 0 (fun s => ∏ w, Zk (F w) (μ w) (s + 1 / 2)) ∧ ∀ s : ℂ, 0 < s.re → Integrable (fI (fA (fun _ _ => 1) F) χ (s + 1 / 2)) ν ∧
      ∫ x, fI (fA (fun _ _ => 1) F) χ (s + 1 / 2) x ∂ν = ∏ w, Zk (F w) (μ w) (s + 1 / 2) := by
  have d : ∀ (x : GL (Fin 1) ℂ), en x = (GeneralLinearGroup.det x).val := fun x => by simp [en]
  have z := fun w => integrable_and_integral_eq_localZeta (μ := μ w) (f w) (by
    simp only [d, ← h]; exact Units.continuous_val.comp ((co_cont χ w).comp GeneralLinearGroup.continuous_det))
    fun x x0 => by rw [← Units.val_mk0 x0, ← h]; exact u _
  refine ⟨holomorphicBound_shift_half (PolyBoundedInVerticalStrips.prod _ fun w _ => ⟨(z w).1, fun a b p => ((z w).2.1 a b p).imp fun C x => ⟨0, by simpa using x⟩⟩), fun s hs => ?_⟩
  have b : (1 / 2 : ℝ) < (s + 1 / 2).re := by simpa using hs
  obtain ⟨n1, n2⟩ := N (fun _ _ => 0) (fun w x => F w x * μ w x * (‖x‖ : ℂ) ^ (dk ℂ * (s + 1 / 2 - 1 / 2))) (fun w => isEmptyElim w)
    fun w => ((z w).2.2 _ b).1
  have e : fI (fA (fun _ _ => 1) F) χ (s + 1 / 2) = fun g => ∏ w, F w (en (g.2 w)) * μ w (en (g.2 w)) * (‖en (g.2 w)‖ : ℂ) ^ (dk ℂ * (s + 1 / 2 - 1 / 2)) :=
    funext fun g => by
      rw [fI_eq_prod_archimedean_places (fun _ _ => 1) F χ (μ := fun _ _ => 0) (fun w => isEmptyElim w) h (s + 1 / 2) g]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, _root_.one_mul]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, _root_.one_mul] at n1 n2
  rw [e]
  refine ⟨n1, n2.trans (Finset.prod_congr rfl fun w _ => ((z w).2.2 _ b).2)⟩
end
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis BaseChangeAndInduction.Pc Matrix
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)
variable {k : Fld} [NumberField k]
theorem meromorphicEq_apply_of_continuousAt {f g : ℂ → ℂ} (h : MeromorphicEq f g) {s : ℂ} (cf : ContinuousAt f s) (cg : ContinuousAt g s) : f s = g s := by
  have h1 : {x | f x = g x} ∈ 𝓝[≠] s := by
    have := (mem_codiscrete.1 h) s
    exact disjoint_principal_right.1 this |> fun t => by simpa using t
  refine tendsto_nhds_unique (l := 𝓝[≠] s) (f := f) (cf.tendsto.mono_left nhdsWithin_le_nhds) ?_
  exact (cg.tendsto.mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.mono (show ∀ᶠ x in 𝓝[≠] s, f x = g x from h1) fun x hx => hx.symm)
theorem continuousAt_complex_gammaFactor (l : ℤ) (u : ℂ) {s : ℂ} (h : (s + u).re < 1) : ContinuousAt (gC l u) s := by
  have d := RankinSelbergTheory.E5.differentiable_iC l
  have c1 : Continuous fun s => RankinSelbergTheory.iC l (s + u) := d.continuous.comp (by fun_prop)
  have c2 : Continuous fun s => RankinSelbergTheory.iC l (1 - s - u) := d.continuous.comp (by fun_prop)
  have n : RankinSelbergTheory.iC l (1 - s - u) ≠ 0 := BaseChangeAndInduction.Pc.iC_ne l (by simp at h ⊢; linarith)
  unfold gC
  exact (continuousAt_const.mul c1.continuousAt).div c2.continuousAt n
theorem strip_eq {ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {E Ed g : ℂ → ℂ} {c : ℂ} (dE : Differentiable ℂ E) (dEd : Differentiable ℂ Ed) (cε : ∀ v, Continuous (ε v))
    (heq : MeromorphicEq E fun s => c * g s * (∏ᶠ v, ε v s) * Ed (1 - s)) (B : Finset (AutomorphicTensorProduct.Pl k)) (hB : ∀ v ∉ B, ∀ s, ε v s = 1) {s : ℂ} (cg : ContinuousAt g s) :
    E s = c * g s * (∏ v ∈ B, ε v s) * Ed (1 - s) := by
  have e : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ B, ε v s := fun s => finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    by_contra m; exact hv (hB v m s)
  simp only [e] at heq
  have cE : ContinuousAt (fun s => Ed (1 - s)) s := (dEd.continuous.comp (continuous_const.sub continuous_id)).continuousAt
  have c3 : ContinuousAt (fun s => ∏ v ∈ B, ε v s) s := (continuous_finsetProd _ fun u _ => cε u).continuousAt
  exact meromorphicEq_apply_of_continuousAt heq dE.continuous.continuousAt (((continuousAt_const.mul cg).mul c3).mul cE)
theorem gp (v : AutomorphicTensorProduct.Pl k) : GoodPsi (ptV k v) (ψv v) := (WeilDeligneTheory.psi'.std _).2
theorem localCharacter_inv₂ (χ : Hecke k) (v) : lch (χ.pow (-1)) v = (lch χ v)⁻¹ := MonoidHom.ext fun y => by
  have a := Hecke.loc_apply (χ.pow (-1)) v y
  have b := Hecke.loc_apply χ v y
  refine a.trans (Eq.trans ?_ (congrArg (·⁻¹) b.symm))
  simp [Hecke.pow]
theorem hecke_cont (χ : Hecke k) (v) : Continuous (lch χ v) := Hecke.loc_cont χ v
theorem FiniteSchwartzBruhatData.w_cont (D : FiniteSchwartzBruhatData k) (χ : Hecke k) (v) : Continuous (D.w χ v) := (D.cc v).mul (hecke_cont χ v)
theorem FiniteSchwartzBruhatData.w_dual {D D' : FiniteSchwartzBruhatData k} (h : D.IsDual D') (χ : Hecke k) (v) : D'.w (χ.pow (-1)) v = (D.w χ v)⁻¹ := by
  rw [FiniteSchwartzBruhatData.w, FiniteSchwartzBruhatData.w, (h v).2, localCharacter_inv₂]; exact MonoidHom.ext fun y => by simp [mul_comm]
theorem continuous_archimedean_product [IsEmpty (RP k)] {F : CP k → ℂ → ℂ} (f : ∀ w, Continuous fun g : GL (Fin 1) ℂ => F w (en g)) :
    Continuous (fA (fun _ _ => 1) F : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 → ℂ) := by
  unfold fA
  exact (continuous_finsetProd _ fun w _ => continuous_const).mul (continuous_finsetProd _ fun w _ => (f w).comp (by fun_prop))
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis BaseChangeAndInduction.Pc Matrix
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)
variable {k : Fld} [NumberField k]
theorem absDet_cpow_add_half (g : _root_.RankinSelbergTheory.G k 1) (s : ℂ) : (ad g : ℂ) ^ (s + 1 / 2) = ad2 g * cexp (s * lg g) := by
  rw [ad2, ad_exp, ad_exp, ← Complex.exp_add]; congr 1; ring
theorem absDet_inv_cpow_neg_add_half (g : _root_.RankinSelbergTheory.G k 1) (s : ℂ) : (ad g⁻¹ : ℂ) ^ (-s + 1 / 2) = (ad2 g)⁻¹ * cexp (s * lg g) := by
  rw [ad2, ad_exp, ad_exp, ← Complex.exp_neg, ← Complex.exp_add, logAbsDet_inv]; congr 1; push_cast; ring
set_option maxHeartbeats 1000000 in
theorem feN (hE : Eul) (hI : FourierTransformRapidDecay) : FEn := by
  intro k _ η _ _ _ D D' ω χ Φ c₀ e t l r e' t' l' r' tc uω uχ hT hd aω aχ hN
  have := empty_case tc
  obtain ⟨E, Ed, dE, pE, dEd, pEd, hp, he, heq⟩ := hN
  obtain ⟨F, hF⟩ : ∃ F : CP k → ℂ → ℂ, F = fun w x => Φ w x * wI ω w x := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : CP k → ℂ → ℂ, F' = fun w x => ComplexFourierTransform (Φ w) x * (wI ω w x)⁻¹ := ⟨_, rfl⟩
  have ce : Continuous (en : GL (Fin 1) ℂ → ℂ) := continuous_glOneEntry
  have kF : ∀ w, IsKirillovFunction (1 / 2) (F w) := fun w => by
    rw [hF]; exact kf_of ((hT w).1.continuous.comp ce) (continuous_wI_en ω w) (norm_complex_component_le_one uω w) (hT w).dec
  have kF' : ∀ w, IsKirillovFunction (1 / 2) (F' w) := fun w => by
    rw [hF']
    refine kf_of ((hI _ (hT w)).1.comp ce) ((continuous_wI_en ω w).inv₀ fun g => ?_) (norm_inv_wI_le_one uω w) (hI _ (hT w)).2
    rw [wI_en_eq_co_det]; exact Units.ne_zero _
  obtain ⟨ν, hν, N⟩ := ex_nu k giMeas
  obtain ⟨c, -, C⟩ := _root_.RankinSelbergTheory.LocalIntegrandEulerProduct.euler_ex _root_.RankinSelbergTheory.Eu.euler inferInstance (fd_univ η) (sec_of ν)
  obtain ⟨χ', hχ'⟩ : ∃ χ' : Hecke k, χ' = χ.pow (-1) := ⟨_, rfl⟩
  have uχ' : UH χ' := fun a => by rw [hχ']; simpa [Hecke.pow] using uχ a
  have wd : ∀ v, D'.w χ' v = (D.w χ v)⁻¹ := fun v => by rw [hχ']; exact FiniteSchwartzBruhatData.w_dual hd χ v
  have cw := fun v => D.w_cont χ v
  have hp' : ∀ s : ℂ, 2 ≤ s.re → HasProd (fun v => (ParameterLFactorInv (l := locOf _) (parameterOfQuasicharacter _ (D'.w χ' v)) s)⁻¹) (Ed s) := fun s h => by
    have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
    have e : ∀ v, parameterOfQuasicharacter _ (D'.w χ' v) = dualP (l := locOf _) (parameterOfQuasicharacter _ (D.w χ v)) := fun v => by rw [wd, LocalCoefficients.PrincipalSeriesSegments.par_inv (cw v)]
    simp only [e]; exact (hp s h).2
  obtain ⟨T, t1⟩ := hE k D χ E _ η ν c uχ (fun s h => (hp s h).1) C (continuous_archimedean_product fun w => (kF w).1)
  obtain ⟨T', t2⟩ := hE k D' χ' Ed _ η ν c uχ' hp' C (continuous_archimedean_product fun w => (kF' w).1)
  choose ev qe using fun v => LocalCoefficients.Loc.quot_all (cw v) (D.sb v)
  choose ev' qe' using fun v => LocalCoefficients.Loc.quot_all (D'.w_cont χ' v) (D'.sb v)
  obtain ⟨o1, y1⟩ := t1 ev qe
  obtain ⟨o2, y2⟩ := t2 ev' qe'
  have ic : ∀ w (x : ℂˣ), (χ'.co w x : ℂ) = chC (-l' w) (((-r' w : ℝ) : ℂ) * I) x := fun w x => by
    have e : (((-r' w : ℝ) : ℂ) * I) = -(r' w * I) := by push_cast; ring
    rw [hχ', e, ← AutomorphicRepresentationsGL.Loc.chC_inv _ _ x.ne_zero, ← Units.val_inv_eq_inv_val, ← aχ.2, map_inv]; simp [Hecke.co, Hecke.pow]
  obtain ⟨h1, z1⟩ := archimedean_zeta_eq_prod kF aχ.2 uχ N
  obtain ⟨h2, z2⟩ := archimedean_zeta_eq_prod kF' ic uχ' N
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℂ, c2 = c₀ * 2 ^ Fintype.card (CP k) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L : ℂ → ℂ, L = fun s => c * (∏ w, Zk (F w) (chC (l' w) (r' w * I)) (s + 1 / 2)) * (E s * ∏ v ∈ T, ev v s) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L : ℂ → ℂ, L = fun s => c2 * (c * (∏ w, Zk (F' w) (chC (-l' w) (((-r' w : ℝ) : ℂ) * I)) (s + 1 / 2)) * (Ed s * ∏ v ∈ T', ev' v s)) := ⟨_, rfl⟩
  have de := fun v => _root_.RankinSelbergTheory.quot_ent (qe v)
  have de' := fun v => _root_.RankinSelbergTheory.quot_ent (qe' v)
  have b1 : PolyBoundedInVerticalStrips 0 L1 := hL1 ▸ ((PolyBoundedInVerticalStrips.const _ _).mul h1).mul ((PolyBoundedInVerticalStrips.of dE pE).mul (PolyBoundedInVerticalStrips.prod _ fun v _ => .of (de v).1 (de v).2))
  have b2 : PolyBoundedInVerticalStrips 0 L2 := hL2 ▸ (PolyBoundedInVerticalStrips.const _ _).mul (((PolyBoundedInVerticalStrips.const _ _).mul h2).mul ((PolyBoundedInVerticalStrips.of dEd pEd).mul (PolyBoundedInVerticalStrips.prod _ fun v _ => .of (de' v).1 (de' v).2)))
  have cε : ∀ v, Continuous (epsPsi _ (ψv v) (parameterOfQuasicharacter _ (D.w χ v))) := fun v => AutomorphicRepresentationsGL.Ld.eps_cont LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out (gp v) _
  have hfin := eventually_cofinite.1 he
  obtain ⟨B, hB⟩ : ∃ B : Finset (AutomorphicTensorProduct.Pl k), B = T ∪ T' ∪ hfin.toFinset := ⟨_, rfl⟩
  have hBε : ∀ v ∉ B, ∀ s, epsPsi _ (ψv v) (parameterOfQuasicharacter _ (D.w χ v)) s = 1 := fun v hv => by
    by_contra h
    exact hv (by rw [hB]; exact Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
  have sT : T ⊆ B := by rw [hB]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have sT' : T' ⊆ B := by rw [hB]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have lf : ∀ v s, ev' v (1 - s) = epsPsi _ (ψv v) (parameterOfQuasicharacter _ (D.w χ v)) s * ev v s := fun v s =>
    SolubleTowers.RankOneConverseTate.tate_local_functionalEquation (cw v) (gp v) (D.sb v) (qe v) (by have a := qe' v; rw [wd v, (hd v).1] at a; exact a) s
  have eq : ∀ s : ℂ, 0 < s.re → s.re < 1 - 0 → L1 s = L2 (1 - s) := fun s p q => by
    have q' : s.re < 1 := by simpa using q
    have re : ∀ R : ℝ, (s + (R : ℂ) * I).re < 1 := fun R => by simpa using q'
    have cg : ContinuousAt (fun s => ∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * I) s) s :=
      tendsto_finset_prod _ fun w _ => continuousAt_complex_gammaFactor _ _ (re _)
    have E1 := strip_eq dE dEd cε heq B hBε cg
    have x1 : ∏ v ∈ T, ev v s = ∏ v ∈ B, ev v s := Finset.prod_subset sT fun v _ h => by rw [o1 v h]; rfl
    have x2 : ∏ v ∈ T', ev' v (1 - s) = ∏ v ∈ B, ev' v (1 - s) := Finset.prod_subset sT' fun v _ h => by rw [o2 v h]; rfl
    have x3 : ∏ w, Zk (F' w) (chC (-l' w) (((-r' w : ℝ) : ℂ) * I)) (1 - s + 1 / 2) =
        (∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * I) s) / 2 ^ Fintype.card (CP k) * ∏ w, Zk (F w) (chC (l' w) (r' w * I)) (s + 1 / 2) := by
      have : ∀ w, Zk (F' w) (chC (-l' w) (((-r' w : ℝ) : ℂ) * I)) (1 - s + 1 / 2) =
          gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * I) s / 2 * Zk (F w) (chC (l' w) (r' w * I)) (s + 1 / 2) := fun w => by
        rw [hF, hF']; exact complex_local_functionalEquation (hT w) (hI _ (hT w)).1 (hI _ (hT w)).2 (fun x hx => wI_eq_chC_of_atInf aω w hx) p q'
      simp only [this, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    simp only [hL1, hL2]
    rw [E1, x1, x2, x3, Finset.prod_congr rfl fun v _ => lf v s, Finset.prod_mul_distrib, hc2]
    have : (2 : ℂ) ^ Fintype.card (CP k) ≠ 0 := pow_ne_zero _ two_ne_zero
    generalize (∏ w, Zk (F w) (chC (l' w) (r' w * I)) (s + 1 / 2)) = A
    generalize (∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * I) s) = g
    field_simp
  obtain ⟨x, hx⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.1 (y1.and y2)
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = max x 0 + 1 := ⟨_, rfl⟩
  have hb : ∀ s : ℂ, s.re = b → x < (s + 1 / 2).re := fun s p => by
    simp [p, hb']; linarith [le_max_left x 0]
  have b0 : 1 ≤ b := by rw [hb']; linarith [le_max_right x 0]
  have Y1 : ∀ s : ℂ, s.re = b → Integrable (fun g => IdelicSchwartzBruhatFunction D F g * χ.χ (adelicDet g) * ad2 g * cexp (s * lg g)) η ∧
      ∫ g, IdelicSchwartzBruhatFunction D F g * χ.χ (adelicDet g) * ad2 g * cexp (s * lg g) ∂η = L1 (s + 1 / 2) := fun s p => by
    have pos : 0 < (s + 1 / 2).re := by simp [p]; linarith
    obtain ⟨i, j⟩ := (hx _ (hb s p)).1 (z1 _ pos).1
    simp only [absDet_cpow_add_half] at i j
    rw [(z1 _ pos).2] at j
    exact ⟨i.congr (.of_forall fun g => by simp only [IdelicSchwartzBruhatFunction]; ring), by
      rw [hL1]; refine (integral_congr_ae (.of_forall fun g => ?_)).trans j; simp only [IdelicSchwartzBruhatFunction]; ring⟩
  have Y2 : ∀ s : ℂ, s.re = -b → Integrable (fun g => IdelicSchwartzBruhatFunction D' F' g⁻¹ * χ.χ (adelicDet g) * (ad2 g)⁻¹ * cexp (s * lg g)) η ∧
      ∫ g, IdelicSchwartzBruhatFunction D' F' g⁻¹ * χ.χ (adelicDet g) * (ad2 g)⁻¹ * cexp (s * lg g) ∂η = c * (∏ w, Zk (F' w) (chC (-l' w) (((-r' w : ℝ) : ℂ) * I)) (1 - (s + 1 / 2) + 1 / 2)) *
        (Ed (1 - (s + 1 / 2)) * ∏ v ∈ T', ev' v (1 - (s + 1 / 2))) := fun s p => by
    have e1 : 1 - (s + 1 / 2) = -s + 1 / 2 := by ring
    have pos : 0 < (-s + 1 / 2).re := by simp [p]; linarith
    obtain ⟨i, j⟩ := (hx (-s + 1 / 2) (hb (-s) (by simp [p]))).2 (z2 _ pos).1
    have k : ∀ g : _root_.RankinSelbergTheory.G k 1, pW (fA (fun _ _ => 1) F') D'.H g⁻¹ * χ'.χ (adelicDet g⁻¹) * (ad g⁻¹ : ℂ) ^ (-s + 1 / 2) =
        IdelicSchwartzBruhatFunction D' F' g⁻¹ * χ.χ (adelicDet g) * (ad2 g)⁻¹ * cexp (s * lg g) := fun g => by
      rw [absDet_inv_cpow_neg_add_half, adelicDet_inv, hχ']; simp [Hecke.pow, IdelicSchwartzBruhatFunction]; ring
    rw [e1]
    refine ⟨i.comp_inv.congr (.of_forall k), ?_⟩
    rw [(z2 _ pos).2] at j
    simp only [← k]
    rw [integral_inv_eq_self fun g => pW (fA (fun _ _ => 1) F') D'.H g * χ'.χ (adelicDet g) * (ad g : ℂ) ^ (-s + 1 / 2)]
    exact j
  have G := glue (η := η) (Φ := fun x => IdelicSchwartzBruhatFunction D F x * χ.χ (adelicDet x) * ad2 x) (Φ' := fun x => c2 * (IdelicSchwartzBruhatFunction D' F' x⁻¹ * χ.χ (adelicDet x) * (ad2 x)⁻¹))
    (α := 0) (b := b) (L1 := L1) (L2 := L2) (by norm_num) b0 b1 b2 eq (Y1 b (by simp)).1
    (by simpa only [mul_assoc] using (Y2 ((-b : ℝ) : ℂ) (by simp)).1.const_mul c2) (fun s p => (Y1 s p).2) fun s p => by
      simp only [mul_assoc c2]
      rw [integral_const_mul, (Y2 s p).2, hL2]
  subst hF hF' hc2
  exact ⟨gauss_int (Y1 b (by simp)).1, gauss_int (b := -b) (Y2 ((-b : ℝ) : ℂ) (by simp)).1, G⟩
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis Matrix
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k]
theorem FiniteSchwartzBruhatData.schwartzBruhatData_almost_everywhere_condition (D : FiniteSchwartzBruhatData k) : AeS D.H := D.gd.mono fun v ⟨a, c⟩ => by
  have dm : ∀ g h : GLv (Fin 1) v, LocalCoefficients.Loc.dt (x := ptV k v) (g * h) = LocalCoefficients.Loc.dt (x := ptV k v) g * LocalCoefficients.Loc.dt (x := ptV k v) h := fun g h => map_mul _ _ _
  have kk : ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 1), ‖(LocalCoefficients.Loc.dt (x := ptV k v) κ : (ptV k v).K)‖ = 1 := fun κ h => by
    have := SymplecticTransfer.norm_det_K h
    simpa [LocalCoefficients.Loc.dt] using this
  refine ⟨?_, fun κ h g => ?_⟩
  · have : LocalCoefficients.Loc.dt (x := ptV k v) (1 : GLv (Fin 1) v) = 1 := map_one _
    simp [FiniteSchwartzBruhatData.H, a, SymplecticTransfer.integralVectorIndicator, this]
  · have e : ‖(fun _ : Fin 1 => ((LocalCoefficients.Loc.dt (x := ptV k v) g * LocalCoefficients.Loc.dt (x := ptV k v) κ : (ptV k v).Kˣ) : (ptV k v).K))‖ =
        ‖(fun _ : Fin 1 => (LocalCoefficients.Loc.dt (x := ptV k v) g : (ptV k v).K))‖ := by
      rw [pi_norm_const, pi_norm_const, Units.val_mul, norm_mul, kk κ h, _root_.mul_one]
    simp only [FiniteSchwartzBruhatData.H, a, SymplecticTransfer.integralVectorIndicator, dm, map_mul, c _ (kk κ h), Units.val_one, _root_.mul_one, e]
theorem Ph_scalar_finite_place_mul (D : FiniteSchwartzBruhatData k) (F : CP k → ℂ → ℂ) (u : AutomorphicTensorProduct.Pl k) (y : (ptV k u).Kˣ) (κ : ℂ)
    (h : ∀ g : GLv (Fin 1) u, D.H u (GeneralLinearGroup.scalar _ y * g) = κ * D.H u g) (x : _root_.RankinSelbergTheory.G k 1) :
    IdelicSchwartzBruhatFunction D F (scA (localIdeleEmbedding₂ u y) * x) = κ * IdelicSchwartzBruhatFunction D F x := by
  obtain ⟨j, hj⟩ : ∃ j : _root_.RankinSelbergTheory.G k 1, j = scA (localIdeleEmbedding₂ u y) := ⟨_, rfl⟩
  have j1 : j.1 = 1 := by subst hj; simp [scA, localIdeleEmbedding₂]; exact ⟨rfl, rfl⟩
  have j2 : ∀ v, cp v j.2 = GeneralLinearGroup.scalar _ (evI v (localIdeleEmbedding₂ u y)) := fun v => by subst hj; exact (scalar_map' (ev v) _).symm
  have j3 : ∀ v, v ≠ u → cp v j.2 = 1 := fun v n => by
    rw [j2, show evI v (localIdeleEmbedding₂ u y) = 1 from Units.ext (ev_update_ne n 1 y.val), map_one]
  have j4 : cp u j.2 = GeneralLinearGroup.scalar _ y := by
    rw [j2, show evI u (localIdeleEmbedding₂ u y) = y from Units.ext (ev_update_self u 1 y.val)]; rfl
  rw [← hj, IdelicSchwartzBruhatFunction, pW, pW, Prod.fst_mul, j1, _root_.one_mul]
  have f1 := _root_.RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS D.schwartzBruhatData_almost_everywhere_condition x.2
  have f2 := _root_.RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS D.schwartzBruhatData_almost_everywhere_condition (j * x).2
  obtain ⟨S, hS⟩ : ∃ S : Finset (AutomorphicTensorProduct.Pl k), S = f1.toFinset ∪ f2.toFinset ∪ {u} := ⟨_, rfl⟩
  have s1 : (Function.mulSupport fun v => D.H v (cp v x.2)) ⊆ S := fun v hv => by
    rw [hS]; exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (f1.mem_toFinset.2 hv)))
  have s2 : (Function.mulSupport fun v => D.H v (cp v (j * x).2)) ⊆ S := fun v hv => by
    rw [hS]; exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (f2.mem_toFinset.2 hv)))
  have hu : u ∈ S := by simp [hS]
  rw [finprod_eq_prod_of_mulSupport_subset _ s1, finprod_eq_prod_of_mulSupport_subset _ s2,
    ← Finset.mul_prod_erase S _ hu, ← Finset.mul_prod_erase S _ hu]
  have a1 : D.H u (cp u (j * x).2) = κ * D.H u (cp u x.2) := by
    rw [Prod.snd_mul, map_mul, j4]; exact h _
  have a2 : ∏ v ∈ S.erase u, D.H v (cp v (j * x).2) = ∏ v ∈ S.erase u, D.H v (cp v x.2) := Finset.prod_congr rfl fun v m => by
    rw [Prod.snd_mul, map_mul, j3 v (Finset.ne_of_mem_erase m), _root_.one_mul]
  rw [a1, a2]; ring
theorem Ph_scalar_complex_place_mul (D : FiniteSchwartzBruhatData k) (F : CP k → ℂ → ℂ) (w : CP k) (ζ : ℂˣ) (κ : ℂ)
    (h : ∀ g : GL (Fin 1) ℂ, F w (ζ * en g) = κ * F w (en g)) (x : _root_.RankinSelbergTheory.G k 1) :
    IdelicSchwartzBruhatFunction D F (scA ((1, Pi.mulSingle w ζ), 1) * x) = κ * IdelicSchwartzBruhatFunction D F x := by
  obtain ⟨j, hj⟩ : ∃ j : _root_.RankinSelbergTheory.G k 1, j = scA ((1, Pi.mulSingle w ζ), 1) := ⟨_, rfl⟩
  have j2 : j.2 = 1 := by subst hj; simp [scA]
  have j1 : ∀ w', en ((j * x).1.2 w') = (((Pi.mulSingle w ζ : CP k → ℂˣ) w' : ℂˣ) : ℂ) * en (x.1.2 w') := fun w' => by
    subst hj
    show en ((scA ((1, Pi.mulSingle w ζ), 1) : _root_.RankinSelbergTheory.G k 1).1.2 w' * x.1.2 w') = _
    rw [glOneEntry_mul]; congr 1
  rw [← hj, IdelicSchwartzBruhatFunction, pW, pW, Prod.snd_mul, j2, _root_.one_mul, ← _root_.mul_assoc]
  congr 1
  simp only [fA]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), ← Finset.mul_prod_erase Finset.univ (fun w => F w (en (x.1.2 w))) (Finset.mem_univ w)]
  have a1 : F w (en ((j * x).1.2 w)) = κ * F w (en (x.1.2 w)) := by rw [j1, Pi.mulSingle_eq_same]; exact h _
  have a2 : ∏ w' ∈ Finset.univ.erase w, F w' (en ((j * x).1.2 w')) = ∏ w' ∈ Finset.univ.erase w, F w' (en (x.1.2 w')) :=
    Finset.prod_congr rfl fun w' m => by rw [j1, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase m)]; simp
  rw [a1, a2]; simp; ring
section
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem map_unit (g : GoodPsi x ψ) (u : x.Kˣ) (hu : ‖(u : x.K)‖ = 1) : (WeilDeligneTheory.sd x ψ).map (fun z => (u : x.K) * z) = WeilDeligneTheory.sd x ψ := by
  have S := LocalCoefficients.Loc.WeilGroupRankOne.psi.sd x ψ g
  have := S.1
  haveI : BorelSpace x.K := ⟨rfl⟩
  let e : x.K ≃ₜ+ x.K := { (Homeomorph.mulLeft₀ (u : x.K) u.ne_zero) with map_add' := fun a b => mul_add _ _ _ }
  have cm : Continuous e := e.continuous
  have hh := e.isAddHaarMeasure_map (WeilDeligneTheory.sd x ψ)
  have em := Measure.isAddLeftInvariant_eq_smul (Measure.map e (WeilDeligneTheory.sd x ψ)) (WeilDeligneTheory.sd x ψ)
  have mO : MeasurableSet x.O := (WeilDeligneTheory.F.compact_O x.v).measurableSet
  have pe : e ⁻¹' x.O = x.O := Set.ext fun z => by
    have a : ∀ y : x.K, y ∈ x.O ↔ ‖y‖ ≤ 1 := fun y => (WeilDeligneTheory.F.nle).symm
    show (u : x.K) * z ∈ x.O ↔ z ∈ x.O
    rw [a, a, norm_mul, hu, _root_.one_mul]
  have f1 : WeilDeligneTheory.sd x ψ x.O ≠ ⊤ := (WeilDeligneTheory.F.compact_O x.v).measure_lt_top.ne
  have f0 : WeilDeligneTheory.sd x ψ x.O ≠ 0 := ((F.open_le x.v 0).measure_pos _ ⟨0, by simp [Pt.O]⟩).ne'
  have h3 := congrArg (fun m => m x.O) em
  simp only [Measure.smul_apply] at h3
  rw [Measure.map_apply cm.measurable mO, pe] at h3
  have h2 : ((Measure.addHaarScalarFactor (Measure.map e (WeilDeligneTheory.sd x ψ)) (WeilDeligneTheory.sd x ψ) : NNReal) : ENNReal) * WeilDeligneTheory.sd x ψ x.O = 1 * WeilDeligneTheory.sd x ψ x.O := by
    rw [_root_.one_mul]; exact h3.symm
  have c1 : Measure.addHaarScalarFactor (Measure.map e (WeilDeligneTheory.sd x ψ)) (WeilDeligneTheory.sd x ψ) = 1 := by
    exact_mod_cast (ENNReal.mul_left_inj f0 f1).1 h2
  rw [c1, one_smul] at em
  exact em
theorem FC_mul_of_norm_eq_one {f : ℂ → ℂ} (ζ : ℂ) (h : ‖ζ‖ = 1) (y : ℂ) : ComplexFourierTransform f (ζ * y) = ComplexFourierTransform (fun x => f (ζ⁻¹ * x)) y := by
  have z0 : ζ ≠ 0 := fun e => by simp [e] at h
  have := BaseChangeAndInduction.Pc.int_scale z0 fun b => f (ζ⁻¹ * b) * cexp (2 * Real.pi * I * (2 * (b * y).re : ℝ))
  simp only [h, one_pow, inv_one, Complex.ofReal_one, _root_.one_mul] at this
  simp only [SolubleTowers.Cv.ComplexFourierTransform]
  rw [← this]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inv_mul_cancel_left₀ z0, show ζ * x * y = x * (ζ * y) by ring]
end
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis Matrix
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k]
def TotallyComplexSummability : Prop := ∀ (k : Fld) [NumberField k] (D : FiniteSchwartzBruhatData k) (F : CP k → ℂ → ℂ), IsTotallyComplex k →
  (∀ w, Continuous (fun g : GL (Fin 1) ℂ => F w (en g)) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖F w y‖ * (1 + ‖y‖) ^ N ≤ C) →
  (∀ x, Summable fun a : kˣ => IdelicSchwartzBruhatFunction D F (sc a * x)) ∧ Continuous (fun y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 => ∑' a : kˣ, IdelicSchwartzBruhatFunction D F (sc a * (y, 1))) ∧
  ∀ᶠ z in 𝓝 (1 : GL (Fin 1) (FiniteAdeles₄ k)), ∀ g : _root_.RankinSelbergTheory.G k 1, IdelicSchwartzBruhatFunction D F (g.1, g.2 * z) = IdelicSchwartzBruhatFunction D F g
theorem hat_unit {x : Pt} {ψ : AddChar x.K Circle} {Φ : (Fin 1 → x.K) → ℂ} (g : GoodPsi x ψ) (u : x.Kˣ) (hu : ‖(u : x.K)‖ = 1) (κ : ℂ)
    (h : ∀ z : Fin 1 → x.K, Φ (fun i => u * z i) * κ = Φ z) (y : Fin 1 → x.K) :
    hat ψ Φ (fun i => (u⁻¹ : x.Kˣ) * y i) * κ = hat ψ Φ y := by
  have e : Φ = fun z : Fin 1 → x.K => (fun t => Φ fun _ => t) (z 0) := funext fun z => congrArg Φ (funext fun i => by rw [Subsingleton.elim i 0])
  have b1 : hat ψ Φ (fun i => (u⁻¹ : x.Kˣ) * y i) = _ :=
    (congrArg (fun f => hat ψ f (fun i => (u⁻¹ : x.Kˣ) * y i)) e).trans (LocalCoefficients.Loc.hat_eq g (fun t => Φ fun _ => t) (fun i => (u⁻¹ : x.Kˣ) * y i))
  have b2 : hat ψ Φ y = _ := (congrArg (fun f => hat ψ f y) e).trans (LocalCoefficients.Loc.hat_eq g (fun t => Φ fun _ => t) y)
  rw [b1, b2]
  have em : MeasurableEmbedding fun z : x.K => (u : x.K) * z := by
    haveI : BorelSpace x.K := ⟨rfl⟩
    exact (Homeomorph.mulLeft₀ (u : x.K) u.ne_zero).measurableEmbedding
  have := em.integral_map (μ := WeilDeligneTheory.sd x ψ) fun z => (Φ fun _ => z) * (ψ (z * ((u⁻¹ : x.Kˣ) * y 0)) : ℂ)
  rw [map_unit g u hu] at this
  rw [this, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have a : (u : x.K) * z * ((u⁻¹ : x.Kˣ) * y 0) = z * y 0 := by
    rw [mul_comm (u : x.K) z, _root_.mul_assoc, ← _root_.mul_assoc (u : x.K), Units.mul_inv, _root_.one_mul]
  show (Φ fun _ => (u : x.K) * z) * (ψ ((u : x.K) * z * ((u⁻¹ : x.Kˣ) * y 0)) : ℂ) * κ = _
  rw [a]
  have t : (Φ fun _ => (u : x.K) * z) * κ = Φ fun _ => z := h fun _ => z
  exact (mul_right_comm _ _ _).trans (congrArg (· * ((ψ (z * y 0) : Circle) : ℂ)) t)
theorem van {η : Measure (_root_.RankinSelbergTheory.G k 1)} [η.IsHaarMeasure] {Ψ : _root_.RankinSelbergTheory.G k 1 → ℂ} (χ : _root_.RankinSelbergTheory.G k 1 →* ℂ) (j : _root_.RankinSelbergTheory.G k 1) (κ : ℂ)
    (h : ∀ x, Ψ (j * x) = κ * Ψ x) (n : χ j * κ ≠ 1) : ∫ x, χ x * Ψ x ∂η = 0 := by
  have := integral_mul_left_eq_self (μ := η) (fun x => χ x * Ψ x) j
  simp only [map_mul, h] at this
  have e : ∀ x, χ j * χ x * (κ * Ψ x) = (χ j * κ) * (χ x * Ψ x) := fun x => by ring
  simp only [e, integral_const_mul] at this
  exact (mul_eq_zero.1 (show (χ j * κ - 1) * _ = 0 by rw [sub_mul, this, _root_.one_mul, sub_self])).resolve_left (sub_ne_zero.2 n)
theorem sqrtAbsDet_eq_exp (x : _root_.RankinSelbergTheory.G k 1) : ad2 x = cexp (1 / 2 * lg x) := ad_exp x _
theorem continuous_sqrtAbsDet : Continuous (ad2 : _root_.RankinSelbergTheory.G k 1 → ℂ) := by
  have := continuous_logAbsDet₃ (k := k)
  simp only [funext sqrtAbsDet_eq_exp]; fun_prop
theorem logAbsDet_one : lg (1 : _root_.RankinSelbergTheory.G k 1) = 0 := by
  have := logAbsDet_mul₂ (1 : _root_.RankinSelbergTheory.G k 1) 1
  rw [_root_.mul_one] at this; linarith
theorem lg_sc_mul (a : kˣ) (x : _root_.RankinSelbergTheory.G k 1) : lg (sc a * x) = lg x := by
  rw [logAbsDet_mul₂, @Lat.lg _ cg1 _ _ _ _ lat (sc a) ⟨_, rfl⟩, zero_add]
theorem sc_inv' (a : kˣ) : (sc a)⁻¹ = sc a⁻¹ := by simp [sc, map_inv]
theorem inv_sc (a : kˣ) (x : _root_.RankinSelbergTheory.G k 1) : (sc a * x)⁻¹ = sc a⁻¹ * x⁻¹ := by
  rw [_root_.mul_inv_rev, comm1, sc_inv']
theorem tsum_inv' (f : kˣ → ℂ) : ∑' a : kˣ, f a⁻¹ = ∑' a, f a := (Equiv.inv kˣ).tsum_eq f
theorem Hecke.hmul_co (χ μ : Hecke k) (w) (z : ℂˣ) : (χ.hmul μ).co w z = χ.co w z * μ.co w z := rfl
theorem localCharacter_mul₃ (χ μ : Hecke k) (v) : lch (χ.hmul μ) v = lch χ v * lch μ v := MonoidHom.ext fun y => by
  have a := Hecke.loc_apply (χ.hmul μ) v y
  have b := Hecke.loc_apply χ v y
  have c := Hecke.loc_apply μ v y
  refine a.trans (Eq.trans ?_ (congrArg₂ (· * ·) b.symm c.symm))
  rfl
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis Matrix
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k]
theorem wI_units_mul (ω : Hecke k) (w) (ζ : ℂˣ) {y : ℂ} (h : y ≠ 0) : wI ω w (ζ * y) = ω.co w ζ * wI ω w y := by
  have n : (ζ : ℂ) * y ≠ 0 := mul_ne_zero ζ.ne_zero h
  rw [wI_eq_co_of_ne_zero ω w n, wI_eq_co_of_ne_zero ω w h, ← Units.val_mul, ← map_mul]
  congr 2; ext; simp
theorem test_F {ω : Hecke k} {Φ : ℂ → ℂ} {w} {ζ : ℂˣ} (h : ∀ x, Φ (ζ * x) * (ω.co w ζ : ℂ) = Φ x) (g : GL (Fin 1) ℂ) :
    Φ (ζ * en g) * wI ω w (ζ * en g) = 1 * (Φ (en g) * wI ω w (en g)) := by
  rw [wI_units_mul ω w ζ (BaseChangeAndInduction.GL2ConverseAnalysis.glOneEntry_ne_zero g), _root_.one_mul, ← h (en g)]; ring
theorem FC_const_mul (c : ℂ) (f : ℂ → ℂ) (y : ℂ) : ComplexFourierTransform (fun x => c * f x) y = c * ComplexFourierTransform f y := by
  simp only [SolubleTowers.Cv.ComplexFourierTransform, _root_.mul_assoc, integral_const_mul]
theorem test_F' {ω : Hecke k} {Φ : ℂ → ℂ} {w} {ζ : ℂˣ} (h : ∀ x, Φ (ζ * x) * (ω.co w ζ : ℂ) = Φ x) (hz : ‖(ζ : ℂ)‖ = 1) (g : GL (Fin 1) ℂ) :
    ComplexFourierTransform Φ ((ζ⁻¹ : ℂˣ) * en g) * (wI ω w ((ζ⁻¹ : ℂˣ) * en g))⁻¹ = 1 * (ComplexFourierTransform Φ (en g) * (wI ω w (en g))⁻¹) := by
  have n0 : (ω.co w ζ : ℂ) ≠ 0 := Units.ne_zero _
  have e1 : (fun x => Φ ((((ζ⁻¹ : ℂˣ) : ℂ))⁻¹ * x)) = fun x => (ω.co w ζ : ℂ)⁻¹ * Φ x := funext fun x => by
    rw [← h x]; simp; field_simp
  have e2 : ComplexFourierTransform Φ ((ζ⁻¹ : ℂˣ) * en g) = (ω.co w ζ : ℂ)⁻¹ * ComplexFourierTransform Φ (en g) := by
    rw [FC_mul_of_norm_eq_one _ (by simpa using hz), e1, FC_const_mul]
  rw [e2, wI_units_mul ω w _ (BaseChangeAndInduction.GL2ConverseAnalysis.glOneEntry_ne_zero g), map_inv, Units.val_inv_eq_inv_val, mul_inv, inv_inv, _root_.one_mul]
  field_simp
section
variable {X X' : FiniteSchwartzBruhatData k} {F F' : CP k → ℂ → ℂ} {c2 : ℂ}
def GaussianDampedDifference (X X' : FiniteSchwartzBruhatData k) (F F' : CP k → ℂ → ℂ) (c2 : ℂ) (x : _root_.RankinSelbergTheory.G k 1) : ℂ :=
  (IdelicSchwartzBruhatFunction X F x * ad2 x - c2 * (IdelicSchwartzBruhatFunction X' F' x⁻¹ * (ad2 x)⁻¹)) * cexp (-(lg x : ℂ) ^ 2)
theorem Ps_mul {j : _root_.RankinSelbergTheory.G k 1} {κ : ℂ} (h1 : ∀ x, IdelicSchwartzBruhatFunction X F (j * x) = κ * IdelicSchwartzBruhatFunction X F x) (h2 : ∀ x, IdelicSchwartzBruhatFunction X' F' (j⁻¹ * x) = κ * IdelicSchwartzBruhatFunction X' F' x) (l : lg j = 0)
    (x : _root_.RankinSelbergTheory.G k 1) : GaussianDampedDifference X X' F F' c2 (j * x) = κ * GaussianDampedDifference X X' F F' c2 x := by
  have e : (j * x)⁻¹ = j⁻¹ * x⁻¹ := by rw [_root_.mul_inv_rev, comm1]
  have a : ad2 (j * x) = ad2 x := by rw [sqrtAbsDet_eq_exp, sqrtAbsDet_eq_exp, logAbsDet_mul₂, l, zero_add]
  simp only [GaussianDampedDifference, e, h1, h2, a, logAbsDet_mul₂, l, zero_add]
  ring
end
theorem sc_inf_inv (w : CP k) (ζ : ℂˣ) : ((scA ((1, Pi.mulSingle w ζ), 1) : _root_.RankinSelbergTheory.G k 1))⁻¹ = scA ((1, Pi.mulSingle w ζ⁻¹), 1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← adelicScalar_mul]
  have : (((1, Pi.mulSingle w ζ), 1) * ((1, Pi.mulSingle w ζ⁻¹), 1) : IdeleGroup₃ k) = 1 := by
    refine Prod.ext (Prod.ext (by simp) ?_) (by simp)
    show (Pi.mulSingle w ζ * Pi.mulSingle w ζ⁻¹ : CP k → ℂˣ) = 1
    rw [← Pi.mulSingle_mul]; simp
  rw [this]; exact map_one (scH (K := k) (ι := Fin 1))
theorem sc_fin_inv (u : AutomorphicTensorProduct.Pl k) (y : (ptV k u).Kˣ) : ((scA (localIdeleEmbedding₂ u y) : _root_.RankinSelbergTheory.G k 1))⁻¹ = scA (localIdeleEmbedding₂ u y⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← adelicScalar_mul]
  have := (jIH (K := k) u).map_mul y y⁻¹
  rw [mul_inv_cancel, map_one] at this
  have e : localIdeleEmbedding₂ u y * localIdeleEmbedding₂ u y⁻¹ = 1 := this.symm
  rw [e]; exact map_one (scH (K := k) (ι := Fin 1))
theorem logAbsDet_complex_unit {w : CP k} {ζ : ℂˣ} (hz : ‖(ζ : ℂ)‖ = 1) : lg (scA ((1, Pi.mulSingle w ζ), 1) : _root_.RankinSelbergTheory.G k 1) = 0 := by
  rw [lg, ad, adelicDet_adelicScalar_fin_one]
  have : abI (((1, Pi.mulSingle w ζ), 1) : IdeleGroup₃ k) = 1 := by
    simp only [abI]
    have e : ∀ w', ‖(((Pi.mulSingle w ζ : CP k → ℂˣ) w' : ℂˣ) : ℂ)‖ = 1 := fun w' => by
      by_cases h : w' = w
      · subst h; simpa using hz
      · simp [Pi.mulSingle_eq_of_ne h]
    simp [e]
  rw [this, Real.log_one]
theorem logAbsDet_finite_unit {u : AutomorphicTensorProduct.Pl k} {y : (ptV k u).Kˣ} (hy : ‖(y : (ptV k u).K)‖ = 1) : lg (scA (localIdeleEmbedding₂ u y) : _root_.RankinSelbergTheory.G k 1) = 0 := by
  rw [lg, ad, adelicDet_adelicScalar_fin_one, ideleNorm_localIdeleInclusion]
  exact (congrArg Real.log hy).trans Real.log_one
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory BaseChangeAndInduction.GL2ConverseAnalysis Matrix
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k]
section
variable {D : SolubleTowers.Cv.D1 k} {X X' : FiniteSchwartzBruhatData k} {Φ : CP k → ℂ → ℂ}
theorem bad_inf (hT : D.Test Φ) {c2 : ℂ} {w : CP k} {ζ : ℂˣ} (hz : ζ ^ D.p = 1) (x : _root_.RankinSelbergTheory.G k 1) :
    GaussianDampedDifference X X' (fun w x => Φ w x * wI D.ω w x) (fun w x => ComplexFourierTransform (Φ w) x * (wI D.ω w x)⁻¹) c2 (scA ((1, Pi.mulSingle w ζ), 1) * x) =
      1 * GaussianDampedDifference X X' (fun w x => Φ w x * wI D.ω w x) (fun w x => ComplexFourierTransform (Φ w) x * (wI D.ω w x)⁻¹) c2 x := by
  have n : ‖(ζ : ℂ)‖ = 1 := by
    have p0 := D.pp.pos
    have : ‖(ζ : ℂ)‖ ^ D.p = 1 := by rw [← norm_pow, ← Units.val_pow_eq_pow_val, hz]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) p0.ne').1 this
  have h : ∀ y, Φ w (ζ * y) * (D.ω.co w ζ : ℂ) = Φ w y := fun y => (hT w).2.2.2 ζ y hz
  refine Ps_mul (fun x => Ph_scalar_complex_place_mul _ _ w ζ 1 (fun g => test_F h g) x) (fun x => ?_) (logAbsDet_complex_unit n) x
  rw [sc_inf_inv]
  exact Ph_scalar_complex_place_mul _ _ w ζ⁻¹ 1 (fun g => test_F' h n g) x
theorem bad_fin {c2 : ℂ} {u : AutomorphicTensorProduct.Pl k} (hu : u ∈ D.U) (hd : X.IsDual X') (hc : ∀ v, X.c v = D.χ v) {F F' : CP k → ℂ → ℂ}
    (hU : ∀ y : (ptV k u).Kˣ, ‖(y : (ptV k u).K)‖ = 1 → ∀ z, X.A u (fun i => y * z i) * (lch D.lam u y : ℂ) = X.A u z)
    {y : (ptV k u).Kˣ} (hy : ‖(y : (ptV k u).K)‖ = 1) (x : _root_.RankinSelbergTheory.G k 1) :
    GaussianDampedDifference X X' F F' c2 (scA (localIdeleEmbedding₂ u y) * x) = ((lch D.lam u y : ℂ))⁻¹ * GaussianDampedDifference X X' F F' c2 x := by
  have n0 : (lch D.lam u y : ℂ) ≠ 0 := Units.ne_zero _
  have c1 : X.c u y = 1 := by
    rw [hc, (D.atU u hu).1]; exact (D.atU u hu).2.1 y hy
  have dm : ∀ (a : (ptV k u).Kˣ) (g : GLv (Fin 1) u), LocalCoefficients.Loc.dt (x := ptV k u) (GeneralLinearGroup.scalar _ a * g) = a * LocalCoefficients.Loc.dt (x := ptV k u) g := fun a g => by
    refine (map_mul _ _ _).trans (congrArg (· * _) ?_)
    simp [GeneralLinearGroup.det]
  refine Ps_mul (fun x => Ph_scalar_finite_place_mul _ _ u y _ (fun g => ?_) x) (fun x => ?_) (logAbsDet_finite_unit hy) x
  · rw [FiniteSchwartzBruhatData.H, FiniteSchwartzBruhatData.H, dm, map_mul, c1, Units.val_mul]
    have t := hU y hy fun _ => (LocalCoefficients.Loc.dt (x := ptV k u) g : (ptV k u).K)
    have e : X.A u (fun _ => ((y * LocalCoefficients.Loc.dt (x := ptV k u) g : (ptV k u).Kˣ) : (ptV k u).K)) = ((lch D.lam u y : ℂ))⁻¹ * X.A u fun _ => (LocalCoefficients.Loc.dt (x := ptV k u) g : (ptV k u).K) := by
      rw [eq_inv_mul_iff_mul_eq₀ n0, mul_comm]; simpa only [Units.val_mul] using t
    rw [e]; simp only [Units.val_one, _root_.one_mul]; ring
  · rw [sc_fin_inv]
    refine Ph_scalar_finite_place_mul _ _ u y⁻¹ _ (fun g => ?_) x
    have t := hat_unit (gp u) y hy _ (hU y hy) fun _ => (LocalCoefficients.Loc.dt (x := ptV k u) g : (ptV k u).K)
    have c2' : X'.c u y⁻¹ = 1 := by rw [(hd u).2]; simp [c1]
    have e : X'.A u (fun _ => ((y⁻¹ * LocalCoefficients.Loc.dt (x := ptV k u) g : (ptV k u).Kˣ) : (ptV k u).K)) = ((lch D.lam u y : ℂ))⁻¹ * X'.A u fun _ => (LocalCoefficients.Loc.dt (x := ptV k u) g : (ptV k u).K) := by
      rw [(hd u).1, eq_inv_mul_iff_mul_eq₀ n0, mul_comm]; simpa only [Units.val_mul] using t
    rw [FiniteSchwartzBruhatData.H, FiniteSchwartzBruhatData.H, dm, map_mul, c2', Units.val_mul, e]; simp only [Units.val_one, _root_.one_mul]; ring
end
set_option maxHeartbeats 1000000 in
theorem tate_method_of_sums (hS : TotallyComplexSummability) (hF : FEn) (hI : FourierTransformRapidDecay) : TM := by
  intro k _ D
  have tc := D.tc
  have := empty_case tc
  have uω := D.uh
  obtain ⟨c, c0, nice⟩ := D.nice
  obtain ⟨η, η1, η2, η3⟩ := exists_invInvariant_haar_glOne (k := k)
  refine ⟨c * 2 ^ Fintype.card (CP k), fun X X' Φ hT hd hc hU => ?_⟩
  have hT0 : ∀ w, T0 (Φ w) := fun w => ⟨(hT w).1, (hT w).2.1, (hT w).2.2.1⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℂ, c2 = c * 2 ^ Fintype.card (CP k) := ⟨_, rfl⟩
  obtain ⟨F, hF1⟩ : ∃ F : CP k → ℂ → ℂ, F = fun w x => Φ w x * wI D.ω w x := ⟨_, rfl⟩
  obtain ⟨F', hF2⟩ : ∃ F' : CP k → ℂ → ℂ, F' = fun w x => ComplexFourierTransform (Φ w) x * (wI D.ω w x)⁻¹ := ⟨_, rfl⟩
  have ce : Continuous (en : GL (Fin 1) ℂ → ℂ) := continuous_glOneEntry
  have dF : ∀ w, Continuous (fun g : GL (Fin 1) ℂ => F w (en g)) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖F w y‖ * (1 + ‖y‖) ^ N ≤ C := fun w => by
    rw [hF1]
    refine ⟨((hT0 w).1.continuous.comp ce).mul (continuous_wI_en _ w), fun N => ?_⟩
    obtain ⟨C, hC⟩ := (hT0 w).dec N
    exact ⟨C, fun y => by
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (norm_complex_component_le_one uω w y)) (by positivity)) (hC y)⟩
  have dF' : ∀ w, Continuous (fun g : GL (Fin 1) ℂ => F' w (en g)) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖F' w y‖ * (1 + ‖y‖) ^ N ≤ C := fun w => by
    rw [hF2]
    refine ⟨((hI _ (hT0 w)).1.comp ce).mul ((continuous_wI_en _ w).inv₀ fun g => ?_), fun N => ?_⟩
    · rw [wI_en_eq_co_det]; exact Units.ne_zero _
    obtain ⟨C, hC⟩ := (hI _ (hT0 w)).2 N
    exact ⟨C, fun y => by
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (norm_inv_wI_le_one uω w y)) (by positivity)) (hC y)⟩
  obtain ⟨s1, s2, s3⟩ := hS k X F tc dF
  obtain ⟨s1', s2', s3'⟩ := hS k X' F' tc dF'
  have good : ∀ μ : Hecke k, G0 D.p μ → (∀ u ∈ D.U, μ.Unr u) →
      Integrable (fun x => IdelicSchwartzBruhatFunction X F x * (D.lam.hmul μ).χ (adelicDet x) * ad2 x * cexp (-(lg x : ℂ) ^ 2)) η ∧
      Integrable (fun x => IdelicSchwartzBruhatFunction X' F' x⁻¹ * (D.lam.hmul μ).χ (adelicDet x) * (ad2 x)⁻¹ * cexp (-(lg x : ℂ) ^ 2)) η ∧
      ∫ x, IdelicSchwartzBruhatFunction X F x * (D.lam.hmul μ).χ (adelicDet x) * ad2 x * cexp (-(lg x : ℂ) ^ 2) ∂η =
        ∫ x, c2 * (IdelicSchwartzBruhatFunction X' F' x⁻¹ * (D.lam.hmul μ).χ (adelicDet x) * (ad2 x)⁻¹) * cexp (-(lg x : ℂ) ^ 2) ∂η := fun μ g0 ur => by
    obtain ⟨e, t, l, r, aω⟩ := (tate_thesis_unitary_hecke k D.ω uω).1
    obtain ⟨e', t', l', r', aμ⟩ := (tate_thesis_unitary_hecke k μ g0.1).1
    have uχ : UH (D.lam.hmul μ) := fun a => by
      have h1 := D.fin.2 a
      have h2 := g0.1 a
      simp only [Hecke.hmul, MonoidHom.mul_apply, Units.val_mul, norm_mul, h1, h2, _root_.one_mul]
    have aχ : AtInf (D.lam.hmul μ) e' t' l' r' := ⟨fun w => isEmptyElim w, fun w x => by
      rw [Hecke.hmul_co, show D.lam.co w x = 1 from D.fin.1.2 _, _root_.one_mul]; exact aμ.2 w x⟩
    have hN : IsEntireWithFunctionalEquation₂ (fun v => parameterOfQuasicharacter _ (X.w (D.lam.hmul μ) v)) c (fun s => ∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * I) s) := by
      have e1 : (fun v => parameterOfQuasicharacter _ (X.w (D.lam.hmul μ) v)) = fun v => parameterOfQuasicharacter _ (D.χ v * lch D.lam v * lch μ v) := funext fun v => by
        rw [FiniteSchwartzBruhatData.w, hc, localCharacter_mul₃]; exact congrArg (parameterOfQuasicharacter _) (MonoidHom.ext fun y => by simp [_root_.mul_assoc])
      rw [e1]; exact nice μ e t l r e' t' l' r' g0 ur aω aμ
    have := hF k η X X' D.ω (D.lam.hmul μ) Φ c e t l r e' t' l' r' tc uω uχ hT0 hd aω aχ hN
    rw [← hF1, ← hF2, ← hc2] at this
    exact this
  have iΨ : Integrable (GaussianDampedDifference X X' F F' c2) η := by
    obtain ⟨i1, i2, -⟩ := good (Hecke.one k) ⟨fun _ => by simp [Hecke.one], fun w ζ _ => by simp [Hecke.one, Hecke.co]⟩
      (fun v _ x _ => by simp [Hecke.loc_apply, Hecke.one])
    obtain ⟨χ₀, h₀⟩ : ∃ χ₀ : Hecke k, χ₀ = D.lam.hmul (Hecke.one k) := ⟨_, rfl⟩
    rw [← h₀] at i1 i2
    have u₀ : UH χ₀ := fun a => by
      rw [h₀]; simpa [Hecke.hmul, Hecke.one] using D.fin.2 a
    have ci : Continuous fun x : _root_.RankinSelbergTheory.G k 1 => (((χ₀.χ (adelicDet x))⁻¹ : ℂˣ) : ℂ) :=
      Units.continuous_val.comp ((χ₀.cont.comp continuous_adelicDet).inv)
    have bi : ∀ x : _root_.RankinSelbergTheory.G k 1, ‖(((χ₀.χ (adelicDet x))⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := fun x => by
      rw [Units.val_inv_eq_inv_val, norm_inv, u₀, inv_one]
    have j1 := i1.bdd_mul ci.aestronglyMeasurable (.of_forall bi)
    have j2 := (i2.bdd_mul ci.aestronglyMeasurable (.of_forall bi)).const_mul c2
    refine (j1.sub j2).congr (.of_forall fun x => ?_)
    have o : (((χ₀.χ (adelicDet x))⁻¹ : ℂˣ) : ℂ) * (χ₀.χ (adelicDet x) : ℂ) = 1 := by rw [← Units.val_mul]; simp
    simp only [Pi.sub_apply, GaussianDampedDifference]
    linear_combination ((IdelicSchwartzBruhatFunction X F x * ad2 x - c2 * (IdelicSchwartzBruhatFunction X' F' x⁻¹ * (ad2 x)⁻¹)) * cexp (-(lg x : ℂ) ^ 2)) * o
  have hh : ∀ χ : _root_.RankinSelbergTheory.G k 1 →* ℂ, Continuous χ ∧ (∀ g, ‖χ g‖ = 1) → (∀ γ ∈ (rationalToAdelicGL₄ k (Fin 1)).range, χ γ = 1) →
      ∫ x, χ x * GaussianDampedDifference X X' F F' c2 x ∂η = 0 := fun χ u t => by
    obtain ⟨χ', hχ'⟩ : ∃ χ' : Hecke k, χ' = ⟨(χ.comp scH).toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (u.1.comp continuous_adelicScalar), fun a =>
      Units.ext (t _ ⟨_, (adelicScalar_principalIdele a).symm⟩)⟩ := ⟨_, rfl⟩
    have e : ∀ x, (χ'.χ (adelicDet x) : ℂ) = χ x := fun x => by rw [hχ']; exact congrArg χ (adelicScalar_adelicDet x)
    obtain ⟨μ, hμ⟩ : ∃ μ : Hecke k, μ = (D.lam.pow (-1)).hmul χ' := ⟨_, rfl⟩
    have e2 : ∀ a : IdeleGroup₃ k, (D.lam.hmul μ).χ a = χ'.χ a := fun a => by rw [hμ]; simp [Hecke.hmul, Hecke.pow]
    have e3 : ∀ a : IdeleGroup₃ k, χ'.χ a = D.lam.χ a * μ.χ a := fun a => (e2 a).symm
    have uμ : UH μ := fun a => by
      have a1 : ‖(χ'.χ a : ℂ)‖ = 1 := by
        have := u.2 (scA a)
        rw [← e, adelicDet_adelicScalar_fin_one] at this; exact this
      have a2 := D.fin.2 a
      rw [e3, Units.val_mul, norm_mul, a2, _root_.one_mul] at a1
      exact a1
    by_cases g0 : ∀ w (ζ : ℂˣ), ζ ^ D.p = 1 → μ.co w ζ = 1
    · by_cases ur : ∀ u ∈ D.U, μ.Unr u
      · obtain ⟨j1, j2, j3⟩ := good μ ⟨uμ, g0⟩ ur
        simp only [e2, e] at j1 j2 j3
        have j2c : Integrable (fun x => c2 * (IdelicSchwartzBruhatFunction X' F' x⁻¹ * χ x * (ad2 x)⁻¹) * cexp (-(lg x : ℂ) ^ 2)) η := by
          simpa only [_root_.mul_assoc] using j2.const_mul c2
        rw [← sub_eq_zero, ← integral_sub j1 j2c] at j3
        rw [← j3]; refine integral_congr_ae (.of_forall fun x => ?_); simp only [GaussianDampedDifference]; ring
      · simp only [Hecke.Unr, not_forall] at ur
        obtain ⟨v, m, y, n, ne⟩ := ur
        refine van χ (scA (localIdeleEmbedding₂ v y)) ((lch D.lam v y : ℂ))⁻¹ (fun x => bad_fin m hd hc (hU v m) n x) fun h => ne ?_
        have a : χ (scA (localIdeleEmbedding₂ v y)) = (lch D.lam v y : ℂ) * (μ.loc v y : ℂ) := by
          rw [← e, adelicDet_adelicScalar_fin_one, e3, Units.val_mul, show μ.loc v y = _ from Hecke.loc_apply μ v y]
          exact congrArg (· * _) (congrArg Units.val (Hecke.loc_apply D.lam v y).symm)
        have n0 : (lch D.lam v y : ℂ) ≠ 0 := Units.ne_zero _
        rw [a] at h
        refine Units.ext ?_
        rw [Units.val_one, ← h]; field_simp
    · push Not at g0
      obtain ⟨w, ζ, hz, ne⟩ := g0
      refine van χ (scA ((1, Pi.mulSingle w ζ), 1)) 1 (fun x => by rw [hF1, hF2]; exact bad_inf hT hz x) fun h => ne ?_
      have a : χ (scA ((1, Pi.mulSingle w ζ), 1)) = (μ.co w ζ : ℂ) := by
        rw [← e, adelicDet_adelicScalar_fin_one, e3, Units.val_mul, show D.lam.χ ((1, Pi.mulSingle w ζ), 1) = 1 from D.fin.1.2 _]
        simp [Hecke.co]
      rw [a, _root_.mul_one] at h
      exact Units.ext h
  obtain ⟨T, hTd⟩ : ∃ T : _root_.RankinSelbergTheory.G k 1 → ℂ, T = fun x => ((∑' a : kˣ, IdelicSchwartzBruhatFunction X F (sc a * (x.1, 1))) * ad2 x -
      c2 * ((∑' a : kˣ, IdelicSchwartzBruhatFunction X' F' (sc a * ((x⁻¹).1, 1))) * (ad2 x)⁻¹)) * cexp (-(lg x : ℂ) ^ 2) := ⟨_, rfl⟩
  have cT : Continuous T := by
    have l1 := continuous_logAbsDet₃ (k := k)
    have a1 := continuous_sqrtAbsDet (k := k)
    have a2 : Continuous fun x : _root_.RankinSelbergTheory.G k 1 => (ad2 x)⁻¹ := a1.inv₀ fun x => by rw [sqrtAbsDet_eq_exp]; exact Complex.exp_ne_zero _
    have t1 : Continuous fun x : _root_.RankinSelbergTheory.G k 1 => ∑' a : kˣ, IdelicSchwartzBruhatFunction X F (sc a * (x.1, 1)) := s2.comp continuous_fst
    have t2 : Continuous fun x : _root_.RankinSelbergTheory.G k 1 => ∑' a : kˣ, IdelicSchwartzBruhatFunction X' F' (sc a * ((x⁻¹).1, 1)) := s2'.comp (continuous_fst.comp continuous_inv)
    rw [hTd]
    exact ((t1.mul a1).sub (continuous_const.mul (t2.mul a2))).mul (by fun_prop)
  have he : ∀ᶠ x in 𝓝 (1 : _root_.RankinSelbergTheory.G k 1), T x = ∑' γ : (rationalToAdelicGL₄ k (Fin 1)).range, GaussianDampedDifference X X' F F' c2 (γ * x) := by
    have o1 : ∀ᶠ x : _root_.RankinSelbergTheory.G k 1 in 𝓝 1, ∀ g : _root_.RankinSelbergTheory.G k 1, IdelicSchwartzBruhatFunction X F (g.1, g.2 * x.2) = IdelicSchwartzBruhatFunction X F g :=
      (continuous_snd.tendsto' (1 : _root_.RankinSelbergTheory.G k 1) 1 rfl).eventually s3
    have o2 : ∀ᶠ x : _root_.RankinSelbergTheory.G k 1 in 𝓝 1, ∀ g : _root_.RankinSelbergTheory.G k 1, IdelicSchwartzBruhatFunction X' F' (g.1, g.2 * (x⁻¹).2) = IdelicSchwartzBruhatFunction X' F' g :=
      ((continuous_snd.comp continuous_inv).tendsto' (1 : _root_.RankinSelbergTheory.G k 1) 1 (by simp)).eventually s3'
    filter_upwards [o1, o2] with x a1 a2
    rw [sum_sc fun γ => GaussianDampedDifference X X' F F' c2 (γ * x)]
    have b1 : ∀ a : kˣ, IdelicSchwartzBruhatFunction X F (sc a * x) = IdelicSchwartzBruhatFunction X F (sc a * (x.1, 1)) := fun a => by
      rw [← a1 (sc a * (x.1, 1))]
      congr 1
      exact Prod.ext rfl (by simp)
    have b2 : ∀ a : kˣ, IdelicSchwartzBruhatFunction X' F' (sc a * x⁻¹) = IdelicSchwartzBruhatFunction X' F' (sc a * ((x⁻¹).1, 1)) := fun a => by
      rw [← a2 (sc a * ((x⁻¹).1, 1))]
      congr 1
      exact Prod.ext rfl (by simp)
    have b3 : ∀ a : kˣ, ad2 (sc a * x) = ad2 x := fun a => by rw [sqrtAbsDet_eq_exp, sqrtAbsDet_eq_exp, lg_sc_mul]
    have sA := s1 (x.1, 1)
    have sB : Summable fun a : kˣ => IdelicSchwartzBruhatFunction X' F' (sc a⁻¹ * ((x⁻¹).1, 1)) :=
      (Equiv.inv kˣ).summable_iff.2 (s1' ((x⁻¹).1, 1))
    have b4 : ∀ a : kˣ, GaussianDampedDifference X X' F F' c2 (sc a * x) = (IdelicSchwartzBruhatFunction X F (sc a * (x.1, 1)) * ad2 x -
        c2 * (IdelicSchwartzBruhatFunction X' F' (sc a⁻¹ * ((x⁻¹).1, 1)) * (ad2 x)⁻¹)) * cexp (-(lg x : ℂ) ^ 2) := fun a => by
      simp only [GaussianDampedDifference, inv_sc, b1, b2, b3, lg_sc_mul]
    simp only [b4]
    rw [tsum_mul_right, (sA.mul_right _).tsum_sub ((sB.mul_right _).mul_left c2), tsum_mul_right, tsum_mul_left, tsum_mul_right,
      tsum_inv' fun a => IdelicSchwartzBruhatFunction X' F' (sc a * ((x⁻¹).1, 1)), hTd]
  have z := tsum_eq_zero_of_char_integrals_vanish (η := η) iΨ hh cT he
  rw [hTd] at z
  simp only [inv_one, sqrtAbsDet_eq_exp, logAbsDet_one] at z
  have u1 : ((1 : _root_.RankinSelbergTheory.G k 1).1, (1 : GL (Fin 1) (FiniteAdeles₄ k))) = (1 : _root_.RankinSelbergTheory.G k 1) := rfl
  simp only [u1, _root_.mul_one] at z
  subst hF1 hF2 hc2
  simpa [sub_eq_zero] using z
end SolubleTowers.RankOneConverseTate
end
end
section
namespace SolubleTowers.RankOneConverseTate
theorem fEn (hE : Eul) (hI : FourierTransformRapidDecay) : FEn := feN hE hI
theorem tM (hS : TotallyComplexSummability) (hF : FEn) (hI : FourierTransformRapidDecay) : TM := tate_method_of_sums hS hF hI
end SolubleTowers.RankOneConverseTate
end
