import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
section
open Complex
noncomputable section
namespace CompletedLFunctionTheory.VerticalStripDecay
theorem norm_Gamma_mul_im_pow_le_of_shift (C : ℝ) : ∀ (k : ℕ) (a b : ℝ), (∀ w : ℂ, a + k ≤ w.re → w.re ≤ b + k → w.im ≠ 0 → ‖Gamma w‖ ≤ C) →
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → w.im ≠ 0 → ‖Gamma w‖ * |w.im| ^ k ≤ C := by
  intro k
  induction k with
  | zero => intro a b h w h1 h2 h3; simpa using h w (by simpa using h1) (by simpa using h2) h3
  | succ k ih =>
    intro a b h w h1 h2 h3
    have h' := ih (a + 1) (b + 1) (fun w' h1' h2' h3' => h w' (by push_cast at *; linarith)
      (by push_cast at *; linarith) h3') (w + 1) (by simp; linarith) (by simp; linarith) (by simpa using h3)
    have hw : w ≠ 0 := fun h0 => by rw [h0] at h3; simp at h3
    rw [Complex.Gamma_add_one w hw, norm_mul] at h'
    have im1 : (w + 1).im = w.im := by simp
    rw [im1] at h'
    have hn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have g0 : 0 ≤ ‖Gamma w‖ * |w.im| ^ k := by positivity
    calc ‖Gamma w‖ * |w.im| ^ (k + 1) = ‖Gamma w‖ * |w.im| ^ k * |w.im| := by ring
      _ ≤ ‖Gamma w‖ * |w.im| ^ k * ‖w‖ := by gcongr
      _ = ‖w‖ * ‖Gamma w‖ * |w.im| ^ k := by ring
      _ ≤ C := h'
theorem exists_norm_Gamma_mul_im_pow_le (a b : ℝ) (N : ℕ) : ∃ C, ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 1 / 2 ≤ |w.im| →
    ‖Gamma w‖ * |w.im| ^ N ≤ C := by
  obtain ⟨k0, hk0⟩ := exists_nat_ge (1 - a)
  have hc : ContinuousOn Real.Gamma (Set.Icc (a + (N + k0 : ℕ)) (b + (N + k0 : ℕ))) := fun x hx =>
    (Real.differentiableAt_Gamma fun m hm => by
      have : (0:ℝ) ≤ m := m.cast_nonneg
      have := hx.1; push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) N]).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : ∀ w : ℂ, a + (N + k0 : ℕ) ≤ w.re → w.re ≤ b + (N + k0 : ℕ) → w.im ≠ 0 → ‖Gamma w‖ ≤ |M| := fun w h1 h2 _ => by
    have hpos : 0 < w.re := by push_cast at h1; linarith [Nat.cast_nonneg (α := ℝ) N]
    have := hM _ ⟨h1, h2⟩
    rw [Real.norm_eq_abs] at this
    linarith [LocalFactorsTheory.norm_Gamma_le hpos, le_abs_self (Real.Gamma w.re), le_abs_self M]
  refine ⟨|M| * 2 ^ k0, fun w h1 h2 h3 => ?_⟩
  have hi : w.im ≠ 0 := fun h0 => by rw [h0] at h3; norm_num at h3
  have := norm_Gamma_mul_im_pow_le_of_shift |M| (N + k0) a b hb w h1 h2 hi
  have hp : (1 : ℝ) ≤ (2 * |w.im|) ^ k0 := one_le_pow₀ (by linarith)
  have g0 : 0 ≤ ‖Gamma w‖ * |w.im| ^ N := by positivity
  calc ‖Gamma w‖ * |w.im| ^ N ≤ ‖Gamma w‖ * |w.im| ^ N * (2 * |w.im|) ^ k0 := le_mul_of_one_le_right g0 hp
    _ = (‖Gamma w‖ * |w.im| ^ (N + k0)) * 2 ^ k0 := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := by gcongr
end CompletedLFunctionTheory.VerticalStripDecay
namespace CompletedLFunctionTheory
theorem decay : Decay := by
  intro x y N
  obtain ⟨C1, h1⟩ := VerticalStripDecay.exists_norm_Gamma_mul_im_pow_le (x / 2) (y / 2) N
  obtain ⟨C2, h2⟩ := LocalFactorsTheory.cpow_bdd Real.pi_pos (-y / 2) (-x / 2)
  refine ⟨C2 * C1 * 2 ^ N, fun s hs1 hs2 hs3 => ?_⟩
  have wre : (s / 2).re = s.re / 2 := by simp
  have wim : (s / 2).im = s.im / 2 := by simp
  have A := h2 (-s / 2) (by simp; linarith) (by simp; linarith)
  have B := h1 (s / 2) (by rw [wre]; linarith) (by rw [wre]; linarith)
    (by rw [wim, abs_div]; norm_num; linarith)
  rw [wim, abs_div, abs_two, div_pow] at B
  have hC2 : 0 ≤ C2 := (norm_nonneg _).trans A
  rw [Gammaℝ_def, norm_mul]
  have key := mul_le_mul A B (by positivity) hC2
  calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Gamma (s / 2)‖ * |s.im| ^ N
      = (‖(Real.pi : ℂ) ^ (-s / 2)‖ * (‖Gamma (s / 2)‖ * (|s.im| ^ N / 2 ^ N))) * 2 ^ N := by
        field_simp
    _ ≤ _ := by gcongr
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.VerticalStripDecay
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV psi locR epsPsi)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC)
open AdmissibleField.In (atEm tenC)
open CompletedLFunctionResults (pol)
theorem polyMul {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : RankinSelbergTheory.Poly g) : RankinSelbergTheory.Poly fun s => f s * g s := fun a b => by
  obtain ⟨C, N, h⟩ := hf a b
  obtain ⟨D, M, h'⟩ := hg a b
  refine ⟨|C| * |D|, N + M, fun s h1 h2 => ?_⟩
  have e1 := (h s h1 h2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e2 := (h' s h1 h2).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
  rw [norm_mul, pow_add]
  calc ‖f s‖ * ‖g s‖ ≤ (|C| * (1 + |s.im|) ^ N) * (|D| * (1 + |s.im|) ^ M) :=
        mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem cst (T : Multiset ℝ) : (do let a ← T; pure (a : ℂ)) = Multiset.map (fun t : ℝ => (t : ℂ)) T := by
  simp [Multiset.bind_def]
theorem dualParameter_add₃ {l : SymmetricPowerDeduction.Loc} (a b : l.Par) : dualP (a + b) = dualP a + dualP b := Multiset.map_add _ _ _
theorem parameterLFactorInv_add {l : SymmetricPowerDeduction.Loc} (a b : l.Par) (s : ℂ) : ParameterLFactorInv (a + b) s = ParameterLFactorInv a s * ParameterLFactorInv b s := by
  simp [ParameterLFactorInv]
theorem parameterLFactorInv_zero {l : SymmetricPowerDeduction.Loc} (s : ℂ) : ParameterLFactorInv (0 : l.Par) s = 1 := by simp [ParameterLFactorInv]
theorem LR_add (a b : RealParameter₃) (s : ℂ) : LR (a + b) s = LR a s * LR b s := parameterLFactorInv_add (l := locR) a b s
theorem LR_zero_eq_one (s : ℂ) : LR 0 s = 1 := parameterLFactorInv_zero (l := locR) s
theorem polAdd (X Y : Multiset ℂ) (s : ℂ) : pol (X + Y) s = pol X s * pol Y s := by simp [pol]
section
variable {k : Fld} [NumberField k]
def familyAdd (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => φ.fin v + ψ.fin v, fun w => φ.re w + ψ.re w, fun w => φ.co w + ψ.co w⟩
def zeroFamily : TotallyRealAndCMFunctoriality.Fam k := ⟨fun v => 0, fun w => 0, fun w => 0⟩
def familyFinsetSum {ι : Type} (S : Finset ι) (φ : ι → TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => ∑ i ∈ S, (φ i).fin v, fun w => ∑ i ∈ S, (φ i).re w, fun w => ∑ i ∈ S, (φ i).co w⟩
theorem familyFinsetSum_empty {ι : Type} (φ : ι → TotallyRealAndCMFunctoriality.Fam k) : familyFinsetSum ∅ φ = zeroFamily := by simp [familyFinsetSum, zeroFamily]
theorem familyFinsetSum_insert {ι : Type} {S : Finset ι} {a : ι} (h : a ∉ S) (φ : ι → TotallyRealAndCMFunctoriality.Fam k) :
    familyFinsetSum (insert a S) φ = familyAdd (φ a) (familyFinsetSum S φ) := by
  simp only [familyFinsetSum, familyAdd, Finset.sum_insert h]
theorem dual_add (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : dualF (familyAdd φ ψ) = familyAdd (dualF φ) (dualF ψ) := by
  simp only [dualF, familyAdd]
  congr 1
  · funext v; exact dualParameter_add₃ _ _
  · funext w; exact dualParameter_add₃ (l := locR) _ _
  · funext w; exact Multiset.map_add _ _ _
theorem dualF_zeroFamily : dualF (zeroFamily : TotallyRealAndCMFunctoriality.Fam k) = zeroFamily := by
  simp only [dualF, zeroFamily]
  congr 1
theorem finiteLFactor_familyAdd (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (v s) : LF (familyAdd φ ψ) v s = LF φ v s * LF ψ v s := by
  simp [LF, familyAdd, ParameterLFactorInv]
theorem finiteEpsilon_familyAdd (c) (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (v s) : eF c (familyAdd φ ψ) v s = eF c φ v s * eF c ψ v s := by
  simp [eF, familyAdd, epsPsi]
theorem infiniteLFactor_familyAdd (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (s) : LI (familyAdd φ ψ) s = LI φ s * LI ψ s := by
  rw [LI, LI, LI, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold InfinitePlaceLFactor
  split_ifs with h
  · exact LR_add _ _ s
  · simp [LC, familyAdd]
theorem infiniteEpsilon_familyAdd (c) (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (s) : eI c (familyAdd φ ψ) s = eI c φ s * eI c ψ s := by
  rw [eI, eI, eI, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold eW
  split_ifs with h <;> simp [eR, eC, familyAdd]
theorem LF_zeroFamily (v s) : LF (zeroFamily : TotallyRealAndCMFunctoriality.Fam k) v s = 1 := by simp [LF, zeroFamily, ParameterLFactorInv]
theorem eF_zeroFamily (c v s) : eF c (zeroFamily : TotallyRealAndCMFunctoriality.Fam k) v s = 1 := by simp [eF, zeroFamily, epsPsi]
theorem LI_zeroFamily (s) : LI (zeroFamily : TotallyRealAndCMFunctoriality.Fam k) s = 1 := by
  refine Finset.prod_eq_one fun w _ => ?_
  unfold InfinitePlaceLFactor
  split_ifs with h
  · exact LR_zero_eq_one s
  · simp [LC, zeroFamily]
theorem eI_zeroFamily (c s) : eI c (zeroFamily : TotallyRealAndCMFunctoriality.Fam k) s = 1 := by
  refine Finset.prod_eq_one fun w _ => ?_
  unfold eW
  split_ifs with h <;> simp [eR, eC, zeroFamily]
theorem fin_sup {c : kˣ} {φ : TotallyRealAndCMFunctoriality.Fam k} (h : ∀ᶠ v in cofinite, eF c φ v = 1) (s : ℂ) :
    (Function.mulSupport fun v => eF c φ v s).Finite := by
  refine (Filter.eventually_cofinite.1 h).subset fun v hv h1 => hv ?_
  simp [h1]
theorem globalEpsilon_familyAdd {c : kˣ} {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (h : ∀ᶠ v in cofinite, eF c φ v = 1)
    (h' : ∀ᶠ v in cofinite, eF c ψ v = 1) (s) : eG c (familyAdd φ ψ) s = eG c φ s * eG c ψ s := by
  have : (∏ᶠ v, eF c (familyAdd φ ψ) v s) = (∏ᶠ v, eF c φ v s) * ∏ᶠ v, eF c ψ v s := by
    simp only [finiteEpsilon_familyAdd]
    exact finprod_mul_distrib (fin_sup h s) (fin_sup h' s)
  rw [eG, eG, eG, this, infiniteEpsilon_familyAdd]; ring
theorem fin_add {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {T T' f g} (h : IsEntireFinitePart φ T f) (h' : IsEntireFinitePart ψ T' g) :
    IsEntireFinitePart (familyAdd φ ψ) (T + T') (fun s => f s * g s) := by
  obtain ⟨d, p, e, n⟩ := h
  obtain ⟨d', p', e', n'⟩ := h'
  refine ⟨d.mul d', polyMul p p', fun s hs => ?_, fun s hs => mul_ne_zero (n s hs) (n' s hs)⟩
  obtain ⟨y, hy, ey⟩ := e s hs
  obtain ⟨y', hy', ey'⟩ := e' s hs
  refine ⟨y * y', ?_, ?_⟩
  · simp only [finiteLFactor_familyAdd, mul_inv]
    exact hy.mul hy'
  · show f s * g s = _
    rw [ey, ey']
    simp only [cst, Multiset.map_add, polAdd]
    ring
theorem finI_zeroFamily : IsEntireFinitePart (zeroFamily : TotallyRealAndCMFunctoriality.Fam k) 0 fun _ => 1 := by
  refine ⟨differentiable_const _, fun a b => ⟨1, 0, fun s _ _ => by simp⟩, fun s _ => ⟨1, ?_, by simp [pol]⟩, by simp⟩
  simp only [LF_zeroFamily, inv_one]
  exact hasProd_one
theorem pre_add {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {T T'} (h : HasFunctionalEquationWithPoles φ T) (h' : HasFunctionalEquationWithPoles ψ T') : HasFunctionalEquationWithPoles (familyAdd φ ψ) (T + T') := by
  obtain ⟨f, f', a, B, F, F', a0, B0, E, Q⟩ := h
  obtain ⟨g, g', b, D, G, G', b0, D0, E', Q'⟩ := h'
  refine ⟨fun s => f s * g s, fun s => f' s * g' s, a * b, B * D, fin_add F G, ?_, mul_ne_zero a0 b0, mul_pos B0 D0, fun c => ⟨?_, fun s => ?_⟩, fun s => ?_⟩
  · rw [dual_add, Multiset.map_add]; exact fin_add F' G'
  · filter_upwards [(E c).1, (E' c).1] with v h1 h2
    funext s
    rw [finiteEpsilon_familyAdd, h1, h2]; simp
  · rw [globalEpsilon_familyAdd (E c).1 (E' c).1, (E c).2, (E' c).2]
    push_cast
    rw [Complex.mul_cpow_ofReal_nonneg B0.le D0.le]; ring
  · have q := Q s
    have q' := Q' s
    rw [dual_add, infiniteLFactor_familyAdd, infiniteLFactor_familyAdd]
    simp only [cst, Multiset.map_add, polAdd] at q q' ⊢
    push_cast
    rw [Complex.mul_cpow_ofReal_nonneg B0.le D0.le]
    linear_combination (pol ((Multiset.map (fun t : ℝ => (t : ℂ)) T').map fun t => t * I) s * g s * LI (dualF ψ) (1 - s)) * q +
      (a * (B : ℂ) ^ s * (pol ((Multiset.map (fun t : ℝ => (t : ℂ)) T).map fun t => -(t * I)) (1 - s) * f' (1 - s)) * LI φ s) * q'
theorem preI_zeroFamily : HasFunctionalEquationWithPoles (zeroFamily : TotallyRealAndCMFunctoriality.Fam k) 0 := by
  refine ⟨fun _ => 1, fun _ => 1, 1, 1, finI_zeroFamily, ?_, one_ne_zero, one_pos, fun c => ⟨?_, fun s => ?_⟩, fun s => ?_⟩
  · rw [dualF_zeroFamily]; exact finI_zeroFamily
  · exact Eventually.of_forall fun v => funext fun s => eF_zeroFamily c v s
  · simp [eG, eF_zeroFamily, eI_zeroFamily]
  · simp [pol, dualF_zeroFamily, LI_zeroFamily]
theorem hasFunctionalEquationWithPoles_familyFinsetSum {ι : Type} (S : Finset ι) (φ : ι → TotallyRealAndCMFunctoriality.Fam k) (T : ι → Multiset ℝ) (h : ∀ i, HasFunctionalEquationWithPoles (φ i) (T i)) :
    HasFunctionalEquationWithPoles (familyFinsetSum S φ) (∑ i ∈ S, T i) := by
  induction S using Finset.induction_on with
  | empty => rw [familyFinsetSum_empty]; exact preI_zeroFamily
  | insert a S ha ih => rw [familyFinsetSum_insert ha, Finset.sum_insert ha]; exact pre_add (h a) ih
end
end CompletedLFunctionTheory.VerticalStripDecay
end
end
