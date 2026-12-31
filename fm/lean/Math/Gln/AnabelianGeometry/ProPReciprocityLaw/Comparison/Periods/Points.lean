import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.FormalGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
open MvPowerSeries

variable {σ τ K B : Type} [Fintype σ] [Fintype τ] [NormedField K] [NormedCommRing B]
  [NormedAlgebra K B] {g : ℕ}

def addAt (G : ThetaLaw K g) (a b : Fin g → B) : Fin g → B :=
  fun i => evalAt (Sum.elim a b) (G.add i)

def subAt (G : ThetaLaw K g) (a b : Fin g → B) : Fin g → B :=
  fun i => evalAt (Sum.elim a b) (G.sub i)

structure AreCombinations (G : ThetaLaw K g) (a b : Fin g → B) (y : ℤ × ℤ → Fin g → B) : Prop where
  norm_lt : ∀ v, ‖y v‖ < 1
  integral : ∀ v i, ∃ f : MvPowerSeries _ K, BoundedBy 1 f ∧ y v i = evalAt (Sum.elim a b) f
  zero : y 0 = 0
  fst : y (1, 0) = a
  snd : y (0, 1) = b
  add : ∀ v w, addAt G (y v) (y w) = y (v + w)
  sub : ∀ v w, subAt G (y v) (y w) = y (v - w)

theorem norm_sumElim_lt {a b : σ → B} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖Sum.elim a b‖ < 1 := by
  rw [pi_norm_lt_iff one_pos] at *
  exact Sum.rec ha hb

omit [Fintype σ] in
theorem boundedBy_one : BoundedBy 1 (1 : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_one]
  split_ifs <;> simp

variable [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B]

theorem norm_evalAt_sub_constantCoeff_lt {f : MvPowerSeries σ K} (hf : BoundedBy 1 f) {a : σ → B}
    (ha : ‖a‖ < 1) : ‖evalAt a f - algebraMap K B (constantCoeff f)‖ < 1 := by
  rw [← evalAt_origin]
  exact (hf.norm_evalAt_sub_le ha (by simp)).trans_lt (by simpa using ha)

namespace IsFormalPoint
variable {U : σ → MvPowerSeries τ K} (hU : IsFormalPoint U) {f : MvPowerSeries σ K} {a : τ → B}
include hU

theorem norm_lt (ha : ‖a‖ < 1) : ‖fun i => evalAt a (U i)‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 fun i => by
    simpa [hU.constant] using norm_evalAt_sub_constantCoeff_lt (hU.integral i) ha

theorem isConvergent (hf : IsConvergent f) : IsConvergent (subst U f) := hf.subst hU.1 hU.2

theorem eval (hf : IsConvergent f) (ha : ‖a‖ < 1) :
    evalAt a (subst U f) = evalAt (fun i => evalAt a (U i)) f := evalAt_subst hf hU.1 hU.2 ha

end IsFormalPoint

variable {f : MvPowerSeries (Fin g) K} {a b : Fin g → B}

theorem isConvergent_left (hf : IsConvergent f) : IsConvergent (left f) :=
  (isFormalPoint_X _).isConvergent hf

theorem isConvergent_right (hf : IsConvergent f) : IsConvergent (right f) :=
  (isFormalPoint_X _).isConvergent hf

theorem evalAt_left (hf : IsConvergent f) (h : ‖Sum.elim a b‖ < 1) :
    evalAt (Sum.elim a b) (left f) = evalAt a f := by
  simp only [left, (isFormalPoint_X _).eval hf h, evalAt_X, Sum.elim_inl]

theorem evalAt_right (hf : IsConvergent f) (h : ‖Sum.elim a b‖ < 1) :
    evalAt (Sum.elim a b) (right f) = evalAt b f := by
  simp only [right, (isFormalPoint_X _).eval hf h, evalAt_X, Sum.elim_inr]

variable [CharZero K] {G : ThetaLaw K g} (hG : IsIntegralLaw G)
include hG

theorem exists_areCombinations (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ∃ y, AreCombinations G a b y := by
  obtain ⟨x, hx, h0, h1, h2, hadd, hsub⟩ := exists_combinations hG
  have h := norm_sumElim_lt ha hb
  have key (v w) {f : MvPowerSeries _ K} (hf : BoundedBy 1 f) :=
    (((hx v).sumElim (hx w)).eval hf.isConvergent h).trans
      (congrArg (evalAt · f) (Sum.comp_elim (evalAt (Sum.elim a b)) (x v) (x w)))
  refine ⟨fun v i => evalAt (Sum.elim a b) (x v i), fun v => (hx v).norm_lt h,
    fun v i => ⟨_, (hx v).2 i, rfl⟩, ?_, ?_, ?_, fun v w => ?_, fun v w => ?_⟩ <;> funext i
  · simp [h0, evalAt]
  · simp [h1, evalAt_X]
  · simp [h2, evalAt_X]
  · rw [hadd]
    exact (key v w (hG.add_mem i)).symm
  · rw [hsub]
    exact (key v w (hG.sub_mem i)).symm

theorem zero_addAt (hb : ‖b‖ < 1) : addAt G 0 b = b := by
  obtain ⟨y, hy⟩ := exists_areCombinations hG hb hb
  rw [← hy.zero, ← hy.fst, hy.add, zero_add]

theorem isConvergent_coboundary (hf : IsConvergent f) : IsConvergent (G.coboundary f) :=
  (((isFormalPoint_add hG).isConvergent hf).sub (isConvergent_left hf)).sub (isConvergent_right hf)

theorem evalAt_coboundary (hf : IsConvergent f) (h : ‖Sum.elim a b‖ < 1) :
    evalAt (Sum.elim a b) (G.coboundary f) = evalAt (addAt G a b) f - evalAt a f - evalAt b f := by
  have h₁ := (isFormalPoint_add hG).isConvergent hf
  rw [ThetaLaw.coboundary, evalAt_sub (h₁.sub (isConvergent_left hf)) (isConvergent_right hf) h,
    evalAt_sub h₁ (isConvergent_left hf) h, evalAt_left hf h, evalAt_right hf h,
    (isFormalPoint_add hG).eval hf h]
  rfl

theorem boundedBy_pderiv_formalLog (i j : Fin g) : BoundedBy 1 (pderiv j (G.log i)) :=
  quasiLog_castAdd G i ▸ hG.pderiv_mem _ j

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
include p

theorem isConvergent_quasiLog (i : Fin (g + g)) : IsConvergent (G.quasiLog i) :=
  isConvergent_of_pderiv p fun j => BoundedBy.isConvergent (M := 1) (hG.pderiv_mem i j)

theorem isConvergent_formalLog (i : Fin g) : IsConvergent (G.log i) :=
  quasiLog_castAdd G i ▸ isConvergent_quasiLog hG p _

theorem isConvergent_zeta (i : Fin g) : IsConvergent (G.zeta i) :=
  quasiLog_natAdd G i ▸ isConvergent_quasiLog hG p _

theorem isConvergent_logTheta : IsConvergent G.logTheta :=
  isConvergent_of_pderiv p fun j => hG.pderiv_logTheta j ▸ IsConvergent.sum _ fun i =>
    (isConvergent_zeta hG p i).mul (boundedBy_pderiv_formalLog hG i j).isConvergent

theorem norm_quasiLog_addAt_sub_le (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (g + g)) :
    ‖evalAt (addAt G a b) (G.quasiLog i) - evalAt a (G.quasiLog i) - evalAt b (G.quasiLog i)‖ ≤ 1 := by
  rw [← evalAt_coboundary hG (isConvergent_quasiLog hG p i) (norm_sumElim_lt ha hb)]
  exact BoundedBy.norm_evalAt_le (hG.coboundary_mem i) (norm_sumElim_lt ha hb)

theorem formalLog_addAt (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin g) :
    evalAt (addAt G a b) (G.log i) = evalAt a (G.log i) + evalAt b (G.log i) := by
  rw [← sub_eq_zero, ← sub_sub,
    ← evalAt_coboundary hG (isConvergent_formalLog hG p i) (norm_sumElim_lt ha hb)]
  simp [ThetaLaw.coboundary, hG.log_add, evalAt]

theorem logTheta_addAt (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    evalAt (addAt G a b) G.logTheta + evalAt (subAt G a b) G.logTheta =
      2 • evalAt a G.logTheta + 2 • evalAt b G.logTheta +
        logAt K (evalAt (Sum.elim a b) G.parallelogram) := by
  have h := norm_sumElim_lt ha hb
  have hs := isConvergent_logTheta hG p
  have hl := isConvergent_left hs
  have hr := isConvergent_right hs
  have hD : BoundedBy 1 G.parallelogram := hG.parallelogram_mem
  have hU : IsFormalPoint fun _ : Unit => G.parallelogram - 1 :=
    ⟨by simp [hG.constantCoeff_parallelogram], fun _ => hD.sub boundedBy_one⟩
  have h1 : evalAt (Sum.elim a b) (1 : MvPowerSeries _ K) = 1 := by
    simpa using evalAt_C (a := Sum.elim a b) (1 : K)
  have e := congrArg (evalAt (Sum.elim a b)) hG.logTheta_add
  rw [two_mul, two_mul, PowerSeries.subst_def,
    evalAt_add ((isFormalPoint_add hG).isConvergent hs) ((isFormalPoint_sub hG).isConvergent hs) h,
    evalAt_add ((hl.add hl).add (hr.add hr)) (hU.isConvergent (isConvergent_log p)) h,
    evalAt_add (hl.add hl) (hr.add hr) h, evalAt_add hl hl h, evalAt_add hr hr h, evalAt_left hs h,
    evalAt_right hs h, (isFormalPoint_add hG).eval hs h, (isFormalPoint_sub hG).eval hs h,
    hU.eval (isConvergent_log p) h, evalAt_sub hD.isConvergent boundedBy_one.isConvergent h,
    h1] at e
  rwa [two_nsmul, two_nsmul]

end MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
