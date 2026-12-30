import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.TwistedDivergence
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
section
open MeasureTheory Matrix Filter Topology Module
open scoped Matrix.Norms.Operator ContDiff Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ComplexConstantTerm
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ}
theorem dRl_snoc (l : List (SymmetricComplexGL N).g) (Z : (SymmetricComplexGL N).g) (φ : GC N → ℂ) : C.iteratedRightDeriv (l ++ [Z]) φ = C.iteratedRightDeriv l (rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) := by
  induction l with
  | nil => rfl
  | cons a l ih => show rightLieDerivative₂ (SymmetricComplexGL N).toLG a (C.iteratedRightDeriv (l ++ [Z]) φ) = _; rw [ih]; rfl
theorem dRw_snoc (l : List (Sy.ιP N ⊕ Sy.ιK N)) (a) (φ : GC N → ℂ) : dRw (l ++ [a]) φ = dRw l (rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ a) φ) := by
  induction l with
  | nil => rfl
  | cons b l ih => show rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ b) (dRw (l ++ [a]) φ) = _; rw [ih]; rfl
theorem smooth_iteratedRightDeriv {φ : GC N → ℂ} (h : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (l : List (SymmetricComplexGL N).g) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (C.iteratedRightDeriv l φ) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih.smooth_rightLieDerivative _
theorem dRl_lin {T : Type} [Fintype T] (c : T → ℂ) {f : T → GC N → ℂ} (hf : ∀ t, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (f t)) (l : List (SymmetricComplexGL N).g) :
    C.iteratedRightDeriv l (fun y => ∑ t, c t * f t y) = fun x => ∑ t, c t * C.iteratedRightDeriv l (f t) x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    show rightLieDerivative₂ (SymmetricComplexGL N).toLG a (C.iteratedRightDeriv l _) x = ∑ t, c t * rightLieDerivative₂ (SymmetricComplexGL N).toLG a (C.iteratedRightDeriv l (f t)) x
    rw [ih]
    exact (HasDerivAt.fun_sum fun t _ => ((smooth_iteratedRightDeriv (hf t) l).hR a x).const_mul (c t)).deriv
theorem iteratedRightDeriv_mul_add (a : ℂ) {f g : GC N → ℂ} (hf : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) (hg : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG g) (l : List (SymmetricComplexGL N).g) :
    C.iteratedRightDeriv l (fun y => a * f y + g y) = fun x => a * C.iteratedRightDeriv l f x + C.iteratedRightDeriv l g x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    funext x
    show rightLieDerivative₂ (SymmetricComplexGL N).toLG b (C.iteratedRightDeriv l _) x = a * rightLieDerivative₂ (SymmetricComplexGL N).toLG b (C.iteratedRightDeriv l f) x + rightLieDerivative₂ (SymmetricComplexGL N).toLG b (C.iteratedRightDeriv l g) x
    rw [ih]
    exact ((((smooth_iteratedRightDeriv hf l).hR b x).const_mul a).add ((smooth_iteratedRightDeriv hg l).hR b x)).deriv
theorem ball_closed (R : ℝ) : IsClosed {y : GC N | memExpEntryBall R y} := by
  have : {y : GC N | memExpEntryBall R y} = ⋂ a, ⋂ b, ({y : GC N | ‖y.val a b‖ ≤ Real.exp R} ∩ {y : GC N | ‖(y⁻¹ : GC N).val a b‖ ≤ Real.exp R}) := by
    ext y; simp [memExpEntryBall]
  rw [this]
  refine isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_
  · have cv : Continuous fun y : GC N => y.val := Units.continuous_val
    exact isClosed_le (cv.matrix_elem a b).norm continuous_const
  · have ci : Continuous fun y : GC N => (y⁻¹ : GC N).val := Units.continuous_coe_inv
    exact isClosed_le (ci.matrix_elem a b).norm continuous_const
theorem memExpEntryBall_of_rightDeriv_ne_zero {φ : GC N → ℂ} {R : ℝ} (h : ∀ y, φ y ≠ 0 → memExpEntryBall R y) (Z : (SymmetricComplexGL N).g) (y : GC N)
    (hy : rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ y ≠ 0) : memExpEntryBall R y := by
  by_contra hb
  refine hy (dR_eq_zero_of_eventually_eq_zero ?_ Z)
  filter_upwards [(ball_closed R).isOpen_compl.mem_nhds hb] with z hz
  by_contra hne
  exact hz (h z hne)
def IsUnitLeviDirectionList (I : Finset ℕ) (l : List (SymmetricComplexGL N).g) : Prop := ∀ Z ∈ l, inM I Z.1 ∧ ∀ a b, ‖Z.1 a b‖ ≤ 1
theorem snoc_of {l : List (SymmetricComplexGL N).g} (h : l ≠ []) : ∃ l' Z, l = l' ++ [Z] := ⟨_, _, (List.dropLast_append_getLast h).symm⟩
theorem bd_T {I : Finset ℕ} {C0 : ℝ} (h0 : 0 ≤ C0) (hc : ∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → (∀ a b, ‖Z.1 a b‖ ≤ 1) →
    ∃ c, |c| ≤ C0 ∧ ∀ t, ch I ((SymmetricComplexGL N).ex Z t) = Real.exp (c * t)) {R : ℝ} (n : ℕ) : ∀ l : List (SymmetricComplexGL N).g, l.length = n → IsUnitLeviDirectionList I l →
    ∀ φ : GC N → ℂ, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ → HasCompactSupport φ → (∀ y, φ y ≠ 0 → memExpEntryBall R y) → ∀ b : ℝ,
    (∀ l' : List (SymmetricComplexGL N).g, l'.length ≤ n → IsUnitLeviDirectionList I l' → ∀ x, ‖C.iteratedRightDeriv l' φ x‖ ≤ b) → ∀ m : GC N, inM I m.val →
    ‖C.iteratedRightDeriv l (cT I φ) m‖ ≤ (1 + C0) ^ n * (b * (volume : Measure (Pn N I → ℂ)).real (Metric.closedBall 0 (N * (Real.exp R * Real.exp R)))) := by
  induction n with
  | zero =>
    intro l hl _ φ hs hcs h1 b hb m hm
    obtain rfl := List.length_eq_zero_iff.1 hl
    have := T_le hs hcs hm h1 (hb [] (by simp) (by simp [IsUnitLeviDirectionList]))
    simp only [pow_zero, one_mul]
    exact this
  | succ n ih =>
    intro l hl hU φ hs hcs h1 b hb m hm
    obtain ⟨l', Z, rfl⟩ := snoc_of (l := l) (by rintro rfl; simp at hl)
    have len : l'.length = n := by simpa using hl
    have U' : IsUnitLeviDirectionList I l' := fun W hW => hU W (by simp [hW])
    obtain ⟨hZ, hZu⟩ := hU Z (by simp)
    obtain ⟨c, c0, hch⟩ := hc Z hZ hZu
    have e : rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (cT I φ) = fun x => -(c : ℂ) * cT I φ x + cT I (rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) x :=
      funext fun x => dR_cT hs hcs x hZ hch
    rw [dRl_snoc, e, iteratedRightDeriv_mul_add _ (smooth_cT hs hcs I) (smooth_cT (hs.smooth_rightLieDerivative Z) (cs_R hcs Z) I)]
    have a1 := ih l' len U' φ hs hcs h1 b (fun l'' h'' => hb l'' (by omega)) m hm
    have a2 := ih l' len U' _ (hs.smooth_rightLieDerivative Z) (cs_R hcs Z) (memExpEntryBall_of_rightDeriv_ne_zero h1 Z) b (fun l'' h'' hU'' x => by
      rw [← dRl_snoc]
      refine hb _ (by simpa using h'') (fun W hW => ?_) x
      rcases List.mem_append.1 hW with h | h
      · exact hU'' W h
      · obtain rfl := List.mem_singleton.1 h; exact ⟨hZ, hZu⟩) m hm
    set V := (1 + C0) ^ n * (b * (volume : Measure (Pn N I → ℂ)).real (Metric.closedBall 0 (N * (Real.exp R * Real.exp R))))
    have V0 : 0 ≤ V := (norm_nonneg _).trans a1
    calc _ ≤ ‖-(c : ℂ) * C.iteratedRightDeriv l' (cT I φ) m‖ + ‖C.iteratedRightDeriv l' (cT I (rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ)) m‖ := norm_add_le _ _
      _ ≤ C0 * V + V := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul c0 a1 (norm_nonneg _) h0) a2
      _ = _ := by simp only [V]; ring
theorem coef : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ Z : (SymmetricComplexGL N).g, (∀ a b, ‖Z.1 a b‖ ≤ 1) →
    ∃ c : Sy.ιP N ⊕ Sy.ιK N → ℝ, (∀ a, |c a| ≤ κ) ∧ Z.1 = ∑ a, c a • (bZ a).1 := by
  let Λ : (Sy.ιP N ⊕ Sy.ιK N → ℝ) →ₗ[ℝ] Mx N := Fintype.linearCombination ℝ fun a => (bZ a).1
  have sur : LinearMap.range Λ = ⊤ := LinearMap.range_eq_top.2 fun Z => by
    obtain ⟨y, x, e⟩ := (SymmetricComplexGL N).span Z (by exact Submodule.mem_top)
    refine ⟨Sum.elim y x, ?_⟩
    rw [e, Fintype.linearCombination_apply, Fintype.sum_sum_type]
    rfl
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective Λ sur
  have : ProperSpace (Mx N) := FiniteDimensional.proper ℝ _
  obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : Mx N) N).exists_bound_of_continuousOn (f := S)
    S.continuous_of_finiteDimensional.continuousOn
  refine ⟨|E|, abs_nonneg _, fun Z hu => ⟨S Z.1, fun a => ?_, ?_⟩⟩
  · have h1 : ‖S Z.1 a‖ ≤ ‖S Z.1‖ := norm_le_pi_norm _ a
    have h2 := hE Z.1 (by simpa using norm_unit hu)
    exact (Real.norm_eq_abs _ ▸ h1).trans (h2.trans (le_abs_self _))
  · have := LinearMap.congr_fun hS Z.1
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply] at this
    exact this.symm
theorem rightDeriv_eq_sum_basis {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (c : Sy.ιP N ⊕ Sy.ιK N → ℝ) {Z : (SymmetricComplexGL N).g} (hZ : Z.1 = ∑ a, c a • (bZ a).1) :
    rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ = fun x => ∑ a, (c a : ℂ) * rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ a) φ x := by
  funext x
  obtain ⟨T, -, -, h⟩ := hs.exT x
  rw [h, hZ, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h (bZ a), mul_smul_comm, map_smul, Complex.real_smul]
theorem bd_word {κ : ℝ} (hκ : 0 ≤ κ) (hco : ∀ Z : (SymmetricComplexGL N).g, (∀ a b, ‖Z.1 a b‖ ≤ 1) →
    ∃ c : Sy.ιP N ⊕ Sy.ιK N → ℝ, (∀ a, |c a| ≤ κ) ∧ Z.1 = ∑ a, c a • (bZ a).1) (n : ℕ) :
    ∀ l : List (SymmetricComplexGL N).g, l.length = n → (∀ Z ∈ l, ∀ a b, ‖Z.1 a b‖ ≤ 1) → ∀ φ : GC N → ℂ, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ → ∀ b : ℝ,
    (∀ w : List (Sy.ιP N ⊕ Sy.ιK N), w.length ≤ n → ∀ x, ‖dRw w φ x‖ ≤ b) → ∀ x,
    ‖C.iteratedRightDeriv l φ x‖ ≤ (Fintype.card (Sy.ιP N ⊕ Sy.ιK N) * κ) ^ n * b := by
  induction n with
  | zero =>
    intro l hl _ φ hs b hb x
    obtain rfl := List.length_eq_zero_iff.1 hl
    have := hb [] (by simp) x
    simp only [pow_zero, one_mul]
    exact this
  | succ n ih =>
    intro l hl hU φ hs b hb x
    obtain ⟨l', Z, rfl⟩ := snoc_of (l := l) (by rintro rfl; simp at hl)
    have len : l'.length = n := by simpa using hl
    obtain ⟨c, hc, e⟩ := hco Z (hU Z (by simp))
    rw [dRl_snoc, rightDeriv_eq_sum_basis hs c e, dRl_lin _ (fun a => hs.smooth_rightLieDerivative (bZ a))]
    set D : ℝ := (Fintype.card (Sy.ιP N ⊕ Sy.ιK N) * κ) ^ n * b
    have t : ∀ a ∈ Finset.univ, ‖(c a : ℂ) * C.iteratedRightDeriv l' (rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ a) φ) x‖ ≤ κ * D := fun a _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hc a) (ih l' len (fun W hW => hU W (by simp [hW])) _ (hs.smooth_rightLieDerivative _) b (fun w hw y => ?_) x)
        (norm_nonneg _) hκ
      rw [← dRw_snoc]
      exact hb _ (by simpa using hw) y
    refine (norm_sum_le _ _).trans ((by simpa using Finset.sum_le_card_nsmul _ _ _ t :
      _ ≤ (Fintype.card (Sy.ιP N ⊕ Sy.ιK N) : ℝ) * (κ * D)).trans (le_of_eq ?_))
    simp only [D]; ring
end ComplexConstantTerm
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology Module
open scoped Matrix.Norms.Operator ContDiff Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ComplexConstantTerm
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem kernelTrace_eq_sum (k : GC N → CochainMatrix N δ) (x : GC N) : fk w k x = ∑ p : CochainIndex N δ × CochainIndex N δ, (sI w : CochainMatrix N δ) p.2 p.1 * k x p.1 p.2 := by
  rw [fk, Fintype.sum_prod_type_right]
  simp only [trace, diag, mul_apply]
theorem kernelTrace_conj_invariant {k : GC N → CochainMatrix N δ} (hk : Ker w k) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (x : GC N) : fk w k (g⁻¹ * x * g) = fk w k x := by
  have e : kA w g * (sI w * kA w g⁻¹) = sI w := by
    rw [← mul_assoc, ChainKernelIdentities.kA_mul_sI_comm w hg, mul_assoc, ChainKernelIdentities.kA_mul_kA_inv w hg, mul_one]
  have a : sI w * (kA w g⁻¹ * k x * kA w g) = (sI w * kA w g⁻¹ * k x) * kA w g := by simp only [mul_assoc]
  rw [fk, mul_assoc g⁻¹, hk.eqL _ ((SymmetricComplexGL N).K.inv_mem hg), hk.eqR g hg, ← mul_assoc (kA w g⁻¹), a, trace_mul_comm, ← mul_assoc, e]
  rfl
def fJ (k : GC N → CochainMatrix N δ) (y : GC N) : ℂ := fk w k (AntidiagonalPermGL N * y)
theorem fJ_twisted_conj_invariant {k : GC N → CochainMatrix N δ} (hk : Ker w k) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (y : GC N) :
    fJ w k ((thJ g)⁻¹ * y * g) = fJ w k y := by
  rw [fJ, ChainKernelIdentities.J_conj hg, kernelTrace_conj_invariant w hk hg]; rfl
theorem smooth_fJ {k : GC N → CochainMatrix N δ} (hk : Ker w k) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (fJ w k) := by
  have : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (fk w k) := by
    have e : fk w k = fun x => ∑ p : CochainIndex N δ × CochainIndex N δ, (sI w : CochainMatrix N δ) p.2 p.1 * k x p.1 p.2 := funext (kernelTrace_eq_sum w k)
    rw [e]
    exact IsLocallySmoothRestriction.sum _ fun p => (smooth_const_lieGroup _).mul (ChainKernelIdentities.smE hk.sm p.1 p.2)
  exact this.shL _
theorem hasCompactSupport_fJ {k : GC N → CochainMatrix N δ} (hk : Ker w k) : HasCompactSupport (fJ w k) :=
  (hk.cs.comp_left (g := fun M : CochainMatrix N δ => (sI w * M).trace) (by simp)).comp_homeomorph (Homeomorph.mulLeft (AntidiagonalPermGL N))
theorem ballR_of_fJ_ne_zero {k : GC N → CochainMatrix N δ} {R : ℝ} (hb : ∀ y, k y ≠ 0 → memExpEntryBall R y) (y : GC N) (h : fJ w k y ≠ 0) : memExpEntryBall R y := by
  refine ChainKernelIdentities.ball_J (hb _ fun h0 => h ?_)
  simp [fJ, fk, h0]
theorem norm_dRw_fJ_le {k : GC N → CochainMatrix N δ} (hk : Ker w k) {r : ℕ} {l : List (Sy.ιP N ⊕ Sy.ιK N)} (hl : l.length ≤ r) (x : GC N) :
    ‖dRw l (fJ w k) x‖ ≤ (∑ p : CochainIndex N δ × CochainIndex N δ, ‖(sI w : CochainMatrix N δ) p.2 p.1‖) * CnK r k := by
  have e : fJ w k = fun y => ∑ p : CochainIndex N δ × CochainIndex N δ, (sI w : CochainMatrix N δ) p.2 p.1 * k (AntidiagonalPermGL N * y) p.1 p.2 := funext fun y => kernelTrace_eq_sum w k _
  rw [e, ChainKernelIdentities.dRw_lin (fun p : CochainIndex N δ × CochainIndex N δ => (sI w : CochainMatrix N δ) p.2 p.1) (f := fun p y => k y p.1 p.2) (fun p => ChainKernelIdentities.smE hk.sm p.1 p.2), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (ChainKernelIdentities.norm_wordRightDeriv_le_derivativeSupNorm (ChainKernelIdentities.smE hk.sm p.1 p.2) (hk.cs.comp_left (g := fun m : CochainMatrix N δ => m p.1 p.2) rfl) hl _).trans (ChainKernelIdentities.derivativeSupNorm_entry_le r k p.1 p.2)
theorem constantTerm_twistedConj_invariant {φ : GC N → ℂ} {I : Finset ℕ} (hφ : ∀ g ∈ (SymmetricComplexGL N).K, ∀ y, φ ((thJ g)⁻¹ * y * g) = φ y) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K)
    (hm : inM I g.val) (y : GC N) : cT I φ ((thJ g)⁻¹ * y * g) = cT I φ y := by
  rw [constantTerm_eq_integral, constantTerm_eq_integral, T_sh hm, ch_eq_one_of_mem_K I hg hm, inv_one, one_smul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show φ ((thJ g)⁻¹ * y * nG I u * g) = φ (y * nG I u)
  rw [mul_assoc (thJ g)⁻¹, hφ g hg]
theorem vol_eq (I : Finset ℕ) {ρ : ℝ} (h : 0 ≤ ρ) : (volume : Measure (Pn N I → ℂ)).real (Metric.closedBall 0 ρ) =
    ρ ^ finrank ℝ (Pn N I → ℂ) * (volume : Measure (Pn N I → ℂ)).real (Metric.closedBall 0 1) := by
  rw [measureReal_def, Measure.addHaar_closedBall' _ _ h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl
theorem fin_le {Q q P C1 X B R dd v1 A : ℝ} (hq : q ≤ Q) (hA : A = Q * P * C1 * X * v1) (hR : 1 ≤ R) (hd : 0 ≤ dd) (hA0 : 0 ≤ A)
    (hB : 0 ≤ B) (hv : 0 ≤ v1) (hX : 0 ≤ X) (hP : 0 ≤ P) (hC : 0 ≤ C1) :
    q * (P * (C1 * B) * (X * Real.exp (2 * dd * R) * v1)) ≤ (1 + 2 * dd + A) * Real.exp ((1 + 2 * dd + A) * R) * B := by
  have X0 : 0 ≤ Real.exp (2 * dd * R) := (Real.exp_pos _).le
  have e3 : Real.exp (2 * dd * R) ≤ Real.exp ((1 + 2 * dd + A) * R) := Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ Q * (P * (C1 * B) * (X * Real.exp (2 * dd * R) * v1)) := by gcongr
    _ = A * Real.exp (2 * dd * R) * B := by rw [hA]; ring
    _ ≤ (1 + 2 * dd + A) * Real.exp ((1 + 2 * dd + A) * R) * B := by
      gcongr
      linarith
end ComplexConstantTerm
namespace C
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas ComplexConstantTerm
theorem ct0 : ∀ N, ConstantTermIsLevelData (N := N) := by
  intro N δ _ _ w I hI r
  obtain ⟨C0, h0, hc⟩ := exists_ch_ex_eq_exp (N := N) I
  obtain ⟨κ, hκ, hco⟩ := coef (N := N)
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℝ (Pn N I → ℂ) := ⟨_, rfl⟩
  obtain ⟨v1, hv⟩ : ∃ v1, v1 = (volume : Measure (Pn N I → ℂ)).real (Metric.closedBall 0 1) := ⟨_, rfl⟩
  have v0 : 0 ≤ v1 := hv ▸ measureReal_nonneg
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = ∑ p : CochainIndex N δ × CochainIndex N δ, ‖(sI w : CochainMatrix N δ) p.2 p.1‖ := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := hC1 ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨ck, hck⟩ : ∃ ck : ℝ, ck = Fintype.card (Sy.ιP N ⊕ Sy.ιK N) * κ := ⟨_, rfl⟩
  have ck0 : 0 ≤ ck := by rw [hck]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + ck) ^ r := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 + C0) ^ r := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = Q * P * C1 * (N : ℝ) ^ d * v1 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have dd0 : (0 : ℝ) ≤ d := by positivity
  refine ⟨1 + 2 * d + A, fun R B k hR hk hb hB => ?_⟩
  have Ker' := hk.1
  have hs := smooth_fJ w Ker'
  have hcs := hasCompactSupport_fJ w Ker'
  have B0 : 0 ≤ B := (ChainKernelIdentities.kernelDerivativeSupNorm_nonneg r k).trans hB
  have hf : (fun y => fk w k (AntidiagonalPermGL N * y)) = fJ w k := rfl
  rw [hf]
  have word : ∀ l : List (SymmetricComplexGL N).g, l.length ≤ r → (∀ Z ∈ l, ∀ a b, ‖Z.1 a b‖ ≤ 1) → ∀ x, ‖iteratedRightDeriv l (fJ w k) x‖ ≤ P * (C1 * B) := fun l hl hu x => by
    have := bd_word hκ hco l.length l rfl hu _ hs (C1 * B) (fun v hv x => by
      have := norm_dRw_fJ_le w Ker' (hv.trans hl) x
      rw [← hC1] at this
      exact this.trans (mul_le_mul_of_nonneg_left hB C10)) x
    rw [← hck] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hP]
    exact (pow_le_pow_left₀ ck0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hl)
  refine ⟨fun x _ => ?_, fun l hl hU x hx => ?_, fun y hy h => ?_, fun g hg hgm y _ => ?_⟩
  · obtain ⟨F, h1, h2⟩ := smooth_cT hs hcs I x
    exact ⟨F, h1, h2.mono fun y h _ => h⟩
  · have b1 := bd_T h0 hc l.length l rfl hU _ hs hcs (ballR_of_fJ_ne_zero w hb) (P * (C1 * B))
      (fun l' hl' hU' x => word l' (hl'.trans hl) (fun Z hZ => (hU' Z hZ).2) x) x hx
    refine b1.trans ?_
    have e1 : (1 + C0) ^ l.length ≤ Q := hQ ▸ pow_le_pow_right₀ (by linarith) hl
    rw [vol_eq I (by positivity), ← hd, ← hv]
    have e2 : ((N : ℝ) * (Real.exp R * Real.exp R)) ^ d = (N : ℝ) ^ d * Real.exp (2 * d * R) := by
      rw [mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2; ring
    rw [e2]
    exact fin_le e1 hA hR dd0 A0 B0 v0 (by positivity) P0 C10
  · refine ChainKernelIdentities.ball_mono ?_ (T_supp hy (ballR_of_fJ_ne_zero w hb) h)
    nlinarith
  · exact constantTerm_twistedConj_invariant (fun g hg y => fJ_twisted_conj_invariant w Ker' hg y) hg hgm y
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology Module
open scoped Matrix.Norms.Operator ContDiff Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ComplexConstantTerm
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ}
theorem det_unip {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : V →ₗ[ℝ] V} (h : IsNilpotent n) :
    LinearMap.det (LinearMap.id + n) = 1 := by
  have h' : IsNilpotent (-n : Module.End ℝ V) := h.neg
  have e := LinearMap.eval_charpoly (-n : Module.End ℝ V) 1
  rw [IsNilpotent.charpoly_eq_X_pow_finrank h'] at e
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one, sub_neg_eq_add] at e
  exact e.symm
theorem blockIndex_lt_of_subset {I I' : Finset ℕ} (hI : I ⊆ I') {a b : Fin N} (h : bk I a < bk I b) : bk I' a < bk I' b := by
  have ab : a ≤ b := by
    by_contra c
    have := blockIndex_mono I (not_le.1 c).le
    omega
  obtain ⟨i, hi, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_filter, not_and, not_le] at hi hn
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨i, ?_, ?_⟩)
  · intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans (by exact_mod_cast ab)⟩
  · simp only [Finset.mem_filter]; exact ⟨hI hi.1, hi.2⟩
  · simp only [Finset.mem_filter, not_and, not_le]; exact fun _ => hn hi.1
theorem blockIndex_le_of_lt {I I' : Finset ℕ} {a b : Fin N} (h : bk I' a < bk I' b) : bk I a ≤ bk I b := by
  refine blockIndex_mono I ?_
  by_contra c
  have := blockIndex_mono I' (not_le.1 c).le
  omega
def eP {I I' : Finset ℕ} (hI : I ⊆ I') : Pn N I' ≃ C.RelativeUnipotentIndex N I I' ⊕ Pn N I where
  toFun p := if h : bk I p.1.1 = bk I p.1.2 then .inl ⟨p.1, h, p.2⟩ else .inr ⟨p.1, lt_of_le_of_ne (blockIndex_le_of_lt p.2) h⟩
  invFun q := match q with
    | .inl q => ⟨q.1, q.2.2⟩
    | .inr q => ⟨q.1, blockIndex_lt_of_subset hI q.2⟩
  left_inv p := by
    by_cases h : bk I p.1.1 = bk I p.1.2 <;> simp [h]
  right_inv q := by
    rcases q with q | q
    · simp [q.2.1]
    · have : bk I q.1.1 ≠ bk I q.1.2 := (show bk I q.1.1 < bk I q.1.2 from q.2).ne
      simp [this]
def UnipotentCoordSplitEquiv {I I' : Finset ℕ} (hI : I ⊆ I') : ((C.RelativeUnipotentIndex N I I' → ℂ) × (Pn N I → ℂ)) ≃ᵐ (Pn N I' → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : C.RelativeUnipotentIndex N I I' ⊕ Pn N I => ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Pn N I' => ℂ) (eP hI).symm)
theorem Ps_mp {I I' : Finset ℕ} (hI : I ⊆ I') : MeasurePreserving (UnipotentCoordSplitEquiv (N := N) hI) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Pn N I' => ℂ) (eP hI).symm).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : C.RelativeUnipotentIndex N I I' ⊕ Pn N I => ℂ))
theorem Ps_apply {I I' : Finset ℕ} (hI : I ⊆ I') (q : (C.RelativeUnipotentIndex N I I' → ℂ) × (Pn N I → ℂ)) (p : Pn N I') :
    UnipotentCoordSplitEquiv hI q p = Sum.elim q.1 q.2 (eP hI p) := by
  have : ∀ x : C.RelativeUnipotentIndex N I I' ⊕ Pn N I, UnipotentCoordSplitEquiv hI q ((eP hI).symm x) = Sum.elim q.1 q.2 x := fun x => by
    show Equiv.piCongrLeft (fun _ : Pn N I' => ℂ) (eP hI).symm _ _ = _
    rw [Equiv.piCongrLeft_apply_apply]
    cases x <;> rfl
  simpa using this (eP hI p)
def StrictRelativeUnipotentPart (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) : Mx N :=
  of fun a b => if h : bk I a = bk I b ∧ bk I' a < bk I' b then v ⟨(a, b), h⟩ else 0
theorem relativeUnipotent_eq_one_add (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) : C.nV I I' v = 1 + StrictRelativeUnipotentPart I I' v := rfl
theorem Bm_Ps_eq_Bv_add_Bm {I I' : Finset ℕ} (hI : I ⊆ I') (v : C.RelativeUnipotentIndex N I I' → ℂ) (u : Pn N I → ℂ) :
    StrictBlockUpperMatrix I' (UnipotentCoordSplitEquiv hI (v, u)) = StrictRelativeUnipotentPart I I' v + StrictBlockUpperMatrix I u := by
  ext a b
  by_cases c2 : bk I' a < bk I' b
  · by_cases c1 : bk I a = bk I b
    · have e : eP hI ⟨(a, b), c2⟩ = .inl ⟨(a, b), c1, c2⟩ := dif_pos c1
      simp [StrictBlockUpperMatrix, StrictRelativeUnipotentPart, c2, c1, Ps_apply, e]
    · have l : bk I a < bk I b := lt_of_le_of_ne (blockIndex_le_of_lt c2) c1
      have e : eP hI ⟨(a, b), c2⟩ = .inr ⟨(a, b), l⟩ := dif_neg c1
      simp [StrictBlockUpperMatrix, StrictRelativeUnipotentPart, c2, c1, l, Ps_apply, e]
  · have n : ¬ bk I a < bk I b := fun h => c2 (blockIndex_lt_of_subset hI h)
    simp [StrictBlockUpperMatrix, StrictRelativeUnipotentPart, c2, n]
theorem SU_Bv_holds (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) : SU I' (StrictRelativeUnipotentPart I I' v) := fun a b h => by simp [StrictRelativeUnipotentPart, h]
theorem strictRelativeUnipotentPart_mem_levi (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) : inM I (StrictRelativeUnipotentPart I I' v) := fun a b h => by simp [StrictRelativeUnipotentPart, h]
theorem blockIndex_add_le_of_pow_ne_zero (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) (k : ℕ) (a b : Fin N) (h : (StrictRelativeUnipotentPart I I' v ^ k) a b ≠ 0) :
    bk I' a + k ≤ bk I' b := by
  induction k generalizing b with
  | zero =>
    have : a = b := by
      by_contra c
      exact h (by simp [Matrix.one_apply_ne c])
    simp [this]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih c (left_ne_zero_of_mul hc)
    have h2 : bk I' c < bk I' b := by
      by_contra n
      exact right_ne_zero_of_mul hc (SU_Bv_holds I I' v c b n)
    omega
theorem strictRelativeUnipotentPart_pow_eq_zero (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) : StrictRelativeUnipotentPart I I' v ^ (I'.card + 1) = 0 := by
  ext a b
  by_contra h
  have := blockIndex_add_le_of_pow_ne_zero I I' v _ a b h
  have : bk I' b ≤ I'.card := Finset.card_filter_le _ _
  omega
theorem Lm_pow {I : Finset ℕ} {A : Mx N} (hA : inQ I A) (k : ℕ) : (Lm I A 1 : Module.End ℝ (Pn N I → ℂ)) ^ k = Lm I (A ^ k) 1 := by
  have q : ∀ k, inQ I (A ^ k) := fun k => by
    induction k with
    | zero => simpa using one_mem_blockParabolic I
    | succ k ih => rw [pow_succ]; exact mul_mem_blockParabolic ih hA
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact (Lm_one I).symm
  | succ k ih =>
    rw [pow_succ', ih, pow_succ', Module.End.mul_eq_comp, Lm_comp (q k) (one_mem_blockParabolic I), mul_one]
theorem Lm_zero (I : Finset ℕ) : Lm I (0 : Mx N) 1 = 0 := by
  refine LinearMap.ext fun u => ?_
  show co I (0 * StrictBlockUpperMatrix I u * 1) = 0
  simp only [Matrix.zero_mul]
  rfl
theorem det_leftMul_relativeUnipotent (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) : LinearMap.det (Lm I (C.nV I I' v) 1) = 1 := by
  have e : Lm I (C.nV I I' v) 1 = LinearMap.id + Lm I (StrictRelativeUnipotentPart I I' v) 1 := by
    refine LinearMap.ext fun u => ?_
    show co I ((1 + StrictRelativeUnipotentPart I I' v) * StrictBlockUpperMatrix I u * 1) = u + co I (StrictRelativeUnipotentPart I I' v * StrictBlockUpperMatrix I u * 1)
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
    show co I (StrictBlockUpperMatrix I u) + co I (StrictRelativeUnipotentPart I I' v * StrictBlockUpperMatrix I u * 1) = _
    rw [coord_strictBlockUpperMatrix]
  rw [e]
  refine det_unip ⟨I'.card + 1, ?_⟩
  rw [Lm_pow (mem_blockParabolic_of_mem_blockLevi (strictRelativeUnipotentPart_mem_levi I I' v)), strictRelativeUnipotentPart_pow_eq_zero, Lm_zero]
theorem relativeUnipotent_mem_parabolic (I I' : Finset ℕ) (v : C.RelativeUnipotentIndex N I I' → ℂ) : inQ I (C.nV I I' v) := fun a b c => by
  rw [relativeUnipotent_eq_one_add, Matrix.add_apply, one_mem_blockParabolic I a b c, mem_blockParabolic_of_mem_blockLevi (strictRelativeUnipotentPart_mem_levi I I' v) a b c, add_zero]
theorem nV_mul_nU {I I' : Finset ℕ} (hI : I ⊆ I') (v : C.RelativeUnipotentIndex N I I' → ℂ) (u : Pn N I → ℂ) :
    C.nV I I' v * nU I u = nU I' (UnipotentCoordSplitEquiv hI (v, Lm I (C.nV I I' v) 1 u)) := by
  rw [radicalUnipotent_eq_one_add, radicalUnipotent_eq_one_add, Bm_Ps_eq_Bv_add_Bm, Bm_Lm_eq_mul_mul (relativeUnipotent_mem_parabolic I I' v) (one_mem_blockParabolic I), Matrix.mul_add, Matrix.mul_one, Matrix.mul_one, relativeUnipotent_eq_one_add, add_assoc]
theorem nV_eq_nG_val {I I' : Finset ℕ} (hI : I ⊆ I') (v : C.RelativeUnipotentIndex N I I' → ℂ) : C.nV I I' v = (nG I' (UnipotentCoordSplitEquiv hI (v, 0))).val := by
  rw [radicalElement_val₂, radicalUnipotent_eq_one_add, Bm_Ps_eq_Bv_add_Bm, relativeUnipotent_eq_one_add]
  have : StrictBlockUpperMatrix I (0 : Pn N I → ℂ) = 0 := by ext a b; simp [StrictBlockUpperMatrix]
  rw [this, add_zero]
theorem cmp_gen {I I' : Finset ℕ} (hI : I ⊆ I') {f : GC N → ℂ} (h1 : Continuous f) (h2 : HasCompactSupport f) (m : GC N) :
    cT I' f m = C.complexRelativeConstantTerm I I' (cT I f) m := by
  have hG : Integrable fun w : Pn N I' → ℂ => f (m * nG I' w) := by
    simpa using int_u h1 h2 I' m 1
  have mp := Ps_mp (N := N) hI
  have hi : Integrable (fun x => f (m * nG I' (UnipotentCoordSplitEquiv hI x))) ((volume : Measure (C.RelativeUnipotentIndex N I I' → ℂ)).prod (volume : Measure (Pn N I → ℂ))) :=
    mp.integrable_comp_of_integrable hG
  rw [constantTerm_eq_integral, ← mp.integral_comp' (g := fun w => f (m * nG I' w)), Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have d : LinearMap.det (Lm I (C.nV I I' v) 1) ≠ 0 := by rw [det_leftMul_relativeUnipotent]; exact one_ne_zero
  have e := int_lin (Lm I (C.nV I I' v) 1) d fun u => f (m * nG I' (UnipotentCoordSplitEquiv hI (v, u)))
  rw [det_leftMul_relativeUnipotent, abs_one, inv_one, one_smul] at e
  show ∫ y, f (m * nG I' (UnipotentCoordSplitEquiv hI (v, y))) = fM (cT I f) (m.val * C.nV I I' v)
  rw [← e, fM_eq_of_eq_val (cT I f) (m * nG I' (UnipotentCoordSplitEquiv hI (v, 0))) (by rw [Units.val_mul, ← nV_eq_nG_val hI]), constantTerm_eq_integral]
  refine integral_congr_ae (.of_forall fun u => congrArg f (Units.ext ?_))
  simp only [Units.val_mul, radicalElement_val₂]
  have e2 : nU I' (UnipotentCoordSplitEquiv hI (v, 0)) = C.nV I I' v := (nV_eq_nG_val hI v).symm
  rw [mul_assoc, e2, nV_mul_nU hI]
end ComplexConstantTerm
namespace C
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas ComplexConstantTerm
theorem cmp : ∀ N, ConstantTermsCompose (N := N) := by
  intro N δ _ _ w I I' k hI hk m _
  exact cmp_gen hI (smooth_fJ w hk.1).cont (hasCompactSupport_fJ w hk.1) m
end C
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange
def BdMul : Prop := ∀ (N : ℕ) (I : Finset ℕ) (r : ℕ) (f h : GC N → ℂ) (B1 B2 : ℝ), IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f → IsLocallySmoothRestriction (SymmetricComplexGL N).toLG h → 0 ≤ B1 → 0 ≤ B2 →
  C.HasBoundedLeviDerivs I r f B1 → C.HasBoundedLeviDerivs I r h B2 → C.HasBoundedLeviDerivs I r (fun y => f y * h y) (2 ^ r * (B1 * B2))
def BdStep : Prop := ∀ (N : ℕ) (I : Finset ℕ) (r : ℕ) (L : ℝ), ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ tt : GC N → ℝ, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt →
  (∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m') →
  (∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → (∀ a b, ‖Z.1 a b‖ ≤ 1) → ∃ l : ℝ, |l| ≤ L ∧ HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s)) l 0) →
  TwistedTraceFormula.C.HasBoundedLeviDerivs I r (fun y => ((Real.smoothTransition (tt y) : ℝ) : ℂ)) Cb
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ}
namespace Aj
open ChainKernelIdentities
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def coA (A : Matrix (Fin N) (Fin N) ℂ) (p : CochainIndex N δ × CochainIndex N δ) : ℂ := ∑ a, ∑ b, A a b * co w b a p
theorem tr_lc (A : Matrix (Fin N) (Fin N) ℂ) (h : GC N → CochainMatrix N δ) (y : GC N) :
    (A * psi w h y).trace = ∑ p, coA w A p * h (AntidiagonalPermGL N * y) p.1 p.2 := by
  simp only [Matrix.trace, Matrix.diag_apply, mul_apply, psi_lc, coA, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
theorem smooth_trace_mul_vectorField {h : GC N → CochainMatrix N δ} (hk : SmK h) (A : Matrix (Fin N) (Fin N) ℂ) :
    IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => (A * psi w h y).trace := by
  simp only [tr_lc]
  exact IsLocallySmoothRestriction.sum _ fun p => (smooth_const_lieGroup _).mul ((smE hk p.1 p.2).shL _)
def cB (N : ℕ) {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) : ℝ := ∑ p : CochainIndex N δ × CochainIndex N δ, ∑ a, ∑ b, ‖co w b a p‖
theorem zero_le_cB : 0 ≤ cB N w := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem norm_traceCoeff_le_sum {A : Matrix (Fin N) (Fin N) ℂ} (hA : ∀ a b, ‖A a b‖ ≤ 1) (p : CochainIndex N δ × CochainIndex N δ) :
    ‖coA w A p‖ ≤ ∑ a, ∑ b, ‖co w b a p‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hA a b)
theorem tr_bd {h : GC N → CochainMatrix N δ} (hk : Ker w h) {A : Matrix (Fin N) (Fin N) ℂ} (hA : ∀ a b, ‖A a b‖ ≤ 1) {r : ℕ}
    {l : List (Sy.ιP N ⊕ Sy.ιK N)} (hl : l.length ≤ r) (x : GC N) :
    ‖dRw l (fun y => (A * psi w h y).trace) x‖ ≤ cB N w * CnK r h := by
  simp only [tr_lc]
  rw [dRw_lin (fun p => coA w A p) (f := fun p y => h y p.1 p.2) (fun p => smE hk.sm p.1 p.2), cB, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_traceCoeff_le_sum w hA p)
    ((norm_wordRightDeriv_le_derivativeSupNorm (smE hk.sm p.1 p.2) (hk.cs.comp_left (g := fun m : CochainMatrix N δ => m p.1 p.2) rfl) hl _).trans (derivativeSupNorm_entry_le r h p.1 p.2))
    (norm_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
end Aj
namespace C
open ChainKernelIdentities Aj ComplexConstantTerm
theorem divJ' : ∀ N, C.DivJ' (N := N) := by
  intro N δ _ _ w r
  obtain ⟨κ, hκ, hco⟩ := coef (N := N)
  obtain ⟨ck, hck⟩ : ∃ ck : ℝ, ck = Fintype.card (Sy.ιP N ⊕ Sy.ιK N) * κ := ⟨_, rfl⟩
  have ck0 : 0 ≤ ck := by rw [hck]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (1 + ck) ^ r := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have c0 := zero_le_cB (N := N) w
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + P * cB N w := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [hD]; nlinarith [mul_nonneg P0 c0]
  refine ⟨D, fun R B h hR hk hd hb hB => ⟨psi w h, ⟨fun A x _ => ?_, psi_val w h, fun g hg _ y _ => psi_eqv w hk hg y,
    fun y _ hy => ?_, fun A hA l hl hU x _ => ?_⟩, main_eq w hk hd⟩⟩
  · obtain ⟨F, h1, h2⟩ := smooth_trace_mul_vectorField w hk.sm A x
    exact ⟨F, h1, h2.mono fun y h _ => h⟩
  · exact ball_mono (by nlinarith) (ball_J (hb _ (psi_ne w hy)))
  · have B0 : 0 ≤ B := (kernelDerivativeSupNorm_nonneg r h).trans hB
    have b1 := bd_word hκ hco l.length l rfl (fun Z hZ => (hU Z hZ).2) _ (smooth_trace_mul_vectorField w hk.sm A) (cB N w * B) (fun v hv x =>
      (tr_bd w hk hA (hv.trans hl) x).trans (mul_le_mul_of_nonneg_left hB c0)) x
    rw [← hck] at b1
    have e1 : ck ^ l.length ≤ P := by
      rw [hP]
      exact (pow_le_pow_left₀ ck0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hl)
    have e2 : 1 ≤ Real.exp (D * R) := Real.one_le_exp (by nlinarith)
    have e3 : P * (cB N w * B) ≤ D * B := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) B0
    refine b1.trans ((mul_le_mul_of_nonneg_right e1 (by positivity)).trans (e3.trans ?_))
    have : D * B * 1 ≤ D * B * Real.exp (D * R) := mul_le_mul_of_nonneg_left e2 (by positivity)
    nlinarith
end C
end TwistedTraceFormula
end
end
