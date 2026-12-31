import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Convergence
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.IwasawaForm
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.ArchimedeanIntegral
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem fd_bd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) (m : ℕ) : ∀ (φ : E → ℂ) (a : E) (B : ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ τ : ℝ, 0 ≤ τ → τ ≤ m → ‖iteratedFDeriv ℝ m φ (a + τ • u)‖ ≤ B) →
    ‖(fwdDiff u)^[m] φ a‖ ≤ B * ‖u‖ ^ m := by
  induction m with
  | zero => intro φ a B _ h; simpa using h 0 le_rfl (by simp)
  | succ m ih =>
    intro φ a B hφ h
    have c1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => φ (x + u) := hφ.comp (contDiff_id.add contDiff_const)
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    refine ih _ a _ (c1.sub hφ) fun τ t0 t1 => ?_
    have e : iteratedFDeriv ℝ m (fwdDiff u φ) (a + τ • u) =
        iteratedFDeriv ℝ m φ (a + τ • u + u) - iteratedFDeriv ℝ m φ (a + τ • u) := by
      rw [← iteratedFDeriv_comp_add_right (a := u) (x := a + τ • u), ← iteratedFDeriv_sub_apply (c1.contDiffAt.of_le (by exact_mod_cast le_top))
        (hφ.contDiffAt.of_le (by exact_mod_cast le_top))]
      rfl
    rw [e]
    have d : Differentiable ℝ (iteratedFDeriv ℝ m φ) := hφ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)
    have := (convex_segment (a + τ • u) (a + τ • u + u)).norm_image_sub_le_of_norm_fderiv_le (C := B) (fun x _ => d x)
      (fun x hx => by
        rw [segment_eq_image'] at hx
        obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hx
        rw [norm_fderiv_iteratedFDeriv]
        have := h (τ + s) (by linarith) (by push_cast; linarith)
        convert this using 3
        simp [add_smul, add_assoc]) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    simpa using this
structure Nil (c : ℝ) (Λ : AdelicRowVector K ι → AdelicRowVector K ι) : Prop where
  cont : Continuous Λ
  sq : ∀ (x : AdeleRingProduct K) p, Λ (p - x • Λ p) = Λ p
  nrm : ∀ p, ‖inf (Λ p)‖ ≤ c * ‖inf p‖
  lev : ∀ L p, Lev L p → Lev L (Λ p)
def DD (Λ : AdelicRowVector K ι → AdelicRowVector K ι) (x : AdeleRingProduct K) (Ψ : AdelicRowVector K ι → ℂ) (p : AdelicRowVector K ι) : ℂ := Ψ (p - x • Λ p) - Ψ p
theorem finiteDifference_eq {c Λ} (h : Nil (K := K) (ι := ι) c Λ) (ξ : ArchimedeanCompletionProduct K) (Φ : AdelicRowVector K ι → ℂ) (p : AdelicRowVector K ι) (k : ℕ) : ∀ q, Λ q = Λ p → RankinSelbergTheory.fin q = RankinSelbergTheory.fin p →
    (DD Λ (ξ, 0))^[k] Φ q = (fwdDiff (-(ξ • inf (Λ p))))^[k] (fun a => Φ (jn a (RankinSelbergTheory.fin p))) (inf q) := by
  induction k with
  | zero => intro q _ e; simp only [Function.iterate_zero, id, ← e]; rfl
  | succ k ih =>
    intro q e1 e2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', DD, fwdDiff, ih q e1 e2, ih _ ((h.sq _ _).trans e1) (by
      rw [← e2]; funext i; simp [RankinSelbergTheory.fin])]
    congr 1
    rw [e1]; refine congrArg _ ?_; funext i; simp [inf, sub_eq_add_neg]
theorem DD_bound_of_nil {c Λ} (h : Nil (K := K) (ι := ι) c Λ) (c0 : 0 ≤ c) {L m N : ℕ} {M : ℝ} {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsSchwartzBruhatWithBounds L m (N + m) M Φ)
    {ξ : ArchimedeanCompletionProduct K} (hξ : m * (‖ξ‖ * c) ≤ 1 / 2) {k : ℕ} (hk : k ≤ m) :
    Bd L N (M * 2 ^ (N + m) * (‖ξ‖ * c) ^ k) ((DD Λ (ξ, 0))^[k] Φ) := fun p => by
  rw [finiteDifference_eq h ξ Φ p k p rfl rfl]
  have M0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hΦ.2.2.2 0 m.zero_le 0 0)
    simpa using this
  constructor
  · set a := inf p
    have a0 := norm_nonneg a
    have hu : ‖-(ξ • inf (Λ p))‖ ≤ ‖ξ‖ * c * ‖a‖ := by
      rw [norm_neg, mul_assoc]
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h.nrm p) (norm_nonneg _))
    generalize -(ξ • inf (Λ p)) = u at hu
    have x0 : 0 ≤ ‖ξ‖ * c := by positivity
    generalize ‖ξ‖ * c = x at *
    refine (fd_bd u k _ a (M * ((1 + ‖a‖) / 2) ^ (-((N + m : ℕ) : ℝ))) (hΦ.2.2.1 _) fun τ t0 t1 => ?_).trans ?_
    · refine (hΦ.2.2.2 k hk _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (Nat.cast_nonneg _))) M0)
      have h1 : ‖a‖ ≤ ‖a + τ • u‖ + ‖τ • u‖ := by simpa using norm_sub_le (a + τ • u) (τ • u)
      have h2 : ‖τ • u‖ ≤ m * (x * ‖a‖) := by
        rw [norm_smul, Real.norm_of_nonneg t0]
        exact mul_le_mul (t1.trans (by exact_mod_cast hk)) hu (norm_nonneg _) (by positivity)
      nlinarith
    · have h3 : ‖u‖ ^ k ≤ x ^ k * (1 + ‖a‖) ^ m := by
        calc ‖u‖ ^ k ≤ (x * (1 + ‖a‖)) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by nlinarith) _
          _ ≤ _ := by rw [mul_pow]; gcongr; linarith
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, div_pow, pow_add]
      field_simp
  · intro e
    by_contra l
    refine e ?_
    have : (fun a => Φ (jn a (RankinSelbergTheory.fin p))) = 0 := funext fun a => by
      by_contra z
      exact l (hΦ.1 (jn a (RankinSelbergTheory.fin p)) z)
    rw [this]
    clear e this hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, show fwdDiff (-(ξ • inf (Λ p))) (0 : ArchimedeanRowVector K ι → ℂ) = 0 from funext fun _ => by simp [fwdDiff]]; exact ih
theorem ex_xi {α : ArchimedeanCompletionProduct K} (h : α ≠ 0) : ∃ ξ : ArchimedeanCompletionProduct K, ‖ξ‖ * ‖α‖ ≤ 1 ∧ trI (α * ξ) = 1 / 2 := by
  have n0 := norm_pos_iff.2 h
  have h1 : ∀ w, 0 ≤ (α * star α).1 w := fun w => by simp [mul_self_nonneg]
  have e2 : ∀ w, ((α * star α).2 w).re = ‖α.2 w‖ ^ 2 := fun w => by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
  have s1 : 0 ≤ ∑ w, (α * star α).1 w := Finset.sum_nonneg fun w _ => h1 w
  have h2 : ∀ w, 0 ≤ 2 * ((α * star α).2 w).re := fun w => by rw [e2]; positivity
  have s2 : 0 ≤ ∑ w, 2 * ((α * star α).2 w).re := Finset.sum_nonneg fun w _ => h2 w
  have t : ‖α‖ ≤ √(trI (α * star α)) := by
    refine max_le ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => Real.le_sqrt_of_sq_le ?_)
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => Real.le_sqrt_of_sq_le ?_)
    · have := Finset.single_le_sum (fun w _ => h1 w) (Finset.mem_univ w)
      have e : (α * star α).1 w = ‖α.1 w‖ ^ 2 := by simp [sq]
      unfold trI; linarith
    · have := Finset.single_le_sum (fun w _ => h2 w) (Finset.mem_univ w)
      rw [e2] at this
      unfold trI; nlinarith [sq_nonneg ‖α.2 w‖]
  have t2 : ‖α‖ ^ 2 ≤ trI (α * star α) := (Real.le_sqrt n0.le (add_nonneg s1 s2)).1 t
  have t0 : 0 < trI (α * star α) := lt_of_lt_of_le (by positivity) t2
  refine ⟨(2 * trI (α * star α))⁻¹ • star α, ?_, ?_⟩
  · rw [norm_smul, norm_star, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  · rw [mul_smul_comm]
    refine (RankinSelbergTheory.D.trL.map_smul _ _).trans ?_
    show _ * trI _ = _
    field_simp
structure Fn (L N : ℕ) (Θ : ℝ) (ℓ : (AdelicRowVector K ι → ℂ) → ℂ) : Prop where
  sub : ∀ Ψ Ψ' C C', Continuous Ψ → Continuous Ψ' → Bd L N C Ψ → Bd L N C' Ψ' → ℓ (Ψ - Ψ') = ℓ Ψ - ℓ Ψ'
  bd : ∀ Ψ C, Continuous Ψ → Bd L N C Ψ → ‖ℓ Ψ‖ ≤ C * Θ
def cO (c : ℝ) (m N : ℕ) : ℝ := 2 ^ (N + m) * (c ^ m + (2 + 2 * m * c) ^ m)
theorem osc {c Λ} (h : Nil (K := K) (ι := ι) c Λ) (c0 : 0 ≤ c) {L m N : ℕ} {M Θ : ℝ} {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsSchwartzBruhatWithBounds L m (N + m) M Φ)
    (hc : Continuous Φ) {ℓ} (hl : Fn L N Θ ℓ) (Θ0 : 0 ≤ Θ) {α : AdeleRingProduct K}
    (he : ∀ Ψ x, ℓ (fun p => Ψ (p - x • Λ p)) = χK K (α * x) * ℓ Ψ) :
    ‖ℓ Φ‖ * (1 + ‖α.1‖) ^ m ≤ cO c m N * (M * Θ) := by
  have b0 := DD_bound_of_nil h c0 hΦ (ξ := 0) (by simp) m.zero_le
  have M0 : 0 ≤ M := by
    have := b0.nonneg
    rw [pow_zero, mul_one] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have r0 := norm_nonneg α.1
  by_cases s : ‖α.1‖ ≤ 1 + 2 * m * c
  · have := hl.bd _ _ hc b0
    calc _ ≤ M * 2 ^ (N + m) * (‖(0 : ArchimedeanCompletionProduct K)‖ * c) ^ 0 * Θ * (2 + 2 * m * c) ^ m :=
          mul_le_mul this (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) ((norm_nonneg _).trans this)
      _ = 2 ^ (N + m) * (2 + 2 * m * c) ^ m * (M * Θ) := by ring
      _ ≤ _ := by unfold cO; gcongr; exact le_add_of_nonneg_left (by positivity)
  push Not at s
  have mc : 0 ≤ 2 * m * c := by positivity
  obtain ⟨ξ, x1, x2⟩ := ex_xi (K := K) (α := α.1) (norm_pos_iff.1 (by linarith))
  have x0 := norm_nonneg ξ
  have hξ : m * (‖ξ‖ * c) ≤ 1 / 2 := by nlinarith
  have χ1 : χK K (α * (ξ, 0)) = -1 := by
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap]
    simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, x2, AddChar.map_zero_eq_one, Circle.coe_exp]
    rw [show (((2 * Real.pi * (1 / 2) : ℝ) : ℂ)) = Real.pi by push_cast; ring, Complex.exp_pi_mul_I]; simp
  have cS : Continuous fun p : AdelicRowVector K ι => p - ((ξ, 0) : AdeleRingProduct K) • Λ p := by
    have := h.cont
    fun_prop
  have k : ∀ k ≤ m, Continuous ((DD Λ (ξ, 0))^[k] Φ) ∧ ℓ ((DD Λ (ξ, 0))^[k] Φ) = (-2) ^ k * ℓ Φ := fun k => by
    induction k with
    | zero => intro _; exact ⟨hc, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b⟩ := ih (by omega)
      have b1 := DD_bound_of_nil h c0 hΦ hξ hk
      have b2 := DD_bound_of_nil h c0 hΦ hξ (show k ≤ m by omega)
      rw [Function.iterate_succ_apply'] at b1 ⊢
      generalize (DD Λ (ξ, 0))^[k] Φ = Ψ at *
      have b3 := b1.add b2
      rw [show DD Λ (ξ, 0) Ψ + Ψ = fun p => Ψ (p - ((ξ, 0) : AdeleRingProduct K) • Λ p) from funext fun p => by simp [DD]] at b3
      refine ⟨(a.comp cS).sub a, (hl.sub _ _ _ _ (a.comp cS) a b3 b2).trans ?_⟩
      rw [show ℓ (Ψ ∘ fun p => p - ((ξ, 0) : AdeleRingProduct K) • Λ p) = _ from he Ψ _, χ1, b]; ring
  have := hl.bd _ _ (k m le_rfl).1 (DD_bound_of_nil h c0 hΦ hξ le_rfl)
  rw [(k m le_rfl).2, norm_mul, norm_pow, norm_neg, Complex.norm_two] at this
  calc _ ≤ ‖ℓ Φ‖ * (2 * ‖α.1‖) ^ m := by gcongr; linarith
    _ = 2 ^ m * ‖ℓ Φ‖ * ‖α.1‖ ^ m := by ring
    _ ≤ M * 2 ^ (N + m) * (‖ξ‖ * c) ^ m * Θ * ‖α.1‖ ^ m := by gcongr
    _ = 2 ^ (N + m) * (c ^ m * (‖ξ‖ * ‖α.1‖) ^ m) * (M * Θ) := by ring
    _ ≤ _ := by
      unfold cO; gcongr
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) x1)).trans (le_add_of_nonneg_right (by positivity))
theorem oscillation_bound_finite_difference {c Λ} (h : Nil (K := K) (ι := ι) c Λ) {L m N : ℕ} {M : ℝ} {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsSchwartzBruhatWithBounds L m N M Φ)
    {ℓ : (AdelicRowVector K ι → ℂ) → ℂ} {α : AdeleRingProduct K} (he : ∀ Ψ x, ℓ (fun p => Ψ (p - x • Λ p)) = χK K (α * x) * ℓ Ψ) (ne : ℓ Φ ≠ 0) :
    ∀ u ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (u * ((L : FiniteAdeles₄ K) * (L : FiniteAdeles₄ K) * α.2)) = 1 := fun u hu => by
  have key : ∀ (u : FiniteAdeles₄ K) p, u ∈ IntegralFiniteAdeles₃ K → Lev L p → Φ (p - ((0, (L : FiniteAdeles₄ K) * L * u) : AdeleRingProduct K) • Λ p) = Φ p := fun u p hu l => by
    have := hΦ.2.1 (inf p) (RankinSelbergTheory.fin p) (fun i => -(u * (L * (Λ p i).2))) fun i => neg_mem (mul_mem hu (h.lev L p l i))
    refine Eq.trans (congrArg Φ ?_) this
    funext i
    refine Prod.ext (by simp [jn, inf]) ?_
    simp [jn, RankinSelbergTheory.fin]; ring
  have e : (fun p => Φ (p - ((0, (L : FiniteAdeles₄ K) * L * u) : AdeleRingProduct K) • Λ p)) = Φ := funext fun p => by
    by_cases l : Lev L p
    · exact key u p hu l
    by_cases l' : Lev L (p - ((0, (L : FiniteAdeles₄ K) * L * u) : AdeleRingProduct K) • Λ p)
    · have := key (-u) _ (neg_mem hu) l'
      rw [h.sq] at this
      rw [← this]; congr 1
      funext i
      refine Prod.ext (by simp) (by simp)
    · rw [not_not.1 (_root_.mt (hΦ.1 _) l), not_not.1 (_root_.mt (hΦ.1 _) l')]
  have := he Φ (0, (L : FiniteAdeles₄ K) * L * u)
  rw [e, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap] at this
  have t := mul_right_cancel₀ ne ((one_mul _).trans this)
  simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, show trI (0 : ArchimedeanCompletionProduct K) = 0 by simp [trI], Circle.exp_zero, Circle.coe_one, one_mul] at t
  rw [show u * ((L : FiniteAdeles₄ K) * L * α.2) = α.2 * (L * L * u) by ring]
  exact Circle.ext t.symm
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA mem_adelicColumnRadical)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K]
variable {j : ℕ}
abbrev AdelicMatrix₂ (K : Type) [Field K] [NumberField K] (j : ℕ) := Matrix (Fin j) (Fin j) (AdeleRingProduct K)
def ArchimedeanEntriesBounded (h : ℝ) (Y : AdelicMatrix₂ K j) : Prop := ∀ a b, ‖(Y a b).1‖ ≤ h
def EF (D : ℕ) (Y : AdelicMatrix₂ K j) : Prop := ∀ a b, (D : FiniteAdeles₄ K) * (Y a b).2 ∈ IntegralFiniteAdeles₃ K
theorem ArchimedeanEntriesBounded.mul {h h'} {Y Y' : AdelicMatrix₂ K j} (a : ArchimedeanEntriesBounded h Y) (b : ArchimedeanEntriesBounded h' Y') : ArchimedeanEntriesBounded (j * (h * h')) (Y * Y') := fun r s => by
  have e : ((Y * Y') r s).1 = ∑ l, (Y r l).1 * (Y' l s).1 := map_sum (RingHom.fst _ _) _ _
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => h * h') fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (a _ _) (b _ _) (norm_nonneg _) ((norm_nonneg _).trans (a r l)))).trans (by simp))
theorem EF.mul {D D'} {Y Y' : AdelicMatrix₂ K j} (a : EF D Y) (b : EF D' Y') : EF (D * D') (Y * Y') := fun r s => by
  have e : ((Y * Y') r s).2 = ∑ l, (Y r l).2 * (Y' l s).2 := map_sum (RingHom.snd _ _) _ _
  rw [e, Finset.mul_sum]
  refine sum_mem fun l _ => ?_
  convert mul_mem (a r l) (b l s) using 1
  push_cast; ring
theorem archimedeanEntryBound_norm_inf_mk (Y : AdelicMatrix₂ K j) (v w) : ArchimedeanEntriesBounded ‖inf (mk Y v w)‖ Y := fun a b => norm_le_pi_norm (inf (mk Y v w)) (.inl (a, b))
theorem ArchimedeanEntriesBounded.le {h} {Y : AdelicMatrix₂ K j} (a : ArchimedeanEntriesBounded h Y) (h0 : 0 ≤ h) : ‖inf (mk Y 0 0)‖ ≤ h :=
  (pi_norm_le_iff_of_nonneg h0).2 fun i => by
    rcases i with ⟨r, s⟩ | r | r
    · exact a r s
    all_goals simpa [inf, mk] using h0
theorem hasFiniteDenominator_of_level_mk {L} {Y : AdelicMatrix₂ K j} {v w} (h : Lev L (mk Y v w)) : EF L Y := fun a b => h (.inl (a, b))
theorem EF.lev {L} {Y : AdelicMatrix₂ K j} (h : EF L Y) : Lev L (mk Y 0 0) := fun i => by
  rcases i with ⟨r, s⟩ | r | r
  · exact h r s
  all_goals simp [mk, zero_mem]
theorem archimedeanEntryBound_height (g : G K j) : ArchimedeanEntriesBounded (hI g) (adelicMatrixHom₂ g) := fun a b => by
  have := UnitaryConverseTheorem.Cp.C4.norm_entry_le_nI g a b
  have h2 : 0 ≤ nI g⁻¹ := norm_nonneg _
  exact this.trans (by unfold hI; linarith)
def w0 (L N : ℕ) (Y : AdelicMatrix₂ K j) : ℝ := wt L N (mk Y 0 0)
def pt (z y : G K j) (a : GL (Fin j) K) : AdelicMatrix₂ K j := adelicMatrixHom₂ (z⁻¹ * rationalToAdelicGL₄ K _ a * iT y)
theorem theta {Ω : Set (GF K j)} (hΩ : IsCompact Ω) {L N : ℕ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex j) < N) :
    ∃ u : GL (Fin j) K → ℝ, Summable u ∧ (∀ a, 0 ≤ u a) ∧ ∀ g g' : G K j, g.2 ∈ Ω → g'.2 ∈ Ω → ∀ a,
      w0 L N (pt g g' a) ≤ (hI g * hI g') ^ N * u a := by
  obtain ⟨D, D0, hD⟩ := UnitaryConverseTheorem.Cp.C4.exD hΩ
  have s := (RankinSelbergTheory.wt_sum (K := K) (ι := MatrixRowColumnIndex j) (N := D * L * D) (by positivity) hN).comp_injective
    (i := fun a : GL (Fin j) K => mk a.val 0 0) fun a b e => Units.ext (Matrix.ext fun r s => congrFun e (.inl (r, s)))
  refine ⟨_, s.mul_left ((1 + j * j : ℝ) ^ N), fun a => mul_nonneg (by positivity) (RankinSelbergTheory.wt_nonneg _ _ _), fun g g' h h' a => ?_⟩
  have e : adelicMatrixHom₂ g * pt g g' a * (adelicMatrixHom₂ g')ᵀ = adelicMatrixHom₂ (rationalToAdelicGL₄ K _ a) := by
    have : (adelicMatrixHom₂ g')ᵀ = adelicMatrixHom₂ (iT g')⁻¹ := by rw [← RankinSelbergTheory.adelicInvTranspose_inv, RankinSelbergTheory.vG_iT_eq_transpose, inv_inv]
    rw [pt, this, ← map_mul, ← map_mul]; congr 1; group
  have e2 : rv (mk a.val 0 0) = mk (adelicMatrixHom₂ (rationalToAdelicGL₄ K _ a)) 0 0 := funext fun i => by
    rcases i with ⟨r, s⟩ | r | r
    · rfl
    all_goals simp [rv, mk]
  have g1 := UnitaryConverseTheorem.Cp.C4.one_le_hI g
  have g2 := UnitaryConverseTheorem.Cp.C4.one_le_hI g'
  simp only [Function.comp, e2, ← e, w0]
  generalize pt g g' a = Y
  by_cases l : Lev L (mk Y 0 0)
  swap
  · rw [wt, if_neg l]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (RankinSelbergTheory.wt_nonneg _ _ _))
  have l2 := (EF.mul (EF.mul (Y := adelicMatrixHom₂ g) (fun a b => (hD _ h a b).1) (hasFiniteDenominator_of_level_mk l)) (Y' := (adelicMatrixHom₂ g')ᵀ) fun a b => (hD _ h' b a).1).lev
  have n2 := (((archimedeanEntryBound_height g).mul (archimedeanEntryBound_norm_inf_mk Y 0 0)).mul (Y' := (adelicMatrixHom₂ g')ᵀ) fun a b => archimedeanEntryBound_height g' b a).le (by positivity)
  rw [wt, wt, if_pos l, if_pos l2, ← mul_assoc, ← mul_pow]
  have x0 := norm_nonneg (inf (mk Y 0 0))
  have y0 := norm_nonneg (inf (mk (adelicMatrixHom₂ g * Y * (adelicMatrixHom₂ g')ᵀ) 0 0))
  generalize ‖inf (mk Y 0 0)‖ = x at *
  generalize ‖inf (mk (adelicMatrixHom₂ g * Y * (adelicMatrixHom₂ g')ᵀ) 0 0)‖ = y at *
  have g3 : 1 ≤ hI g * hI g' := one_le_mul_of_one_le_of_one_le g1 g2
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have : (j : ℝ) * (j * (hI g * x) * hI g') = j * j * x * (hI g * hI g') := by ring
  rw [this] at n2
  generalize hI g * hI g' = H at *
  have j0 : (0 : ℝ) ≤ j * j := by positivity
  generalize (j : ℝ) * j = J at *
  nlinarith [mul_nonneg x0 (zero_le_one.trans g3), mul_nonneg j0 (zero_le_one.trans g3)]
abbrev Fa (K : Type) [Field K] [NumberField K] (j : ℕ) := GL (Fin j) K → AdelicMatrix₂ K j → ℂ
def RationalSumKernel (f : Fa K j) (z y : G K j) : ℂ := ∑' a, f a (pt z y a)
def Ok (L N : ℕ) (C : ℝ) (f : Fa K j) : Prop := (∀ a, Continuous (f a)) ∧ 0 ≤ C ∧ ∀ a Y, ‖f a Y‖ ≤ C * w0 L N Y
def Inv (f : Fa K j) : Prop := ∀ γ, UniT γ → ∀ a, f (γ * a) = f a ∧ f (a * RankinSelbergTheory.rationalInverseTranspose γ) = f a
theorem pt_rat (β β' : GL (Fin j) K) (g g' : G K j) (a) :
    pt (rationalToAdelicGL₄ K _ β * g) (rationalToAdelicGL₄ K _ β' * g') a = pt g g' (β⁻¹ * a * RankinSelbergTheory.rationalInverseTranspose β') := by
  simp only [pt, RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.iT_ratG, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]
section
variable {L N : ℕ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex j) < N) {C C' : ℝ} {f f' : Fa K j}
include L0 hN
theorem Ok.sum (h : Ok L N C f) (z y) : Summable fun a => f a (pt z y a) := by
  obtain ⟨u, s, -, b⟩ := theta (isCompact_singleton.insert z.2) L0 hN (Ω := {z.2, y.2})
  exact .of_norm_bounded ((s.mul_left _).mul_left C) fun a => (h.2.2 _ _).trans
    (mul_le_mul_of_nonneg_left (b z y (by simp) (by simp) a) h.2.1)
theorem Ok.cont (h : Ok L N C f) : Continuous fun p : G K j × G K j => RationalSumKernel f p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨S, hS, n⟩ := exists_compact_mem_nhds p
  have c1 : Continuous fun p : G K j × G K j => p.1.2 := continuous_fst.snd
  have c2 : Continuous fun p : G K j × G K j => p.2.2 := continuous_snd.snd
  have c3 : Continuous fun p : G K j × G K j => (hI p.1 * hI p.2) ^ N :=
    ((UnitaryConverseTheorem.Cp.C4.hI_cont.comp continuous_fst).mul (UnitaryConverseTheorem.Cp.C4.hI_cont.comp continuous_snd)).pow _
  obtain ⟨u, s, u0, b⟩ := theta ((hS.image c1).union (hS.image c2)) L0 hN
  obtain ⟨B, hB⟩ := (hS.image c3).bddAbove
  have hp : ∀ a, Continuous fun p : G K j × G K j => pt p.1 p.2 a := fun a =>
    LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp ((continuous_fst.inv.mul continuous_const).mul (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_snd))
  have hc : ∀ a, Continuous fun p : G K j × G K j => f a (pt p.1 p.2 a) := fun a => (h.1 a).comp (hp a)
  have bb : ∀ a, ∀ x ∈ S, ‖f a (pt x.1 x.2 a)‖ ≤ C * (B * u a) := fun a x hx => by
    have b1 := b x.1 x.2 (Or.inl ⟨x, hx, rfl⟩) (Or.inr ⟨x, hx, rfl⟩) a
    have b2 : (hI x.1 * hI x.2) ^ N ≤ B := hB ⟨x, hx, rfl⟩
    exact (h.2.2 _ _).trans (mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_right b2 (u0 a))) h.2.1)
  have := continuousOn_tsum (fun a => (hc a).continuousOn) ((s.mul_left B).mul_left C) bb
  exact this.continuousAt n
theorem exists_norm_Kr_ratG_le {Ω : Set (GF K j)} (hΩ : IsCompact Ω) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (C : ℝ) (f : Fa K j), Ok L N C f → ∀ g g' : G K j, g.2 ∈ Ω → g'.2 ∈ Ω →
    ∀ β β', ‖RationalSumKernel f (rationalToAdelicGL₄ K _ β * g) (rationalToAdelicGL₄ K _ β' * g')‖ ≤ C * ((hI g * hI g') ^ N * c) := by
  obtain ⟨u, s, u0, b⟩ := theta hΩ L0 hN
  refine ⟨∑' a, u a, tsum_nonneg u0, fun C f h g g' a a' β β' => ?_⟩
  let e : GL (Fin j) K ≃ GL (Fin j) K := (Equiv.mulLeft β⁻¹).trans (Equiv.mulRight (RankinSelbergTheory.rationalInverseTranspose β'))
  refine tsum_of_norm_bounded (((e.hasSum_iff.2 s.hasSum).mul_left _).mul_left _) fun x => ?_
  rw [pt_rat]
  exact (h.2.2 _ _).trans (mul_le_mul_of_nonneg_left (b _ _ a a' _) h.2.1)
end
theorem Kr_ratG_mul_left {f : Fa K j} (h : Inv f) {γ} (hγ : UniT γ) (z y) : RationalSumKernel f (rationalToAdelicGL₄ K _ γ * z) y = RationalSumKernel f z y := by
  rw [RationalSumKernel, RationalSumKernel, ← (Equiv.mulLeft γ).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Equiv.coe_mulLeft, (h γ hγ a).1, pt, map_mul (rationalToAdelicGL₄ K _), _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
theorem Kr_ratG_mul_right {f : Fa K j} (h : Inv f) {γ} (hγ : UniT γ) (z y) : RationalSumKernel f z (rationalToAdelicGL₄ K _ γ * y) = RationalSumKernel f z y := by
  rw [RationalSumKernel, RationalSumKernel, ← (Equiv.mulRight (RankinSelbergTheory.rationalInverseTranspose γ)).tsum_eq (fun a => f a (pt z y a))]
  refine tsum_congr fun a => ?_
  simp only [Equiv.coe_mulRight, (h γ hγ a).2, pt, map_mul (rationalToAdelicGL₄ K _), RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.iT_ratG, mul_assoc]
theorem whittakerCoeff_unipotent_mul {φ : G K j → ℂ} (h : ∀ γ, UniT γ → ∀ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g) {u : G K j} (hu : UniT (jG u)) (g) :
    PartialWhittakerCoefficient (χK K) 1 φ (u * g) = χK K (supA (jG u).val) * PartialWhittakerCoefficient (χK K) 1 φ g := by
  have m : LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 _ hu.det ∈ AdelicColumnRadical j K 1 := mem_adelicColumnRadical.2 (by
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_mk1_eq_self]
    intro a b e
    have : b ≤ a := by rw [Fin.le_def]; omega
    rw [show (jG u) a b = _ from hu a b this, one_apply]; simp [eq_comm])
  have e1 : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 _ hu.det).1 = u := rfl
  have e2 : sA (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 _ hu.det) = supA (jG u).val := rfl
  generalize LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 _ hu.det = v at m e1 e2
  rw [← e2, ← e1]
  rw [PartialWhittakerCoefficient, PartialWhittakerCoefficient, ← (qV 1).integral_mul_right (f := fun u => φ (u.1.1 * g) * conj (χK K (sA u.1))) (fun γ a u => ?_) ⟨v, m⟩,
    ← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [Subgroup.coe_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul u.2 m, AddChar.map_add_eq_mul, map_mul, mul_assoc]
    have : χK K (sA v) * conj (χK K (sA v)) = 1 := by rw [Complex.mul_conj', psK.nrm]; simp
    linear_combination (-φ (u.1.1 * (v.1 * g)) * conj (χK K (sA u.1))) * this
  · obtain ⟨δ, e⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 a
    have t : UniT δ := fun r s l => by
      rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.rat_N (k' := 0) (e ▸ γ.2) r s (Nat.zero_le _) l, one_apply]; simp [eq_comm]
    simp only [Subgroup.coe_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul γ.2 u.2]
    simp only [← e, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_rat, AddChar.map_add_eq_mul, psK.rat, one_mul, mul_assoc]
    congr 1
    exact h δ t _
def ell (f : Fa K j) (z y : G K j) : ℂ := PartialWhittakerCoefficient (χK K) 1 (fun z' => PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel f z') y) z
theorem ell_l {f : Fa K j} (h : Inv f) {u : G K j} (hu : UniT (jG u)) (z y) :
    ell f (u * z) y = χK K (supA (jG u).val) * ell f z y :=
  whittakerCoeff_unipotent_mul (fun γ t g => by rw [funext (Kr_ratG_mul_left h t g)]) hu z
theorem ell_r {f : Fa K j} (h : Inv f) {u : G K j} (hu : UniT (jG u)) (z y) :
    ell f z (u * y) = χK K (supA (jG u).val) * ell f z y := by
  simp only [ell, fun z' => whittakerCoeff_unipotent_mul (φ := RationalSumKernel f z') (fun γ t g => Kr_ratG_mul_right h t z' g) hu y]
  simp only [PartialWhittakerCoefficient, mul_assoc, integral_const_mul]
theorem ell_mul_right (f : Fa K j) (z y k) : ell f (z * k) y = ell (fun a Y => f a (adelicMatrixHom₂ k⁻¹ * Y)) z y := by
  simp only [ell, PartialWhittakerCoefficient, RationalSumKernel, pt, ← map_mul, _root_.mul_inv_rev, mul_assoc]
theorem ell_rk (f : Fa K j) (z y k) : ell f z (y * k) = ell (fun a Y => f a (Y * adelicMatrixHom₂ (iT k))) z y := by
  simp only [ell, PartialWhittakerCoefficient, RationalSumKernel, pt, ← map_mul, RankinSelbergTheory.adelicInvTranspose_mul, mul_assoc]
theorem norm_whittakerCoeff_le₂ {φ : G K j → ℂ} {g : G K j} {C : ℝ} (h : ∀ u : G K j, UniT (jG u) → ‖φ (u * g)‖ ≤ C) : ‖PartialWhittakerCoefficient (χK K) 1 φ g‖ ≤ C :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le (qV 1) (.of_forall fun u => by
    rw [norm_mul, Complex.norm_conj, psK.nrm, mul_one]; exact h _ (LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 u.2)))
theorem ell_le {f : Fa K j} {z y} {C : ℝ} (h : ∀ u u' : G K j, UniT (jG u) → UniT (jG u') → ‖RationalSumKernel f (u * z) (u' * y)‖ ≤ C) :
    ‖ell f z y‖ ≤ C := norm_whittakerCoeff_le₂ fun u a => norm_whittakerCoeff_le₂ fun u' b => h u u' a b
theorem continuous_whittakerIntegrand {φ : G K j → ℂ} (hc : Continuous φ) (g) : Continuous fun u : AdelicColumnRadical j K 1 => φ (u.1.1 * g) * conj (χK K (sA u.1)) :=
  (hc.comp (by fun_prop)).mul (Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)))
theorem whittakerCoeff_smul_add {φ ψ : G K j → ℂ} (a : Continuous φ) (b : Continuous ψ) (c : ℂ) (g) :
    PartialWhittakerCoefficient (χK K) 1 (fun x => c * φ x + ψ x) g = c * PartialWhittakerCoefficient (χK K) 1 φ g + PartialWhittakerCoefficient (χK K) 1 ψ g := by
  simp only [PartialWhittakerCoefficient, add_mul, mul_assoc]
  rw [integral_add (((qV 1).integrableOn (continuous_whittakerIntegrand a g)).const_mul c) ((qV 1).integrableOn (continuous_whittakerIntegrand b g)), integral_const_mul]
theorem continuous_whittakerCoeff_param {φ : G K j → G K j → ℂ} (h : Continuous fun p : G K j × G K j => φ p.1 p.2) (y) :
    Continuous fun z => PartialWhittakerCoefficient (χK K) 1 (φ z) y :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV 1) ((h.comp (continuous_fst.prodMk ((continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd)).mul continuous_const))).mul
    (Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem ell_add {L N : ℕ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex j) < N) {C C' : ℝ} {f f' : Fa K j} (h : Ok L N C f) (h' : Ok L N C' f')
    (c : ℂ) (z y) : ell (fun a Y => c * f a Y + f' a Y) z y = c * ell f z y + ell f' z y := by
  have c1 := h.cont L0 hN
  have c2 := h'.cont L0 hN
  have e : ∀ z', RationalSumKernel (fun a Y => c * f a Y + f' a Y) z' = fun y => c * RationalSumKernel f z' y + RationalSumKernel f' z' y := fun z' => funext fun y => by
    rw [RationalSumKernel, ((h.sum L0 hN z' y).mul_left c).tsum_add (h'.sum L0 hN z' y), tsum_mul_left]; rfl
  have d1 : ∀ z', Continuous (RationalSumKernel f z') := fun z' => Continuous.uncurry_left (f := RationalSumKernel f) z' c1
  have d2 : ∀ z', Continuous (RationalSumKernel f' z') := fun z' => Continuous.uncurry_left (f := RationalSumKernel f') z' c2
  have e2 : (fun z' => PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel (fun a Y => c * f a Y + f' a Y) z') y) =
      fun z' => c * PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel f z') y + PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel f' z') y := funext fun z' => by
    rw [e, whittakerCoeff_smul_add (d1 z') (d2 z')]
  rw [ell, e2, whittakerCoeff_smul_add (continuous_whittakerCoeff_param (φ := RationalSumKernel f) c1 y) (continuous_whittakerCoeff_param (φ := RationalSumKernel f') c2 y)]
  rfl
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open SymplecticTransfer (UniT supA dg qv tμ IntegralGLSubgroup)
open UnitaryConverseTheorem.Cp.C4 (ArchimedeanPlaceSum eA RootRatioProduct nn eU dw)
open UnitaryConverseTheorem.UnfoldingMajorants (dd mu sn bv)
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ}
def uI : IdeleGroup₃ K →* (AdeleRingProduct K)ˣ := ideleToAdele.toHomUnits
def dI (t : Fin n → IdeleGroup₃ K) : G K n := tG (dg fun i => uI (t i))
theorem jG_dI_eq_dg (t : Fin n → IdeleGroup₃ K) : jG (dI t) = dg fun i => uI (t i) := jG_tG_eq_self _
theorem diagonalIdele_mul₂ (t s : Fin n → IdeleGroup₃ K) : dI (t * s) = dI t * dI s := isClosedEmbedding_jG.injective (by
  rw [map_mul, jG_dI_eq_dg, jG_dI_eq_dg, jG_dI_eq_dg, ← SymplecticTransfer.diagonalGL_mul₂]; exact congrArg dg (funext fun i => map_mul uI _ _))
theorem diagonalIdele_inv₂ (t : Fin n → IdeleGroup₃ K) : dI t⁻¹ = (dI t)⁻¹ := isClosedEmbedding_jG.injective (by
  rw [map_inv, jG_dI_eq_dg, jG_dI_eq_dg, ← SymplecticTransfer.diagonalGL_inv₃]; congr 1)
theorem continuous_diagonalIdele₂ : Continuous (dI : (Fin n → IdeleGroup₃ K) → _) := isClosedEmbedding_jG.isInducing.continuous_iff.2 (by
  have : Continuous (uI : IdeleGroup₃ K → _) := Units.continuous_iff.2 ⟨LocalHarmonicAnalysis.FlathNumberField.continuous_vI, LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp continuous_inv⟩
  exact SymplecticTransfer.continuous_diagonalGL₂.comp (continuous_pi fun i => this.comp (continuous_apply i)))
theorem dI_ratI_eq_ratG_dg (q : Fin n → Kˣ) : dI (fun i => principalIdele₂ K (q i)) = rationalToAdelicGL₄ K _ (dg q) := isClosedEmbedding_jG.injective (by
  rw [jG_dI_eq_dg, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, SymplecticTransfer.map_diagonalGL₂]; congr 1)
theorem absDet_diagonalIdele₂ (t : Fin n → IdeleGroup₃ K) : ad (dI t) = ∏ i, abI (t i) := by
  have : adelicDet (dI t) = ∏ i, t i := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, jG_dI_eq_dg, SymplecticTransfer.det_diagonalGL₂, map_prod]; rfl)
  rw [ad, this]
  exact map_prod (⟨⟨abI, ideleNorm_one₂⟩, ideleNorm_mul₃⟩ : IdeleGroup₃ K →* ℝ) _ _
theorem isCompact_adelicMaximalCompact₅ : IsCompact {Q : G K n | jG Q ∈ AdelicMaximalCompact₂ K (Fin n)} := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  exact isClosedEmbedding_jG.isCompact_preimage (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)
theorem ad_K {Q : G K n} (h : jG Q ∈ AdelicMaximalCompact₂ K (Fin n)) : ad Q = 1 := by
  obtain ⟨c, hc⟩ := (isCompact_adelicMaximalCompact₅.image (RankinSelbergTheory.ad_cont (K := K) (ι := Fin n))).bddAbove
  exact RankinSelbergTheory.hom_triv (G := (AdelicMaximalCompact₂ K (Fin n)).comap jG) (fun a => ad a.1) (fun a b => RankinSelbergTheory.ad_mul _ _) (fun a => RankinSelbergTheory.ad_pos _)
    (fun a => hc ⟨a.1, a.2, rfl⟩) ⟨Q, h⟩
theorem ad_U {U : G K n} (h : UniT (jG U)) : ad U = 1 := mem_normOneSubgroup.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 _ h.det).2
def τA (h : G K n) (w : ArchimedeanPlaceSum K) : Fin (n + 1) → ℝ := Fin.snoc (dd h.1 w) 1
structure IsAdelicIwasawaDecomposition (h : G K n) (t : Fin (n + 1) → IdeleGroup₃ K) (U Q : G K n) : Prop where
  e : h = U * dI (fun i => t i.castSucc) * Q
  u : UniT (jG U)
  k : jG Q ∈ AdelicMaximalCompact₂ K (Fin n)
  l : t (Fin.last n) = 1
  a : ∀ w i, ‖eA w (ideleToAdele (t i))‖ = τA h w i
  f : ∀ v i, ‖ev v (t i).2.val‖ = qv v ^ (-sn (mu (cp v h.2)) i)
theorem exists_adelicIwasawaDecomposition (h : G K n) : ∃ t U Q, IsAdelicIwasawaDecomposition h t U Q := by
  obtain ⟨b, κ, hκ, hb, e⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL (jG h)
  choose t ht using fun i => LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit (UnitaryConverseTheorem.Cp.C4.du b hb i).isUnit
  have et : (fun i => uI (t i)) = UnitaryConverseTheorem.Cp.C4.du b hb := funext fun i => Units.ext (ht i)
  have hU : UniT (jG (tG (b * (dg (UnitaryConverseTheorem.Cp.C4.du b hb))⁻¹))) := UnitaryConverseTheorem.Cp.C4.uni_of b hb
  have e2 : h = tG (b * (dg (UnitaryConverseTheorem.Cp.C4.du b hb))⁻¹) * dI t * tG κ := isClosedEmbedding_jG.injective (by
    rw [map_mul, map_mul, jG_tG_eq_self, jG_tG_eq_self, jG_dI_eq_dg, et, e]; group)
  generalize tG (b * (dg (UnitaryConverseTheorem.Cp.C4.du b hb))⁻¹) = U at hU e2
  obtain ⟨⟨k1, k2⟩, k3⟩ := mem_adelicMaximalCompact_iff.1 hκ
  obtain ⟨u1, u2⟩ := RankinSelbergTheory.Eu.mem_UA_iff.1 (RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.1 hU)
  refine ⟨Fin.snoc t 1, U, tG κ, by simpa using e2, hU, hκ, by simp, fun w i => ?_, fun v i => ?_⟩
  · have : dd h.1 = UnitaryConverseTheorem.UnfoldingMajorants.dv (dI t).1 := by
      rw [show h.1 = U.1 * (dI t).1 * (tG κ).1 from congrArg Prod.fst e2]
      refine UnitaryConverseTheorem.UnfoldingMajorants.dd_iwasawa_eq_dv u1 (fun a c l => ?_) ⟨fun w _ => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 (k1 w)),
        fun w _ => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 (k2 w))⟩
      rw [← RankinSelbergTheory.ArchimedeanIwasawa.adelicMatrix_entry_fst, jG_dI_eq_dg, SymplecticTransfer.diagonalGL_val, diagonal_apply_ne _ l]; rfl
    rw [τA, this]
    induction i using Fin.lastCases with
    | last => simp
    | cast a =>
      have d : (jG (dI t)).val a a = ideleToAdele (t a) := by rw [jG_dI_eq_dg, SymplecticTransfer.diagonalGL_val, diagonal_apply_eq]; rfl
      simp only [Fin.snoc_castSucc, ← d]
      cases w with
      | inl w => exact Complex.norm_real _
      | inr w => rfl
  · choose μ x hx ex using fun i => SymplecticTransfer.exists_unif_zpow (Units.map (ev v).toMonoidHom (t i).2)
    have d : cp v (dI t).2 = tμ n v μ * dg x := by
      rw [tμ, ← SymplecticTransfer.diagonalGL_mul₂, show (dI t).2 = _ from SymplecticTransfer.map_diagonalGL₂ _ _, show cp v (dg _) = _ from SymplecticTransfer.map_diagonalGL₂ _ _]
      congr 1; funext i
      exact Eq.trans (Units.ext rfl) (ex i)
    have : mu (cp v h.2) = μ := by
      rw [show h.2 = U.2 * (dI t).2 * (tG κ).2 from congrArg Prod.snd e2, map_mul, map_mul, d, ← mul_assoc, mul_assoc _ (dg x)]
      exact UnitaryConverseTheorem.UnfoldingMajorants.mu_eq (u2.map _) (mul_mem (SymplecticTransfer.diagonal_mem_integralGL_iff.2 hx) (k3 v))
    rw [this]
    induction i using Fin.lastCases with
    | last => simp [sn]
    | cast a =>
      simp only [sn, Fin.snoc_castSucc]
      rw [show ev v (t a).2.val = _ from congrArg Units.val (ex a), Units.val_mul, norm_mul, hx, mul_one]
      exact SymplecticTransfer.norm_unif_zpow (F := K) v _
theorem IsAdelicIwasawaDecomposition.ad {h : G K n} {t U Q} (I : IsAdelicIwasawaDecomposition h t U Q) : ad h = ∏ i : Fin n, abI (t i.castSucc) := by
  rw [I.e, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_mul, ad_U I.u, ad_K I.k, absDet_diagonalIdele₂]; simp
def ArchimedeanTorusHeight (h : G K n) : ℝ := RootRatioProduct (τA h)
def LocalDominanceCondition (L : ℕ) (h : G K n) : Prop := ∀ (i : Fin n) v,
  nn v L * qv v ^ (-sn (mu (cp v h.2)) i.castSucc) ≤ qv v ^ (-sn (mu (cp v h.2)) i.succ)
def wg (L M : ℕ) (h : G K n) : ℝ := if LocalDominanceCondition L h then (ArchimedeanTorusHeight h ^ M)⁻¹ else 0
theorem τA_pos (h : G K n) (w i) : 0 < τA h w i := UnitaryConverseTheorem.UnfoldingMajorants.snoc_dd_one_pos _ _ _
theorem one_le_Qh (h : G K n) : 1 ≤ ArchimedeanTorusHeight h := UnitaryConverseTheorem.Cp.C4.one_le_rootRatioProduct (τA_pos h)
theorem zero_le_wg (L M) (h : G K n) : 0 ≤ wg L M h := by
  have := one_le_Qh h
  unfold wg; split_ifs <;> positivity
theorem wg_mul_left_of_uniT (L M) {u : G K n} (hu : UniT (jG u)) (h) : wg L M (u * h) = wg L M h := by
  obtain ⟨u1, u2⟩ := RankinSelbergTheory.Eu.mem_UA_iff.1 (RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.1 hu)
  have a : τA (u * h) = τA h := funext fun w => by rw [τA, τA, Prod.fst_mul, UnitaryConverseTheorem.UnfoldingMajorants.ArchimedeanIwasawaIntegral.iwasawaDiagonal_unipotent_mul₂ u1]
  have b : ∀ v, mu (cp v (u * h).2) = mu (cp v h.2) := fun v => by
    rw [Prod.snd_mul, map_mul]; exact UnitaryConverseTheorem.UnfoldingMajorants.mu_uni (u2.map _) _
  have c : LocalDominanceCondition L (u * h) ↔ LocalDominanceCondition L h := by simp only [LocalDominanceCondition, b]
  simp only [wg, ArchimedeanTorusHeight, a, c]
def eS (K : Type) [Field K] [NumberField K] (n : ℕ) : ℕ := n * 2 * Fintype.card (ArchimedeanPlaceSum K)
theorem size {L : ℕ} (L0 : 0 < L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : G K n) t U Q, IsAdelicIwasawaDecomposition h t U Q → LocalDominanceCondition L h → ∀ i, abI (t i) ≤ c * ArchimedeanTorusHeight h ^ eS K n := by
  have E0 : 0 < L ^ n := by positivity
  have p := finiteIdeleNorm_pos₂ (eU (K := K) _ E0)
  refine ⟨max 1 (abF (eU (K := K) _ E0))⁻¹, le_max_left _ _, fun h t U Q I c i => ?_⟩
  have q := one_le_Qh h
  have f : abF (eU (K := K) _ E0) * abF (t i).2 ≤ 1 := by
    rw [← finiteIdelicNorm_mul]
    refine UnitaryConverseTheorem.Cp.C4.finiteIdeleNorm_le_one _ fun v => ?_
    have := UnitaryConverseTheorem.Cp.C4.chain (τ := fun i => qv v ^ (-sn (mu (cp v h.2)) i)) (UnitaryConverseTheorem.Cp.C4.nn_pos v L0) (UnitaryConverseTheorem.Cp.C4.nn_le v L)
      (fun i => zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _) (fun i => c i v) i
    rw [Units.val_mul, map_mul, norm_mul, UnitaryConverseTheorem.Cp.C4.norm_eval_natIdele, I.f]
    simpa [sn, nn] using this
  have a : ∀ w, ‖eA w (ideleToAdele (t i))‖ ^ dw w ≤ ArchimedeanTorusHeight h ^ (n * 2) := fun w => by
    have := UnitaryConverseTheorem.Cp.C4.tau_le (τA_pos h) le_rfl w (by simp [τA]) i
    rw [mul_one] at this
    rw [I.a, pow_mul]
    exact (pow_le_pow_left₀ (τA_pos h w i).le this _).trans (pow_le_pow_right₀ (one_le_pow₀ q) (by cases w <;> simp [dw]))
  have e : abI (t i) = (∏ w, ‖eA w (ideleToAdele (t i))‖ ^ dw w) * abF (t i).2 := by
    rw [ideleNorm_eq_prod, Fintype.prod_sum_type]
    congr 2
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [show dw (K := K) (.inl w) = 1 from rfl, pow_one]; exact (Complex.norm_real _).symm
  rw [e, mul_comm]
  refine mul_le_mul (le_max_of_le_right ?_) ((Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => a w).trans ?_)
    (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  · rw [← one_mul _⁻¹, ← div_eq_mul_inv, le_div_iff₀ p]; linarith
  · simp [eS, pow_mul]
theorem exists_compact_cover_unipotent_mod_rational : ∃ C : Set (G K n), IsCompact C ∧ ∀ u : G K n, UniT (jG u) → ∃ γ, rationalToAdelicGL₄ K _ γ * u ∈ C := by
  obtain ⟨C, c1, c3⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := K)
  obtain ⟨K1, k1, l1⟩ := WhittakerFunctionals.cpt_GL (ι := Fin n) ((c1.insert 0).insert 1)
  refine ⟨_, isClosedEmbedding_jG.isCompact_preimage k1, fun u hu => ?_⟩
  let wt : Fin n → ℤ := fun a => -(a : ℕ)
  have rg : SymplecticTransfer.Rad wt (jG u).val := fun a b l => hu a b (by simpa [wt] using l)
  obtain ⟨γ, h1, h2⟩ := WhittakerFunctionals.rad_reduce (φK K) c3 wt rg n
  have e : (jG (rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero)) * u)).val =
      γ.map (φK K) * (jG u).val := by rw [map_mul]; rfl
  refine ⟨_, l1 _ (e ▸ ((h1.map (φK K)).mul rg).det) fun a b => ?_⟩
  rw [e]
  by_cases h : wt b < wt a
  · exact .inr (.inr (h2 a b h (by simp only [wt]; omega)))
  · rw [((h1.map _).mul rg) a b (not_lt.1 h), one_apply]; split_ifs <;> simp
theorem ex_le {r Y : ℝ} (h : abI (aI r : IdeleGroup₃ K) ≤ Y) (Y1 : 1 ≤ Y) : ‖(ideleToAdele (aI r : IdeleGroup₃ K)).1‖ ≤ Y := by
  have d : (1 : ℝ) ≤ dK K := by exact_mod_cast dK_pos (K := K)
  have e : Real.exp r ≤ Y := by
    rw [ideleNorm_archimedeanScalar] at h
    rcases le_total r 0 with s | s
    · exact (Real.exp_le_one_iff.2 s).trans Y1
    · exact (Real.exp_le_exp.2 (by nlinarith)).trans h
  exact max_le ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun w => by simpa [ideleToAdele, aI] using e)
    ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun w => by simpa [ideleToAdele, aI, Complex.norm_exp] using e)
theorem EA_vG_dI_aI {r : Fin n → ℝ} {Y : ℝ} (h : ∀ i, abI (aI (r i) : IdeleGroup₃ K) ≤ Y) (Y1 : 1 ≤ Y) : ArchimedeanEntriesBounded Y (adelicMatrixHom₂ (dI fun i => (aI (r i) : IdeleGroup₃ K))) := fun a b => by
  show ‖((jG _).val a b).1‖ ≤ _
  rw [jG_dI_eq_dg, SymplecticTransfer.diagonalGL_val, diagonal_apply]
  split_ifs
  · exact ex_le (h a) Y1
  · simp; linarith
theorem archimedeanNorm_le_of_entryBound {g : G K n} {b : ℝ} (h : ArchimedeanEntriesBounded b (adelicMatrixHom₂ g)) (b0 : 0 ≤ b) : nI g ≤ b :=
  (pi_norm_le_iff_of_nonneg b0).2 fun i => (pi_norm_le_iff_of_nonneg b0).2 fun k => h i k
theorem red : ∃ (Ω : Set (GF K n)) (c : ℝ), IsCompact Ω ∧ 1 ≤ c ∧ ∀ (h : G K n) t U Q, IsAdelicIwasawaDecomposition h t U Q → ∀ u, UniT (jG u) →
    ∃ β g, u * h = rationalToAdelicGL₄ K _ β * g ∧ g.2 ∈ Ω ∧ ∀ Y, 1 ≤ Y → (∀ i : Fin n, abI (t i.castSucc) ≤ Y ∧ (abI (t i.castSucc))⁻¹ ≤ Y) →
      hI g ≤ c * Y := by
  obtain ⟨C1, c1, h1⟩ := exists_compact_cover_unipotent_mod_rational (K := K) (n := n)
  obtain ⟨C, c, -, hC⟩ := idele1_cpt (K := K)
  have c2 := (((isCompact_univ_pi fun _ : Fin n => c).image continuous_diagonalIdele₂).prod isCompact_adelicMaximalCompact₅).image continuous_mul
  set C2 := (fun p : G K n × G K n => p.1 * p.2) '' _ with hC2
  obtain ⟨B, hB⟩ := ((c1.union c2).image UnitaryConverseTheorem.Cp.C4.hI_cont).bddAbove
  have cc : Continuous fun p : G K n × G K n => p.1.2 * p.2.2 := continuous_fst.snd.mul continuous_snd.snd
  refine ⟨_, 1 + 2 * (n * n * (B * B)), (c1.prod c2).image cc, by nlinarith [mul_nonneg (mul_self_nonneg (n : ℝ)) (mul_self_nonneg B)],
    fun h t U Q I u hu => ?_⟩
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  let s : Fin n → IdeleGroup₃ K := fun i => t i.castSucc
  let r : Fin n → ℝ := fun i => Real.log (abI (s i)) / dK K
  have er : ∀ i, abI (aI (r i) : IdeleGroup₃ K) = abI (s i) := fun i => by rw [ideleNorm_archimedeanScalar, mul_div_cancel₀ _ d, Real.exp_log (ideleNorm_pos₂ _)]
  choose q hq using fun i => hC ((aI (r i))⁻¹ * s i) (by rw [ideleNorm_mul₃, ideleNorm_inv, er, inv_mul_cancel₀ (ideleNorm_pos₂ _).ne'])
  let x : Fin n → IdeleGroup₃ K := fun i => principalIdele₂ K (q i) * ((aI (r i))⁻¹ * s i)
  have es : dI s = (rationalToAdelicGL₄ K _ (dg q))⁻¹ * dI (fun i => aI (r i)) * dI x := by
    rw [← dI_ratI_eq_ratG_dg, ← diagonalIdele_inv₂, ← diagonalIdele_mul₂, ← diagonalIdele_mul₂]; congr 1; funext i
    simp only [x, Pi.mul_apply, Pi.inv_apply]
    rw [mul_assoc, mul_left_comm (aI _), inv_mul_cancel_left, mul_inv_cancel_left]
  obtain ⟨γ, hγ⟩ := h1 (rationalToAdelicGL₄ K _ (dg q) * (u * U) * (rationalToAdelicGL₄ K _ (dg q))⁻¹) (by
    rw [map_mul, map_mul, map_inv, ← dI_ratI_eq_ratG_dg, jG_dI_eq_dg, map_mul]; exact (hu.mul I.u).conj_diagonalGL _)
  have m2 : dI x * Q ∈ C2 := ⟨(dI x, Q), ⟨⟨x, fun i _ => hq i, rfl⟩, I.k⟩, rfl⟩
  set X := rationalToAdelicGL₄ K _ γ * (rationalToAdelicGL₄ K _ (dg q) * (u * U) * (rationalToAdelicGL₄ K _ (dg q))⁻¹) with hX
  refine ⟨(dg q)⁻¹ * γ⁻¹, X * dI (fun i => aI (r i)) * (dI x * Q), ?_, ⟨(X, dI x * Q), ⟨hγ, m2⟩, ?_⟩, fun Y Y1 hY => ?_⟩
  · rw [I.e, hX, show dI (fun i => t i.castSucc) = _ from es, map_mul, map_inv, map_inv]; group
  · have : (dI fun i => (aI (r i) : IdeleGroup₃ K)).2 = 1 := by
      rw [show (dI fun i => (aI (r i) : IdeleGroup₃ K)).2 = _ from SymplecticTransfer.map_diagonalGL₂ _ _, ← SymplecticTransfer.diagonalGL_one₃]
      congr 1
    simp only [Prod.snd_mul, this, mul_one]
  · have b1 : hI X ≤ B := hB ⟨_, .inl hγ, rfl⟩
    have b2 : hI (dI x * Q) ≤ B := hB ⟨_, .inr m2, rfl⟩
    generalize dI x * Q = Z at *
    have iv : ∀ g : G K n, hI g⁻¹ = hI g := fun g => by rw [hI, hI, inv_inv]; ring
    have mo : ∀ g : G K n, hI g ≤ B → ArchimedeanEntriesBounded B (adelicMatrixHom₂ g) := fun g l a b => (archimedeanEntryBound_height g a b).trans l
    have B0 : 0 ≤ B := by linarith [UnitaryConverseTheorem.Cp.C4.one_le_hI X]
    have a1 := ((mo _ b1).mul (EA_vG_dI_aI (r := r) (fun i => (er i).trans_le (hY i).1) Y1)).mul (mo _ b2)
    have en : ∀ i, (aI (-r i) : IdeleGroup₃ K) = (aI (r i))⁻¹ := fun i => eq_inv_of_mul_eq_one_left (by rw [← archimedeanScalarIdele_add, neg_add_cancel, archimedeanScalarIdele_zero])
    have a2 := ((mo _ ((iv Z).trans_le b2)).mul (EA_vG_dI_aI (r := fun i => -r i) (fun i => by
      rw [en, ideleNorm_inv, er]; exact (hY i).2) Y1)).mul (mo _ ((iv X).trans_le b1))
    rw [funext en, show (fun i => (aI (r i) : IdeleGroup₃ K)⁻¹) = (fun i => aI (r i))⁻¹ from rfl, diagonalIdele_inv₂] at a2
    rw [← map_mul, ← map_mul] at a1 a2
    rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, ← mul_assoc X] at a2
    have n1 := archimedeanNorm_le_of_entryBound a1 (by positivity)
    have n2 := archimedeanNorm_le_of_entryBound a2 (by positivity)
    unfold hI
    nlinarith
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open SymplecticTransfer (UniT supA dg qv tμ IntegralGLSubgroup)
open UnitaryConverseTheorem.UnfoldingMajorants (dd mu sn bv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ}
section
open UnitaryConverseTheorem.UnfoldingMajorants
theorem wg_mul_ad_rpow_le_norm_pW (hn : 1 ≤ n) {L M : ℕ} (hL : 0 < L) {s : ℝ} (hs : (0 : ℕ) + n + 2 ≤ s) (h : G K n) :
    wg L M h * ad h ^ s ≤ ‖RankinSelbergTheory.pW (fun g => (fA 0 M s g : ℂ)) (LocalMajorant n L s) h‖ := by
  obtain ⟨U, a, m, Q, hU1, hU2, ha, hQ1, hQ2, e⟩ := dec h
  have hmu : ∀ v, mu (cp v h.2) = m v := fun v => by
    have : cp v h.2 = cp v U.2 * tμ n v (m v) * cp v Q.2 := by
      have e2 : h.2 = U.2 * RankinSelbergTheory.Eu.tA m * Q.2 := congrArg Prod.snd e
      rw [e2, map_mul, map_mul, RankinSelbergTheory.Eu.cp_tA_eq_torus_element]
    rw [this]; exact mu_eq (hU2.map _) (mem_Kf.1 hQ2 v)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl K), ∀ v ∉ S, cc K n L v = 0 ∧ LocalMajorantConstant (K := K) n L s v = 1 ∧ m v = 0 := by
    have hf := (cc_fin (K := K) (n := n) hL s)
    refine ⟨(Filter.eventually_cofinite.1 hf).toFinset ∪ m.support, fun v hv => ?_⟩
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or, not_not] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  rw [whittakerProduct_form (m := fun v => m v) hmu hS, wg]
  split_ifs with c
  swap
  · rw [zero_mul]
    exact mul_nonneg (zero_le_fA _ _ _ _) (Finset.prod_nonneg fun v _ => Fr_nonneg L s _ v)
  have hpl : ∀ v, qv v ^ ((0 : ℕ) * ∑ i, (bv (m v) i : ℝ) - s * ∑ i, (m v i : ℝ)) ≤ Fr n L s (fun v => m v) v := fun v =>
    place hn hs (cL_le hL v) fun i => by
      have k := c i v
      rw [hmu, UnitaryConverseTheorem.Cp.C4.nn, map_natCast] at k
      rw [bv, neg_sub, sub_eq_add_neg, zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ v), mul_left_comm]
      refine (mul_le_mul_of_nonneg_left k (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).le).trans ?_
      rw [← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ v)]; simp
  have eab := finiteIdeleNorm_det_eq_prod (m := fun v => m v) hmu fun v hv => (hS v hv).2.2
  have ex := expo (A := 0) (s := s) (m := fun v => m v) S
  rw [pow_zero, mul_one, ← eab] at ex
  have PF := Finset.prod_le_prod₀ (s := S) (fun v _ => (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _).le) fun v _ => hpl v
  rw [ad_form, Real.mul_rpow (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h.1).le (finiteIdeleNorm_pos₂ _).le, ← ex, ← mul_assoc]
  refine mul_le_mul (le_of_eq ?_) PF (Finset.prod_nonneg fun v _ => (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _).le) (zero_le_fA _ _ _ _)
  rw [fA, mul_comm]
  congr 2
  simp only [pow_zero, one_mul, Finset.prod_pow]
  rfl
theorem exists_lintegral_weight_mul_absDet_pow_lt_top {L : ℕ} (hL : 0 < L) (μ : Measure (G K n)) (D) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) :
    ∃ M s : ℕ, ∫⁻ h in D, ENNReal.ofReal (wg L M h * ad h ^ s) ∂μ < ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (G K 0) := isClosedEmbedding_jG.injective.subsingleton
    refine ⟨0, 0, ?_⟩
    rw [lintegral_congr (g := fun _ => ENNReal.ofReal (wg L 0 (1 : G K 0) * ad (1 : G K 0) ^ 0)) fun a => by rw [Subsingleton.elim a 1],
      lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Measure.restrict_le_self _).trans_lt (Set.subsingleton_univ.finite.isCompact.measure_lt_top))
  obtain ⟨ν, B, hν, hf⟩ := archimedeanMajorantIntegrable K n hn
  obtain ⟨s, hs⟩ := exists_nat_ge (max B (n + 2))
  obtain ⟨M, fc, fN, fi⟩ := hf 0 s (by simpa using (le_max_left _ _).trans hs)
  obtain ⟨c, c0, E⟩ := RankinSelbergTheory.Eu.euler K n μ D ν hμ hD hν
  have I := (E (fun g => (fA 0 M s g : ℂ)) (LocalMajorant n L s) (Complex.continuous_ofReal.comp fc)
    (fun u hu g => by simp only [fN u hu g]) (fun v => continuous_iwasawaExponentMajorant) (fun v u hu g => Fl_unipotent_mul hu g) ?ae).2 fi
    (fun v => integrable_iwasawaExponentMajorant (q2 v).1 (q2 v).2 (Em_pos L s v).le)
    (summable_integral_norm_Fl (fun v => (Em_pos L s v).le) (cc_fin hL s))
  case ae =>
    filter_upwards [cc_fin (K := K) (n := n) hL s] with v hv
    exact ⟨by rw [LocalMajorant, iwasawaExponentMajorant_one, hv.2]; simp, fun k hk g => iwasawaExponentMajorant_mul_integral g hk⟩
  refine ⟨M, s, lt_of_le_of_lt (lintegral_mono fun h => ?_) I.2⟩
  rw [← ofReal_norm, ← Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (wg_mul_ad_rpow_le_norm_pW hn hL (by simpa using (le_max_right _ _).trans hs) h)
end
section
open UnitaryConverseTheorem UC UnitaryConverseTheorem.Cp.C4
open LocalHarmonicAnalysis.FlathNumberField (eV)
theorem emb_diagonal_castSucc (t : Fin (n + 1) → IdeleGroup₃ K) (l : t (Fin.last n) = 1) :
    emb n.le_succ (dg fun i : Fin n => uI (t i.castSucc)) = dg fun i => uI (t i) := Units.ext (Matrix.ext fun a b => by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val]
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [diagonal_apply, one_apply, l, Fin.ext_iff, Nat.ne_of_lt, Nat.ne_of_gt])
theorem map_emb {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : GL (Fin n) A) :
    GeneralLinearGroup.map f (emb n.le_succ g) = emb n.le_succ (GeneralLinearGroup.map f g) := Units.ext (Matrix.ext fun a b => by
  show f ((emb n.le_succ g).val a b) = _
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs
  · rfl
  · simp only [one_apply]; split_ifs <;> simp)
theorem emb_mem_unitaryGroup {𝕜 : Type} [RCLike 𝕜] {g : GL (Fin n) 𝕜} (h : g ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 (Fin n)) : emb n.le_succ g ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 (Fin (n + 1)) := by
  have e : (g⁻¹).val = g.valᴴ := Units.inv_eq_of_mul_eq_one_right h
  have : (emb n.le_succ g).valᴴ = (emb n.le_succ g⁻¹).val := Matrix.ext fun a b => by
    rw [conjTranspose_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, e]
    by_cases c : a.val < n ∧ b.val < n
    · rw [dif_pos c, dif_pos c.symm]; rfl
    · rw [dif_neg c, dif_neg fun d => c d.symm]; simp only [one_apply, eq_comm]; split_ifs <;> simp
  show _ * _ = 1
  rw [this, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
theorem emb_mem_maximalCompact {k : GL (Fin n) (AdeleRingProduct K)} (h : k ∈ AdelicMaximalCompact₂ K (Fin n)) : emb n.le_succ k ∈ AdelicMaximalCompact₂ K (Fin (n + 1)) := by
  obtain ⟨⟨a, b⟩, c⟩ := mem_adelicMaximalCompact_iff.1 h
  exact mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => by rw [map_emb]; exact emb_mem_unitaryGroup (a w), fun w => by rw [map_emb]; exact emb_mem_unitaryGroup (b w)⟩,
    fun v => by rw [map_emb]; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K _ (c v)⟩
theorem wg_mul_prod_le_one {L M : ℕ} {h : G K n} (ne : wg L M h ≠ 0) :
    ∃ (b : GL (Fin (n + 1)) (AdeleRingProduct K)) (hb : b.val.IsUpperTriangular), ∃ κ ∈ AdelicMaximalCompact₂ K (Fin (n + 1)), jG (em n.le_succ h) = b * κ ∧
      (∀ (i : Fin n) v, ‖ev v (L : FiniteAdeles₄ K)‖ * ‖ev v (fu b hb i.castSucc).val‖ ≤ ‖ev v (fu b hb i.succ).val‖) ∧
      wg L M h * (∏ w : ArchimedeanPlaceSum K, ∏ i : Fin n, ar b w i ^ 0 * (1 + ar b w i) ^ M) *
        (∏ i : Fin n, abF (fu b hb i.castSucc) / abF (fu b hb i.succ)) ^ 0 ≤ 1 := by
  obtain ⟨t, U, Q, I⟩ := exists_adelicIwasawaDecomposition h
  have c : LocalDominanceCondition L h := by
    by_contra c; exact ne (if_neg c)
  have u := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni n.le_succ I.u
  have hb : (emb n.le_succ (jG U) * dg fun i => uI (t i)).val.IsUpperTriangular := fun a b (l : b < a) => by
    rw [Units.val_mul, SymplecticTransfer.diagonalGL_val, mul_diagonal, u a b l.le, one_apply_ne l.ne', zero_mul]
  have d : ∀ a, (emb n.le_succ (jG U) * dg fun i => uI (t i)).val a a = ideleToAdele (t a) := fun a => by
    rw [Units.val_mul, SymplecticTransfer.diagonalGL_val, mul_diagonal, u a a le_rfl, one_apply_eq, one_mul]; rfl
  refine ⟨_, hb, _, emb_mem_maximalCompact I.k, ?_, fun i v => ?_, ?_⟩
  · rw [UnitaryConverseTheorem.UnfoldingMajorants.adelicMatrix_upperLeftEmbedding, ← emb_diagonal_castSucc t I.l, ← jG_dI_eq_dg, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← I.e]
  · have f : ∀ a, (fu _ hb a).val = (t a).2.val := fun a => congrArg Prod.snd (d a)
    rw [f, f, I.f, I.f]; exact c i v
  · have q := one_le_Qh h
    simp only [ar, d, I.a, pow_zero, one_mul, mul_one, Finset.prod_pow, wg, if_pos c]
    exact (inv_mul_cancel₀ (by positivity)).le
theorem est {L : ℕ} (L0 : 0 < L) {Ω : Set (GF K (n + 1))} (hΩ : IsCompact Ω) (P : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∃ (M : ℕ) (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ (γ : GL (Fin n) K) (g : G K n), (em n.le_succ g).2 ∈ Ω →
      wg L M (rationalToAdelicGL₄ K _ γ * g) ≠ 0 → (∀ j, ∃ z : 𝓞 K, (z : K) = E * pv γ j) ∧
        wg L M (rationalToAdelicGL₄ K _ γ * g) * ht γ ^ P ≤ C * hI (em n.le_succ g) ^ B := by
  obtain ⟨D, D0, hD⟩ := exD hΩ
  have E0 := En_pos_of_pos (n := n) D0 L0
  have cE0 := finiteIdeleNorm_pos₂ (eU (K := K) _ E0)
  have cE1 : abF (eU (K := K) _ E0) ≤ 1 := finiteIdeleNorm_le_one _ fun v => by rw [norm_eval_natIdele]; exact nn_le v _
  refine ⟨MinorDenominator n D L, E0, e1 n (Fintype.card (ArchimedeanPlaceSum K)) 0 + e0 n * e4 K n P,
    2 ^ e4 K n P * (1 * ((abF (eU (K := K) _ E0)) ^ 4)⁻¹ ^ (0 * n * (Fintype.card (ArchimedeanPlaceSum K) + 1))) *
    c1 n ^ (e1 n (Fintype.card (ArchimedeanPlaceSum K)) 0 + e0 n * e4 K n P),
    (n + 1) * (e1 n (Fintype.card (ArchimedeanPlaceSum K)) 0 + e0 n * e4 K n P), ?_, fun γ g ha hne => ?_⟩
  · have := one_le_c1 n
    positivity
  obtain ⟨b, hb, κ, hκ, e', hs, hW'⟩ := wg_mul_prod_le_one hne
  rw [map_mul, em_rat] at e'
  have W0 := zero_le_wg L (e1 n (Fintype.card (ArchimedeanPlaceSum K)) 0 + e0 n * e4 K n P) (rationalToAdelicGL₄ K _ γ * g)
  generalize wg L _ (rationalToAdelicGL₄ K _ γ * g) = x at *
  generalize em n.le_succ g = a at *
  have fm := fin_main D0 L0 hD γ a ha hb hκ e' hs
  refine ⟨fun j => LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of fun v => ?_, ?_⟩
  · rw [map_mul, norm_mul]
    have e : ‖AdelicSymplecticBasics.toV v (MinorDenominator n D L : K)‖ = nn v (MinorDenominator n D L) := by rw [nn, ev_nat]
    have p : ‖AdelicSymplecticBasics.toV v (pv γ j)‖ ≤ rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) j.1 := minor_le ((eV v).comp (φK K)) γ j.1 j.2
    rw [e]
    exact (mul_le_mul_of_nonneg_left p (nn_pos v E0).le).trans (fm v j.1).2.1
  choose s hs' using ex_minor γ
  have hβ : 1 ≤ c1 n * hI a ^ (n + 1) := one_le_mul_of_one_le_of_one_le (one_le_c1 n) (one_le_pow₀ (one_le_hI a))
  have τ0 : ∀ (w : ArchimedeanPlaceSum K) (i : Fin (n + 1)), 0 < ‖eA w (b.val i i)‖ := fun w i =>
    norm_pos_iff.2 ((du b hb i).isUnit.map (eA w)).ne_zero
  have H1 := fun k w => arch γ a hb hκ e' w k
  have H2 : ∀ w : ArchimedeanPlaceSum K, rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) n = 1 := fun w => rh_Gm_eq_one _ γ
  have hd : ∀ w : ArchimedeanPlaceSum K, 1 ≤ dw w ∧ dw w ≤ 2 := fun w => by cases w <;> simp [dw]
  have hh := heart (d := dw) hd (τ := fun w i => ‖eA w (b.val i i)‖) τ0 (φ := fun i => abF (fu b hb i)) (fun i => finiteIdeleNorm_pos₂ _)
    (ρ := fun k w => rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) k)
    (ν := fun k w => ‖eA w (φK K (Units.mk0 _ (hs' k) : Kˣ))‖) hβ cE0 cE1 H1 H2
    (fun k w => norm_pos_iff.2 (((Units.mk0 _ (hs' k) : Kˣ).isUnit.map ((eA w).comp (φK K))).ne_zero))
    (fun k w => minor_le ((eA w).comp (φK K)) γ k (s k))
    (fun k => F1 hb E0 fun v => (fm v k).1)
    (fun k => F2 hb E0 (Units.mk0 _ (hs' k)) fun v => by
      have p : ‖AdelicSymplecticBasics.toV v (lowerRowsMinor (gt γ).val k (s k))‖ ≤ rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) k := minor_le ((eV v).comp (φK K)) γ k (s k)
      exact (mul_le_mul_of_nonneg_left p (nn_pos v E0).le).trans (fm v k).2.2)
    W0 hW'
  have fl := final (n := n) (e2 := e0 n * e4 K n P) (one_le_rootRatioProduct τ0) hβ cE0 W0 zero_le_one hh
  have Qb : 1 ≤ RootRatioProduct (fun (w : ArchimedeanPlaceSum K) (i : Fin (n + 1)) => ‖eA w (b.val i i)‖) * (c1 n * hI a ^ (n + 1)) :=
    one_le_mul_of_one_le_of_one_le (one_le_rootRatioProduct τ0) hβ
  have hl := ht_le γ (one_le_pow₀ Qb (n := e0 n)) (fun w k => rho_le (ρ := fun k w => rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) k) τ0 hβ H1 H2 k w) P
  rw [mul_pow, ← pow_mul] at hl
  obtain ⟨X, hX⟩ : ∃ X, X = (RootRatioProduct (fun (w : ArchimedeanPlaceSum K) (i : Fin (n + 1)) => ‖eA w (b.val i i)‖) * (c1 n * hI a ^ (n + 1))) ^
    (e0 n * (Fintype.card (ArchimedeanPlaceSum K) * Fintype.card (LowerMinorIndex n) * P)) := ⟨_, rfl⟩
  rw [← hX] at hl
  have e2e : e0 n * e4 K n P = e0 n * (Fintype.card (ArchimedeanPlaceSum K) * Fintype.card (LowerMinorIndex n) * P) := rfl
  rw [e2e, ← hX] at fl
  have t0 : (0 : ℝ) < 2 ^ e4 K n P := by positivity
  calc x * ht γ ^ P ≤ x * (2 ^ e4 K n P * X) := mul_le_mul_of_nonneg_left hl W0
    _ = 2 ^ e4 K n P * (x * X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left fl t0.le
    _ = _ := by rw [← e2e, mul_pow (c1 n), ← pow_mul]; ring
theorem height_embed_inverseTranspose_le (g : G K n) : hI (em n.le_succ (iT g)) ≤ 3 * hI g := by
  have one : ‖(1 : ArchimedeanCompletionProduct K)‖ ≤ 1 := max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by simp)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by simp)
  have k : ∀ g : G K n, nI (em n.le_succ (iT g)) ≤ hI g⁻¹ := fun g => archimedeanNorm_le_of_entryBound (fun a b => by
    show ‖((jG _).val a b).1‖ ≤ _
    rw [UnitaryConverseTheorem.UnfoldingMajorants.adelicMatrix_upperLeftEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    have := one_le_hI g⁻¹
    split_ifs
    · exact archimedeanEntryBound_height g⁻¹ _ _
    · rw [one_apply]; split_ifs
      · exact one.trans this
      · simp; linarith) (by linarith [one_le_hI g⁻¹])
  have a := k g
  have b := k g⁻¹
  have iv : hI g⁻¹ = hI g := by rw [hI, hI, inv_inv]; ring
  rw [inv_inv, RankinSelbergTheory.adelicInvTranspose_inv, map_inv] at b
  rw [hI]; linarith [one_le_hI g]
theorem tsum_wg_le_hI_pow {L : ℕ} (L0 : 0 < L) {Ω : Set (GF K n)} (hΩ : IsCompact Ω) : ∃ (M B : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (β : GL (Fin n) K) (g : G K n), g.2 ∈ Ω → ∑' q : AuxiliarySpace₂ K n, ENNReal.ofReal (wg L M (rationalToAdelicGL₄ K _ q.out * iT (rationalToAdelicGL₄ K _ β * g))) ≤
      ENNReal.ofReal (C * hI g ^ B) := by
  have cc : Continuous fun x : GF K n => (em n.le_succ (iT ((1, x) : G K n))).2 :=
    ((UnitaryConverseTheorem.UnfoldingMajorants.em_cont _).comp (RankinSelbergTheory.continuous_adelicInvTranspose.comp (Continuous.prodMk_right _))).snd
  obtain ⟨E, E0, M, C, B, C0, h⟩ := est L0 (hΩ.image cc) (Module.finrank ℚ K + 1)
  have ts := tt_sum (K := K) (n := n) E0 (Nat.lt_succ_self _)
  have T0 : 0 ≤ ∑' q, tt (K := K) (n := n) E (Module.finrank ℚ K + 1) q := tsum_nonneg (tt_nonneg (K := K) (n := n) E (Module.finrank ℚ K + 1))
  refine ⟨M, B, C * 3 ^ B * ∑' q, tt (K := K) (n := n) E (Module.finrank ℚ K + 1) q, by positivity, fun β g hg => ?_⟩
  have g1 := one_le_hI g
  have b : ∀ q : AuxiliarySpace₂ K n, wg L M (rationalToAdelicGL₄ K _ q.out * iT g) ≤ C * (3 * hI g) ^ B * tt E (Module.finrank ℚ K + 1) q := fun q => by
    by_cases e : wg L M (rationalToAdelicGL₄ K _ q.out * iT g) = 0
    · rw [e]; exact mul_nonneg (by positivity) (tt_nonneg E _ q)
    obtain ⟨i, l⟩ := h q.out (iT g) ⟨g.2, hg, Units.ext (Matrix.ext fun a b => by
      show ((jG (em n.le_succ (iT ((1, g.2) : G K n)))).val a b).2 = ((jG (em n.le_succ (iT g))).val a b).2
      rw [UnitaryConverseTheorem.UnfoldingMajorants.adelicMatrix_upperLeftEmbedding, UnitaryConverseTheorem.UnfoldingMajorants.adelicMatrix_upperLeftEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
      split_ifs <;> rfl)⟩ e
    have ht0 : 0 < ht q.out := by linarith [one_le_ht q.out]
    rw [tt, if_pos i, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact l.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_hI (em n.le_succ (iT g))]) (height_embed_inverseTranspose_le g) _) C0)
  let σ : AuxiliarySpace₂ K n → AuxiliarySpace₂ K n := fun q => Quotient.mk _ (q.out * RankinSelbergTheory.rationalInverseTranspose β)
  have inj : Function.Injective σ := fun q q' e => by
    have := QuotientGroup.rightRel_apply.1 (Quotient.exact e)
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa [mul_assoc] using this))
  have e : ∀ q : AuxiliarySpace₂ K n, wg L M (rationalToAdelicGL₄ K _ q.out * iT (rationalToAdelicGL₄ K _ β * g)) = wg L M (rationalToAdelicGL₄ K _ (σ q).out * iT g) := fun q => by
    have m := QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq (σ q)))
    rw [← wg_mul_left_of_uniT L M (UnitaryConverseTheorem.UnfoldingMajorants.uni_rat ⟨_, m, rfl⟩) (rationalToAdelicGL₄ K _ (σ q).out * iT g), RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.iT_ratG]
    simp [mul_assoc]
  simp only [e]
  refine (ENNReal.tsum_comp_le_tsum_of_injective inj fun q => ENNReal.ofReal (wg L M (rationalToAdelicGL₄ K _ q.out * iT g))).trans
    ((ENNReal.tsum_le_tsum fun q => ENNReal.ofReal_le_ofReal (b q)).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (by positivity) (tt_nonneg E _ q)) (ts.mul_left _), tsum_mul_left]
  exact le_of_eq (congrArg _ (by ring))
end
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open SymplecticTransfer (UniT supA dg qv tμ IntegralGLSubgroup)
open UnitaryConverseTheorem.Cp.C4 (ArchimedeanPlaceSum eA RootRatioProduct nn eU dw)
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ}
def al (t : Fin (n + 1) → IdeleGroup₃ K) (i : Fin n) : AdeleRingProduct K := ideleToAdele (t i.castSucc * (t i.succ)⁻¹)
theorem archimedeanEntryBound_one_of_mem_maximalCompact {Q : G K n} (h : jG Q ∈ AdelicMaximalCompact₂ K (Fin n)) : ArchimedeanEntriesBounded 1 (adelicMatrixHom₂ Q) := fun a b =>
  by
  have := UnitaryConverseTheorem.Cp.C4.archimedeanNorm_le_one_of_mem_maximalCompact h
  rw [LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self] at this
  exact (UnitaryConverseTheorem.Cp.C4.norm_entry_le_nI Q a b).trans this
theorem hasFiniteDenominator_one_of_mem_maximalCompact {Q : G K n} (h : jG Q ∈ AdelicMaximalCompact₂ K (Fin n)) : EF 1 (adelicMatrixHom₂ Q) := fun a b v => by
  rw [Nat.cast_one, one_mul]
  exact (SymplecticTransfer.mem_integralGLSubgroup.1 ((mem_adelicMaximalCompact_iff.1 h).2 v)).1 a b
theorem nrm_one : ‖(1 : ArchimedeanCompletionProduct K)‖ ≤ 1 := max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by simp)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by simp)
theorem exists_rootElement_conj_diagonal {A : Type} [CommRing A] (i i' : Fin n) (h : i'.val = i + 1) (x : A) : ∃ e : GL (Fin n) A,
    (e⁻¹).val = 1 - x • single i i' 1 ∧ ∀ d : Fin n → Aˣ, UniT (dg d * e * (dg d)⁻¹) ∧
      supA (dg d * e * (dg d)⁻¹).val = (d i).val * ((d i')⁻¹).val * x := by
  have ne : i' ≠ i := fun e => by rw [e] at h; omega
  let E : Matrix (Fin n) (Fin n) A := single i i' 1
  have EE : E * E = 0 := single_mul_single_of_ne _ _ _ _ ne _
  let e : GL (Fin n) A := ⟨1 + x • E, 1 - x • E, by simp [mul_sub, add_mul, EE], by simp [mul_add, sub_mul, EE]⟩
  have ue : UniT e := fun a b l => by
    show (1 + x • E) a b = _
    rw [Matrix.add_apply, Matrix.smul_apply, show E a b = 0 from single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩
      rw [Fin.le_def] at l; omega), smul_zero, add_zero]
  refine ⟨e, rfl, fun d => ⟨ue.conj_diagonalGL d, ?_⟩⟩
  rw [SymplecticTransfer.superdiagonalSum_fin, Finset.sum_eq_single i (fun a _ l => Finset.sum_eq_zero fun b _ => ?_) (by simp),
    Finset.sum_eq_single i' (fun b _ l => if_neg fun e => l (Fin.ext (e.trans h.symm))) (by simp), if_pos h, SymplecticTransfer.diagonalGL_conj_val]
  · show _ * (1 + x • E) i i' * _ = _
    rw [Matrix.add_apply, one_apply_ne ne.symm]
    simp only [E, Matrix.smul_apply, single_apply_same, smul_eq_mul, mul_one, zero_add]
    exact mul_right_comm _ _ _
  · split_ifs with c
    · rw [SymplecticTransfer.diagonalGL_conj_val]
      show _ * (1 + x • E) a b * _ = _
      rw [Matrix.add_apply, one_apply_ne (fun e => by rw [e] at c; omega), Matrix.smul_apply,
        show E a b = 0 from single_apply_of_ne _ _ _ _ _ fun e => l e.1.symm]
      simp
    · rfl
theorem exists_nilpotent_unipotent_simpleRoot {z : G K n} {t U Q} (I : IsAdelicIwasawaDecomposition z t U Q) (i : Fin n) (h : i.val + 1 < n) : ∃ R : AdelicMatrix₂ K n, ArchimedeanEntriesBounded (n * n) R ∧ EF 1 R ∧ R * R = 0 ∧
    ∀ x : AdeleRingProduct K, ∃ k u : G K n, z * k = u * z ∧ UniT (jG u) ∧ supA (jG u).val = al t i * x ∧ adelicMatrixHom₂ k⁻¹ = 1 - x • R := by
  let i' : Fin n := ⟨i + 1, h⟩
  have ne : i' ≠ i := fun e => by simpa [i'] using congrArg Fin.val e
  have k' : jG Q⁻¹ ∈ AdelicMaximalCompact₂ K (Fin n) := by rw [map_inv]; exact inv_mem I.k
  have qq : adelicMatrixHom₂ Q * adelicMatrixHom₂ Q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have qq' : adelicMatrixHom₂ Q⁻¹ * adelicMatrixHom₂ Q = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have H := exists_rootElement_conj_diagonal (A := AdeleRingProduct K) i i' rfl
  have EE : (single i i' 1 : AdelicMatrix₂ K n) * single i i' 1 = 0 := single_mul_single_of_ne _ _ _ _ ne _
  have a1 : ArchimedeanEntriesBounded 1 (single i i' 1 : AdelicMatrix₂ K n) := fun a b => by
    rw [single_apply]; split_ifs
    · exact nrm_one
    · simp
  have a2 : EF 1 (single i i' 1 : AdelicMatrix₂ K n) := fun a b => by
    rw [single_apply]; split_ifs <;> simp [one_mem, zero_mem]
  generalize (single i i' 1 : AdelicMatrix₂ K n) = E at *
  have a3 := ((archimedeanEntryBound_one_of_mem_maximalCompact k').mul a1).mul (archimedeanEntryBound_one_of_mem_maximalCompact I.k)
  simp only [mul_one] at a3
  have a4 := ((hasFiniteDenominator_one_of_mem_maximalCompact k').mul a2).mul (hasFiniteDenominator_one_of_mem_maximalCompact I.k)
  simp only [mul_one] at a4
  refine ⟨_, a3, a4, ?_, fun x => ?_⟩
  · calc _ = adelicMatrixHom₂ Q⁻¹ * (E * (adelicMatrixHom₂ Q * adelicMatrixHom₂ Q⁻¹) * E) * adelicMatrixHom₂ Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [qq, Matrix.mul_one, EE, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨e, e1, e2⟩ := H x
  obtain ⟨uc, sc⟩ := e2 fun i : Fin n => uI (t i.castSucc)
  have ej : jG (U * (dI (fun i => t i.castSucc) * tG e * (dI fun i => t i.castSucc)⁻¹) * U⁻¹) =
      jG U * ((dg fun i : Fin n => uI (t i.castSucc)) * e * (dg fun i : Fin n => uI (t i.castSucc))⁻¹) * (jG U)⁻¹ := by
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, jG_dI_eq_dg, jG_tG_eq_self]
  refine ⟨Q⁻¹ * tG e * Q, U * (dI (fun i => t i.castSucc) * tG e * (dI fun i => t i.castSucc)⁻¹) * U⁻¹, ?_, ?_, ?_, ?_⟩
  · have := I.e
    generalize dI (fun i => t i.castSucc) = T at *
    generalize tG e = e' at *
    rw [this]; group
  · rw [ej]; exact (I.u.mul uc).mul I.u.inv
  · rw [ej, SymplecticTransfer.superdiagonalSum_mul (I.u.mul uc) I.u.inv, SymplecticTransfer.superdiagonalSum_mul I.u uc, SymplecticTransfer.superdiagonalSum_inv I.u, add_neg_cancel_comm, sc, al, map_mul, ← map_inv]
    exact congrArg (· * x) rfl
  · have : adelicMatrixHom₂ (tG e)⁻¹ = 1 - x • E := by
      rw [← e1, show adelicMatrixHom₂ (tG e)⁻¹ = (jG (tG e)⁻¹).val from rfl, map_inv, jG_tG_eq_self]
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, map_mul, map_mul, this, sub_mul, mul_sub, one_mul, qq', smul_mul_assoc,
      mul_smul_comm, Matrix.mul_assoc]
theorem last_torusCoord_norm_le_and_mem {z : G K n} {t U Q} (I : IsAdelicIwasawaDecomposition z t U Q) (i : Fin n) (h : ¬ i.val + 1 < n) :
    ‖(al t i).1‖ ≤ n * ‖inf (eL _ n ᵥ* adelicMatrixHom₂ z)‖ ∧ ∀ L, Lev L (eL _ n ᵥ* adelicMatrixHom₂ z) → (L : FiniteAdeles₄ K) * (al t i).2 ∈ IntegralFiniteAdeles₃ K := by
  have k' : jG Q⁻¹ ∈ AdelicMaximalCompact₂ K (Fin n) := by rw [map_inv]; exact inv_mem I.k
  have hi : i.val + 1 = n := by omega
  have e0 : eL (AdeleRingProduct K) n = Pi.single i 1 := funext fun a => by
    simp only [eL, Pi.single_apply, Fin.ext_iff]; congr 1; exact propext (by omega)
  have e : ((of fun _ : Fin n => eL _ n ᵥ* adelicMatrixHom₂ z : AdelicMatrix₂ K n) * adelicMatrixHom₂ Q⁻¹) i i = al t i := by
    show (eL _ n ᵥ* adelicMatrixHom₂ z ᵥ* adelicMatrixHom₂ Q⁻¹) i = _
    rw [vecMul_vecMul, ← map_mul, I.e, mul_inv_cancel_right, map_mul, e0, single_one_vecMul]
    show ((jG U).val * (jG (dI fun i => t i.castSucc)).val) i i = _
    rw [jG_dI_eq_dg, SymplecticTransfer.diagonalGL_val, mul_diagonal, I.u i i le_rfl, one_apply_eq, one_mul, al, show i.succ = Fin.last n from Fin.ext hi, I.l]
    simp [uI]
  rw [← e]
  refine ⟨by simpa using ArchimedeanEntriesBounded.mul (h := ‖inf (eL _ n ᵥ* adelicMatrixHom₂ z)‖) (Y := of fun _ : Fin n => eL _ n ᵥ* adelicMatrixHom₂ z) (fun a b => norm_le_pi_norm (inf (eL _ n ᵥ* adelicMatrixHom₂ z)) b) (archimedeanEntryBound_one_of_mem_maximalCompact k') i i,
    fun L l => by simpa using EF.mul (D := L) (Y := of fun _ : Fin n => eL _ n ᵥ* adelicMatrixHom₂ z) (fun a b => l b) (hasFiniteDenominator_one_of_mem_maximalCompact k') i i⟩
theorem mk_sub (Y Y' : AdelicMatrix₂ K n) (v w) (x : AdeleRingProduct K) : mk Y v w - x • mk Y' 0 0 = mk (Y - x • Y') v w := funext fun i => by
  rcases i with ⟨r, s⟩ | r | r <;> simp [mk]
theorem mk_v (Y : AdelicMatrix₂ K n) (v w) : ‖inf v‖ ≤ ‖inf (mk Y v w)‖ ∧ ∀ L, Lev L (mk Y v w) → Lev L v :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => norm_le_pi_norm (inf (mk Y v w)) (.inr (.inl r)), fun L l r => l (.inr (.inl r))⟩
theorem mk_w (Y : AdelicMatrix₂ K n) (v w) : ‖inf w‖ ≤ ‖inf (mk Y v w)‖ ∧ ∀ L, Lev L (mk Y v w) → Lev L w :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => norm_le_pi_norm (inf (mk Y v w)) (.inr (.inr r)), fun L l r => l (.inr (.inr r))⟩
theorem mk_cont (v w) : Continuous fun Y : AdelicMatrix₂ K n => mk Y v w := continuous_pi fun i => by
  rcases i with ⟨r, s⟩ | r | r
  · exact continuous_id.matrix_elem r s
  all_goals exact continuous_const
theorem nil {c : ℝ} (c0 : 0 ≤ c) {φ : AdelicMatrix₂ K n → AdelicMatrix₂ K n} (h0 : Continuous φ) (h1 : ∀ (x : AdeleRingProduct K) Y, φ (Y - x • φ Y) = φ Y)
    (h2 : ∀ h Y, ArchimedeanEntriesBounded h Y → ArchimedeanEntriesBounded (c * h) (φ Y)) (h3 : ∀ L Y, EF L Y → EF L (φ Y)) :
    Nil c fun p : X (AdeleRingProduct K) n => mk (φ (mt p)) 0 0 where
  cont := (mk_cont 0 0).comp (h0.comp (continuous_matrix fun a b => continuous_apply _))
  sq x p := congrArg (mk · 0 0) (h1 x (mt p))
  nrm p := (h2 _ _ fun a b => norm_le_pi_norm (inf p) (.inl (a, b))).le (by positivity)
  lev L p l := (h3 L _ fun a b => l (.inl (a, b))).lev
def fk (κ : GL (Fin n) K → ℂ) (Ψ : X (AdeleRingProduct K) n → ℂ) (v w : Fin n → AdeleRingProduct K) : Fa K n := fun a Y => κ a * Ψ (mk Y v w)
def Kap (κ : GL (Fin n) K → ℂ) : Prop := (∀ a, ‖κ a‖ ≤ 1) ∧ ∀ γ, UniT γ → ∀ a, κ (γ * a) = κ a ∧ κ (a * RankinSelbergTheory.rationalInverseTranspose γ) = κ a
theorem Kap.inv {κ} (h : Kap κ) (Ψ : X (AdeleRingProduct K) n → ℂ) (v w) : Inv (fk κ Ψ v w) := fun γ u a =>
  ⟨funext fun Y => by rw [fk, (h.2 γ u a).1, fk], funext fun Y => by rw [fk, (h.2 γ u a).2, fk]⟩
theorem ok_fk_of_bd {κ} (h : ∀ a, ‖κ a‖ ≤ 1) {Ψ : X (AdeleRingProduct K) n → ℂ} {v w} {L N m : ℕ} {C x : ℝ} (c : Continuous Ψ) (b : Bd L (N + m : ℕ) C Ψ)
    (x0 : 0 ≤ x) (hx : ∀ Y, x ≤ ‖inf (mk Y v w)‖) : Ok L N (C * ((1 + x) ^ m)⁻¹) (fk κ Ψ v w) := by
  have C0 := b.nonneg
  refine ⟨fun a => continuous_const.mul (c.comp (mk_cont v w)), by positivity, fun a Y => ?_⟩
  rw [fk, norm_mul, mul_assoc]
  refine (mul_le_of_le_one_left (norm_nonneg _) (h a)).trans ((b.le _).trans (mul_le_mul_of_nonneg_left ?_ C0))
  rw [wt]
  split_ifs with l
  · rw [w0, wt, if_pos (hasFiniteDenominator_of_level_mk l).lev, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
      Real.rpow_natCast, ← mul_inv, pow_add, mul_comm]
    have := (archimedeanEntryBound_norm_inf_mk Y v w).le (norm_nonneg _)
    have := hx Y
    gcongr
  · exact mul_nonneg (by positivity) (RankinSelbergTheory.wt_nonneg _ _ _)
def el (κ : GL (Fin n) K → ℂ) (z y : G K n) (Ψ : X (AdeleRingProduct K) n → ℂ) : ℂ := ell (fk κ Ψ (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) z y
def Alt (κ : GL (Fin n) K → ℂ) (z y : G K n) (α : AdeleRingProduct K) : Prop :=
  (∃ Λ, Nil (n * (n * n)) Λ ∧ ∀ Ψ x, el κ z y (fun p => Ψ (p - x • Λ p)) = χK K (α * x) * el κ z y Ψ) ∨
  ∃ x, 0 ≤ x ∧ ‖α.1‖ ≤ n * x ∧ ∀ Y, x ≤ ‖inf (mk Y (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y))‖ ∧
    ∀ L, Lev L (mk Y (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) → (L : FiniteAdeles₄ K) * α.2 ∈ IntegralFiniteAdeles₃ K
theorem alt_l {κ} (h : Kap κ) {z : G K n} {t U Q} (I : IsAdelicIwasawaDecomposition z t U Q) (y i) : Alt κ z y (al t i) := by
  by_cases c : i.val + 1 < n
  · obtain ⟨R, a, f, r, H⟩ := exists_nilpotent_unipotent_simpleRoot I i c
    refine .inl ⟨_, nil (φ := fun Y => R * Y) (by positivity) (by fun_prop) (fun x Y => by simp [mul_sub, ← Matrix.mul_assoc, r])
      (fun h Y b => by simpa [mul_assoc] using a.mul b) (fun L Y b => by simpa using f.mul b), fun Ψ x => ?_⟩
    obtain ⟨k, u, e, hu, s, v⟩ := H x
    rw [el, el, ← s, ← ell_l (h.inv _ _ _) hu, ← e, ell_mul_right, v]
    congr 1; funext a Y
    simp only [fk, mk_sub, sub_mul, one_mul, smul_mul_assoc]; rfl
  · obtain ⟨a, b⟩ := last_torusCoord_norm_le_and_mem I i c
    exact .inr ⟨_, norm_nonneg _, a, fun Y => ⟨(mk_v Y _ _).1, fun L l => b L ((mk_v Y _ _).2 L l)⟩⟩
theorem alt_r {κ} (h : Kap κ) {y : G K n} {t U Q} (I : IsAdelicIwasawaDecomposition y t U Q) (z i) : Alt κ z y (al t i) := by
  by_cases c : i.val + 1 < n
  · obtain ⟨R, a, f, r, H⟩ := exists_nilpotent_unipotent_simpleRoot I i c
    refine .inl ⟨_, nil (φ := fun Y => Y * Rᵀ) (by positivity) (by fun_prop)
      (fun x Y => by simp [sub_mul, Matrix.mul_assoc, ← transpose_mul, r])
      (fun h Y b => by simpa [mul_assoc, mul_comm h] using b.mul (Y' := Rᵀ) fun r s => a s r)
      (fun L Y b => by simpa using b.mul (Y' := Rᵀ) fun r s => f s r), fun Ψ x => ?_⟩
    obtain ⟨k, u, e, hu, s, v⟩ := H x
    rw [el, el, ← s, ← ell_r (h.inv _ _ _) hu, ← e, ell_rk, RankinSelbergTheory.vG_iT_eq_transpose, v]
    congr 1; funext a Y
    simp only [fk, mk_sub, mul_sub, mul_one, mul_smul_comm, transpose_sub, transpose_one, transpose_smul]; rfl
  · obtain ⟨a, b⟩ := last_torusCoord_norm_le_and_mem I i c
    exact .inr ⟨_, norm_nonneg _, a, fun Y => ⟨(mk_w Y _ _).1, fun L l => b L ((mk_w Y _ _).2 L l)⟩⟩
theorem Alt.fin {N₀ : ℕ} (h0 : ∀ y : FiniteAdeles₄ K, (∀ u ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (u * y) = 1) → (N₀ : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K) {κ} {z y : G K n} {α}
    (h : Alt κ z y α) {L m N M Φ} (hΦ : IsSchwartzBruhatWithBounds L m N M Φ) (ne : el κ z y Φ ≠ 0) : ((N₀ * (L * L) : ℕ) : FiniteAdeles₄ K) * α.2 ∈ IntegralFiniteAdeles₃ K := by
  rcases h with ⟨Λ, a, b⟩ | ⟨x, -, -, b⟩
  · have := h0 _ (oscillation_bound_finite_difference a hΦ b ne)
    push_cast; rwa [mul_assoc]
  · obtain ⟨Y, hY⟩ : ∃ Y, Φ (mk Y (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) ≠ 0 := by
      by_contra c
      push Not at c
      exact ne (by simp [el, ell, PartialWhittakerCoefficient, RationalSumKernel, fk, c])
    convert mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) (N₀ * L)) ((b Y).2 L (hΦ.1 _ hY)) using 1
    push_cast; ring
def cA (n m N : ℕ) : ℝ := cO (n * (n * n)) m N + (1 + n) ^ m
theorem cO_nonneg {c : ℝ} (h : 0 ≤ c) (m N) : 0 ≤ cO c m N := by unfold cO; positivity
theorem Alt.arch {κ} (hκ : ∀ a, ‖κ a‖ ≤ 1) {z y : G K n} {α} (h : Alt κ z y α) {L m N : ℕ} {M Θ Φ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex n) < N)
    (hΦ : IsSchwartzBruhatWithBounds L m (N + m) M Φ) (c : Continuous Φ) (b : Bd L (N + m : ℕ) M Φ) (Θ0 : 0 ≤ Θ)
    (hΘ : ∀ C f, Ok L N C f → ‖ell f z y‖ ≤ C * Θ) : ‖el κ z y Φ‖ * (1 + ‖α.1‖) ^ m ≤ cA n m N * (M * Θ) := by
  have M0 := b.nonneg
  have o := cO_nonneg (c := n * (n * n)) (by positivity) m N
  rcases h with ⟨Λ, a, e⟩ | ⟨x, x0, a, e⟩
  · have ok : ∀ Ψ C, Continuous Ψ → Bd L N C Ψ → Ok L N C (fk κ Ψ (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) := fun Ψ C c b => by
      simpa using ok_fk_of_bd (m := 0) hκ c b le_rfl fun Y => norm_nonneg _
    refine (osc (ℓ := el κ z y) a (by positivity) hΦ c ⟨fun Ψ Ψ' C C' c c' b b' => ?_, fun Ψ C c b => hΘ _ _ (ok Ψ C c b)⟩ Θ0 e).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    have := ell_add L0 hN (ok _ _ c' b') (ok _ _ c b) (-1) z y
    unfold el
    rw [← neg_add_eq_sub (ell _ _ _), ← neg_one_mul (ell _ _ _), ← this]
    congr 1; funext a Y; simp only [fk, Pi.sub_apply]; ring
  · have := hΘ _ _ (ok_fk_of_bd hκ c b x0 fun Y => (e Y).1)
    have l : (1 + ‖α.1‖) ^ m ≤ (1 + n) ^ m * (1 + x) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) _
    calc _ ≤ M * ((1 + x) ^ m)⁻¹ * Θ * ((1 + n) ^ m * (1 + x) ^ m) := mul_le_mul this l (by positivity) (by positivity)
      _ = (1 + n) ^ m * (M * Θ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left o) (by positivity)
theorem localDominanceCondition_of_iwasawa {z : G K n} {t U Q} (I : IsAdelicIwasawaDecomposition z t U Q) {L : ℕ} (h : ∀ i, (L : FiniteAdeles₄ K) * (al t i).2 ∈ IntegralFiniteAdeles₃ K) : LocalDominanceCondition L z := fun i v => by
  have a := h i v
  rw [show (al t i).2 = (t i.castSucc).2.val * ((t i.succ).2⁻¹).val from rfl, map_mul, map_mul, norm_mul, norm_mul, ← mul_assoc] at a
  have r : ‖ev v ((t i.succ).2⁻¹).val‖ = ‖ev v (t i.succ).2.val‖⁻¹ := eq_inv_of_mul_eq_one_right (nrm_mul_inv _ v)
  rw [r, I.f, I.f, ← div_eq_mul_inv, div_le_one (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _)] at a
  exact a
theorem q_of {z : G K n} {t U Q} (I : IsAdelicIwasawaDecomposition z t U Q) {S B : ℝ} {k : ℕ} (S0 : 0 ≤ S) (h0 : S ≤ B)
    (h : ∀ i, S * (1 + ‖(al t i).1‖) ^ (n * Fintype.card (ArchimedeanPlaceSum K) * k) ≤ B) : S * ArchimedeanTorusHeight z ^ k ≤ B := by
  rcases isEmpty_or_nonempty (Fin n) with e | e
  · simpa [ArchimedeanTorusHeight, RootRatioProduct] using h0
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖(al t i).1‖
  refine le_trans (mul_le_mul_of_nonneg_left ?_ S0) (h i)
  rw [pow_mul]
  refine pow_le_pow_left₀ (by linarith [one_le_Qh z]) ?_ _
  refine (Finset.prod_le_prod₀ (g := fun _ => ∏ _a : Fin n, (1 + ‖(al t i).1‖))
    (fun w _ => Finset.prod_nonneg fun a _ => zero_le_one.trans (UnitaryConverseTheorem.Cp.C4.fac_one (τA_pos z) w a)) fun w _ =>
    Finset.prod_le_prod₀ (fun a _ => zero_le_one.trans (UnitaryConverseTheorem.Cp.C4.fac_one (τA_pos z) w a)) fun a _ => ?_).trans (by simp [pow_mul])
  have : τA z w a.castSucc / τA z w a.succ = ‖eA w (al t a)‖ := by
    have p := τA_pos z w a.succ
    rw [div_eq_iff p.ne', ← I.a, ← I.a, ← norm_mul, ← map_mul, al, ← map_mul, inv_mul_cancel_right]
  rw [this]
  linarith [UnitaryConverseTheorem.Cp.C4.norm_eA_le w (al t a), hi a]
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open SymplecticTransfer (UniT supA dg qv tμ IntegralGLSubgroup)
open UnitaryConverseTheorem.Cp.C4 (ArchimedeanPlaceSum eA RootRatioProduct nn eU dw)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ColumnRadicalFundamentalDomain νV sA)
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ}
def PairHeightBound (c : ℝ) (z y : G K n) : ℝ := (c * (ArchimedeanTorusHeight z * ArchimedeanTorusHeight y) ^ (eS K n + 1)) ^ (2 * n + 1)
theorem Yh_swap (c : ℝ) (z y : G K n) : PairHeightBound c z y = PairHeightBound c y z := by rw [PairHeightBound, PairHeightBound, mul_comm (ArchimedeanTorusHeight z)]
theorem pair {L : ℕ} (L0 : 0 < L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (z y : G K n) t U Q, IsAdelicIwasawaDecomposition z t U Q → LocalDominanceCondition L z → LocalDominanceCondition L y → ad z * ad y = 1 →
    ArchimedeanTorusHeight z * ArchimedeanTorusHeight y ≤ PairHeightBound c z y ∧ (ad z)⁻¹ ≤ PairHeightBound c z y ∧ ∀ i : Fin n, abI (t i.castSucc) ≤ PairHeightBound c z y ∧ (abI (t i.castSucc))⁻¹ ≤ PairHeightBound c z y := by
  obtain ⟨c, c1, hc⟩ := size (K := K) (n := n) L0
  refine ⟨c, c1, fun z y t U Q I a b e => ?_⟩
  obtain ⟨t', U', Q', I'⟩ := exists_adelicIwasawaDecomposition y
  have q1 := one_le_Qh z
  have q2 := one_le_Qh y
  have q : 1 ≤ ArchimedeanTorusHeight z * ArchimedeanTorusHeight y := one_le_mul_of_one_le_of_one_le q1 q2
  have k : ∀ x, 1 ≤ x → x ≤ ArchimedeanTorusHeight z * ArchimedeanTorusHeight y → c * x ^ eS K n ≤ c * (ArchimedeanTorusHeight z * ArchimedeanTorusHeight y) ^ (eS K n + 1) := fun x x1 x2 =>
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) x2 _).trans (pow_le_pow_right₀ q (by omega))) (by linarith)
  have s1 := fun i => (hc z t U Q I a i).trans (k _ q1 (by nlinarith))
  have s2 := fun i => (hc y t' U' Q' I' b i).trans (k _ q2 (by nlinarith))
  have r : ArchimedeanTorusHeight z * ArchimedeanTorusHeight y ≤ c * (ArchimedeanTorusHeight z * ArchimedeanTorusHeight y) ^ (eS K n + 1) :=
    (le_self_pow₀ q (by omega)).trans (le_mul_of_one_le_left (by positivity) c1)
  unfold PairHeightBound
  generalize c * (ArchimedeanTorusHeight z * ArchimedeanTorusHeight y) ^ (eS K n + 1) = P at *
  have P1 : 1 ≤ P := q.trans r
  have p1 : P ≤ P ^ (2 * n + 1) := le_self_pow₀ P1 (by omega)
  have d : ad y ≤ P ^ n := by
    rw [I'.ad]
    exact (Finset.prod_le_prod₀ (fun i _ => (ideleNorm_pos₂ _).le) fun i _ => s2 _).trans (by simp)
  refine ⟨r.trans p1, ?_, fun i => ⟨(s1 _).trans p1, ?_⟩⟩
  · rw [← eq_inv_of_mul_eq_one_right e]; exact d.trans (pow_le_pow_right₀ P1 (by omega))
  · rw [I.ad, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc] at e
    rw [← eq_inv_of_mul_eq_one_right e]
    have : ∏ a ∈ Finset.univ.erase i, abI (t a.castSucc) ≤ P ^ n :=
      (Finset.prod_le_prod₀ (fun i _ => (ideleNorm_pos₂ _).le) fun i _ => s1 _).trans (by
        rw [Finset.prod_const]; exact pow_le_pow_right₀ P1 ((Finset.card_le_univ _).trans (by simp)))
    calc _ ≤ P ^ n * P ^ n := mul_le_mul this d (RankinSelbergTheory.ad_pos _).le (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ P1 (by omega)
theorem pointwise_pairHeightBound (hS : SchwartzBruhatCalculus) {L : ℕ} (L0 : 0 < L) : ∃ (L' : ℕ) (c : ℝ), 0 < L' ∧ ∀ k : ℕ, ∃ (m N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ κ M Φ (z y : G K n) t U Q, Kap κ → IsSchwartzBruhatWithBounds L m N M Φ → IsAdelicIwasawaDecomposition z t U Q → ad z * ad y = 1 → el κ z y Φ ≠ 0 → LocalDominanceCondition L' z ∧ LocalDominanceCondition L' y ∧
      ArchimedeanTorusHeight z * ArchimedeanTorusHeight y ≤ PairHeightBound c z y ∧ (ad z)⁻¹ ≤ PairHeightBound c z y ∧ (∀ i : Fin n, abI (t i.castSucc) ≤ PairHeightBound c z y ∧ (abI (t i.castSucc))⁻¹ ≤ PairHeightBound c z y) ∧
      ‖el κ z y Φ‖ * PairHeightBound c z y ^ k ≤ C * M := by
  obtain ⟨N₀, N0, h0⟩ := RankinSelbergTheory.D.exists_level_annihilator_integers (K := K)
  have L1 : 0 < N₀ * (L * L) := by positivity
  obtain ⟨c, c1, hc⟩ := pair (K := K) (n := n) L1
  obtain ⟨Ω, c', hΩ, c2, hr⟩ := red (K := K) (n := n)
  obtain ⟨N, hN⟩ := exists_nat_gt (RankinSelbergTheory.nd K (MatrixRowColumnIndex n))
  obtain ⟨c₃, c3, hK⟩ := exists_norm_Kr_ratG_le L0 hN hΩ
  refine ⟨_, c, L1, fun k => ?_⟩
  let k' := (eS K n + 1) * ((2 * n + 1) * (k + 2 * N))
  let m := n * Fintype.card (ArchimedeanPlaceSum K) * (2 * k')
  have o := cO_nonneg (c := n * (n * n)) (by positivity) m N
  have A1 : 1 ≤ cA n m N := le_add_of_nonneg_of_le o (one_le_pow₀ (le_add_of_nonneg_right n.cast_nonneg))
  refine ⟨m, N + m, c ^ ((2 * n + 1) * (k + 2 * N)) * (cA n m N * (c' ^ (2 * N) * c₃)), by positivity,
    fun κ M Φ z y t U Q hκ hΦ I e ne => ?_⟩
  obtain ⟨t', U', Q', I'⟩ := exists_adelicIwasawaDecomposition y
  have a := localDominanceCondition_of_iwasawa I fun i => (alt_l hκ I y i).fin h0 hΦ ne
  have b := localDominanceCondition_of_iwasawa I' fun i => (alt_r hκ I' z i).fin h0 hΦ ne
  obtain ⟨y1, y2, y3⟩ := hc z y t U Q I a b e
  obtain ⟨-, -, y4⟩ := hc y z t' U' Q' I' b a (by rw [mul_comm, e])
  rw [Yh_swap] at y4
  refine ⟨a, b, y1, y2, y3, ?_⟩
  have q1 := one_le_Qh z
  have q2 := one_le_Qh y
  have Y1 : 1 ≤ PairHeightBound c z y := (one_le_mul_of_one_le_of_one_le q1 q2).trans y1
  have hΘ : ∀ C f, Ok L N C f → ‖ell f z y‖ ≤ C * ((c' * PairHeightBound c z y) ^ (2 * N) * c₃) := fun C f o => ell_le fun u u' hu hu' => by
    obtain ⟨β, g, e1, m1, l1⟩ := hr z t U Q I u hu
    obtain ⟨β', g', e2, m2, l2⟩ := hr y t' U' Q' I' u' hu'
    rw [e1, e2]
    refine (hK C f o g g' m1 m2 β β').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ c3) o.2.1)
    have g1 := UnitaryConverseTheorem.Cp.C4.one_le_hI g
    have g2 := UnitaryConverseTheorem.Cp.C4.one_le_hI g'
    rw [pow_mul, sq]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (l1 _ Y1 y3) (l2 _ Y1 y4) (by positivity) (by positivity)) _
  obtain ⟨cΦ, bΦ⟩ := (hS.1 K (MatrixRowColumnIndex n)).2.1 L m (N + m) M Φ L0 hΦ
  have M0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hΦ.2.2.2 0 m.zero_le 0 0)
    simpa using this
  have bd := RankinSelbergTheory.bd_of M0 bΦ
  have Θ0 : 0 ≤ (c' * PairHeightBound c z y) ^ (2 * N) * c₃ := by positivity
  have s0 : ‖el κ z y Φ‖ ≤ cA n m N * (M * ((c' * PairHeightBound c z y) ^ (2 * N) * c₃)) := by
    have := hΘ _ _ (ok_fk_of_bd (v := eL _ n ᵥ* adelicMatrixHom₂ z) (w := eL _ n ᵥ* adelicMatrixHom₂ y) hκ.1 cΦ bd le_rfl fun Y => norm_nonneg _)
    rw [add_zero, one_pow, inv_one, mul_one] at this
    exact this.trans (le_mul_of_one_le_left (by positivity) A1)
  have s1 := q_of I (norm_nonneg _) s0 fun i => (alt_l hκ I y i).arch hκ.1 L0 hN hΦ cΦ bd Θ0 hΘ
  have s2 := q_of I' (norm_nonneg _) s0 fun i => (alt_r hκ I' z i).arch hκ.1 L0 hN hΦ cΦ bd Θ0 hΘ
  have S0 := norm_nonneg (el κ z y Φ)
  generalize ‖el κ z y Φ‖ = S at *
  have s3 : S * (ArchimedeanTorusHeight z * ArchimedeanTorusHeight y) ^ k' ≤ cA n m N * (M * ((c' * PairHeightBound c z y) ^ (2 * N) * c₃)) := by
    rcases le_total (ArchimedeanTorusHeight z) (ArchimedeanTorusHeight y) with l | l
    · refine le_trans ?_ s2
      rw [pow_mul _ 2, sq]; gcongr
    · refine le_trans ?_ s1
      rw [pow_mul _ 2, sq]; gcongr
  have ey : PairHeightBound c z y ^ (k + 2 * N) = c ^ ((2 * n + 1) * (k + 2 * N)) * (ArchimedeanTorusHeight z * ArchimedeanTorusHeight y) ^ k' := by
    rw [PairHeightBound, ← pow_mul, mul_pow, ← pow_mul]
  refine le_of_mul_le_mul_right (a := PairHeightBound c z y ^ (2 * N)) ?_ (by positivity)
  calc _ = c ^ ((2 * n + 1) * (k + 2 * N)) * (S * (ArchimedeanTorusHeight z * ArchimedeanTorusHeight y) ^ k') := by rw [mul_assoc, ← pow_add, ey]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = _ := by rw [mul_pow]; ring
def cornerEntryKernel (θ : K → ℂ) (c : GL (Fin n) K) (d : K) (a : GL (Fin n) K) : ℂ :=
  if eL K n ⬝ᵥ a.val *ᵥ eL K n = d then θ (a.val.det / c.val.det) else 0
theorem norm_sumTIntegrandAt_le (C : UnitaryIdeleCharacterPair K) (θ Φ d) (z : G K n) (c) :
    ‖TId C θ Φ d z c‖ ≤ ‖el (cornerEntryKernel θ c d) z (rationalToAdelicGL₄ K _ c * iT z) Φ‖ := by
  have n1 : ‖C.mu z‖ = 1 := by rw [UnitaryIdeleCharacterPair.mu, norm_div, C.u₁, C.u₂, div_one]
  have n2 : ‖rv1 C.χ₂ c.val.det‖ ≤ 1 := by
    unfold rv1; split_ifs
    · simp
    · exact (C.u₂ _).le
  rw [TId, norm_mul, norm_mul, n1, one_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) n2).trans (le_of_eq (congrArg _ ?_))
  have e1 : adelicMatrixHom₂ z⁻¹ *ᵥ rv (eL K n ᵥ* c.val) = eL _ n ᵥ* adelicMatrixHom₂ (rationalToAdelicGL₄ K _ c * iT z) := by
    have : rv (eL K n) = eL (AdeleRingProduct K) n := funext fun i => by simp only [rv, eL]; split_ifs <;> simp
    rw [map_mul, ← vecMul_vecMul, RankinSelbergTheory.vG_iT_eq_transpose, vecMul_transpose, ← this, ← RankinSelbergTheory.act_rat]; rfl
  simp only [NN, el, ell, PartialWhittakerCoefficient, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => integral_congr_ae (.of_forall fun u' => ?_))
  simp only [mul_assoc, mul_comm (conj (χK K (sA u.1)))]
  congr 1
  refine tsum_congr fun a => ?_
  simp only [fk, cornerEntryKernel, ← e1]
  congr 2
  show mk ((jG z)⁻¹.val * (_ * jG _).val * (jG z).val) _ _ = _
  congr 1
  rw [← map_inv, ← map_mul]
  show adelicMatrixHom₂ _ * adelicMatrixHom₂ _ * adelicMatrixHom₂ _ = _
  simp only [pt, ← map_mul, RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose, _root_.mul_inv_rev, mul_assoc]
theorem lastBasis_vecMul_rationalUnipotent {γ : GL (Fin n) K} (h : UniT γ) : eL K n ᵥ* γ.val = eL K n := funext fun b => by
  have hb := b.2
  let i : Fin n := ⟨n - 1, by omega⟩
  have e0 : eL K n = Pi.single i 1 := funext fun a => by
    have := a.2
    simp only [eL, Pi.single_apply, Fin.ext_iff, i]; congr 1; exact propext (by omega)
  rw [e0, single_one_vecMul]
  show γ.val i b = _
  rw [h i b (by simp only [Fin.le_def, i]; omega), one_apply, Pi.single_apply]; simp [eq_comm]
theorem kd_mul_uniT_invariant (θ : K → ℂ) (c : GL (Fin n) K) (d γ) (h : UniT γ) (a) : cornerEntryKernel θ c d (γ * a) = cornerEntryKernel θ c d a ∧ cornerEntryKernel θ c d (a * RankinSelbergTheory.rationalInverseTranspose γ) = cornerEntryKernel θ c d a := by
  constructor
  · simp only [cornerEntryKernel, Units.val_mul, det_mul, h.det, one_mul, ← mulVec_mulVec, dotProduct_mulVec _ γ.val, lastBasis_vecMul_rationalUnipotent h]
  · have e : (RankinSelbergTheory.rationalInverseTranspose γ).val = (γ⁻¹).valᵀ := rfl
    simp only [cornerEntryKernel, Units.val_mul, det_mul, e, det_transpose, h.inv.det, mul_one, ← mulVec_mulVec, mulVec_transpose, lastBasis_vecMul_rationalUnipotent h.inv]
theorem sum_d {L m N : ℕ} {M : ℝ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex n) < N) {Φ : X (AdeleRingProduct K) n → ℂ} (c : Continuous Φ) (b : Bd L N M Φ) {θ : K → ℂ}
    (hθ : ∀ t, ‖θ t‖ ≤ 1) (g : GL (Fin n) K) (z y : G K n) {B : ℝ} (h : ∀ κ, Kap κ → ‖el κ z y Φ‖ ≤ B) :
    ∑' d, ‖el (cornerEntryKernel θ g d) z y Φ‖ₑ ≤ ENNReal.ofReal B := by
  have ok : ∀ κ, (∀ a, ‖κ a‖ ≤ 1) → Ok L N _ (fk κ Φ (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) := fun κ k =>
    ok_fk_of_bd (m := 0) k c b le_rfl fun Y => norm_nonneg _
  have k1 : ∀ d a, ‖cornerEntryKernel θ g d a‖ ≤ 1 := fun d a => by
    unfold cornerEntryKernel; split_ifs
    · exact hθ _
    · simp
  choose ε h1 h2 using fun d => RCLike.exists_norm_eq_mul_self (el (cornerEntryKernel θ g d) z y Φ)
  have k2 : ∀ (s : Finset K) a, ‖∑ d ∈ s, ε d * cornerEntryKernel θ g d a‖ ≤ 1 := fun s a => by
    simp only [cornerEntryKernel, mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs
    · rw [norm_mul, h1, one_mul]; exact hθ _
    · simp
  have k3 : ∀ s : Finset K, el (fun a => ∑ d ∈ s, ε d * cornerEntryKernel θ g d a) z y Φ = ∑ d ∈ s, ε d * el (cornerEntryKernel θ g d) z y Φ := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [el, ell, PartialWhittakerCoefficient, RationalSumKernel, fk]
    | insert d s hd ih =>
      rw [Finset.sum_insert hd, ← ih, el, el, el, ← ell_add L0 hN (ok _ (k1 d)) (ok _ (k2 s))]
      congr 1; funext a Y
      simp only [fk, Finset.sum_insert hd]; ring
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h _ ⟨k2 s, fun γ u a => ?_⟩))
  · rw [k3]
    simp only [← h2]
    rw [← RCLike.ofReal_sum, RCLike.norm_ofReal]
    exact le_abs_self _
  · simp only [fun d => (kd_mul_uniT_invariant θ g d γ u a).1, fun d => (kd_mul_uniT_invariant θ g d γ u a).2, and_self]
end CyclicBaseChange.E.FiniteDifferenceOscillation
namespace CyclicBaseChange.E
open FiniteDifferenceOscillation RankinSelbergTheory AutomorphicRepresentationsGL
theorem sumT_absolutelyConvergent (hS : SchwartzBruhatCalculus) : SumTAbsolutelyConvergent := by
  intro K _ _ n μ D L hμ hD L0
  obtain ⟨L', c, L1, hp⟩ := pointwise_pairHeightBound (K := K) (n := n) hS L0
  obtain ⟨Ω, c', hΩ, c2, hr⟩ := red (K := K) (n := n)
  obtain ⟨M₁, s, hi⟩ := exists_lintegral_weight_mul_absDet_pow_lt_top L1 μ D hμ hD
  obtain ⟨M₂, B, C₂, C2, hs⟩ := tsum_wg_le_hI_pow L1 hΩ
  obtain ⟨m, N, C, C0, h⟩ := hp (M₁ + M₂ + B + s)
  obtain ⟨N₁, hN⟩ := exists_nat_gt (nd K (MatrixRowColumnIndex n))
  refine ⟨m, N + N₁, C * c' ^ B * C₂ * (∫⁻ h in D, ENNReal.ofReal (wg L' M₁ h * ad h ^ s) ∂μ).toReal, fun χ θ M Φ hθ hΦ => ?_⟩
  obtain ⟨cΦ, bΦ⟩ := (hS.1 K (MatrixRowColumnIndex n)).2.1 L m _ M Φ L0 hΦ
  have M0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hΦ.2.2.2 0 m.zero_le 0 0)
    simpa using this
  have hΦ' : IsSchwartzBruhatWithBounds L m N M Φ := ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1, fun i l a b => (hΦ.2.2.2 i l a b).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) (by simp)) M0)⟩
  have pw : ∀ z, ∑' q : AuxiliarySpace₂ K n, ∑' d : K, ‖TId χ θ Φ d z q.out‖ₑ ≤
      ENNReal.ofReal (C * c' ^ B * C₂ * M) * ENNReal.ofReal (wg L' M₁ z * ad z ^ s) := fun z => by
    obtain ⟨t, U, Q, I⟩ := exists_adelicIwasawaDecomposition z
    obtain ⟨β, g, e, hg, l⟩ := hr z t U Q I 1 (by rw [map_one]; exact SymplecticTransfer.UniT.one)
    rw [one_mul] at e
    have g1 := UnitaryConverseTheorem.Cp.C4.one_le_hI g
    have w0 := zero_le_wg L' M₁ z
    have a0 := ad_pos z
    have b := hs β g hg
    rw [← e] at b
    have A0 : 0 ≤ C * c' ^ B * M * (wg L' M₁ z * ad z ^ s) / UnitaryConverseTheorem.hI g ^ B := by positivity
    refine (ENNReal.tsum_le_tsum (g := fun q => ENNReal.ofReal (C * c' ^ B * M * (wg L' M₁ z * ad z ^ s) / UnitaryConverseTheorem.hI g ^ B) *
      ENNReal.ofReal (wg L' M₂ (rationalToAdelicGL₄ K _ q.out * iT z))) fun q => ?_).trans ?_
    · rw [← ENNReal.ofReal_mul A0]
      refine le_trans (ENNReal.tsum_le_tsum fun d => enorm_le_iff_norm_le.2 (norm_sumTIntegrandAt_le χ θ Φ d z q.out))
        (sum_d (m := 0) L0 (hN.trans_le (by simp)) cΦ (bd_of M0 bΦ) hθ _ _ _ fun κ hκ => ?_)
      have ea : ad z * ad (rationalToAdelicGL₄ K _ q.out * iT z) = 1 := by rw [ad_mul, ad_rat, absDet_adelicInvTranspose, one_mul, mul_inv_cancel₀ a0.ne']
      generalize rationalToAdelicGL₄ K _ q.out * iT z = y at ea
      by_cases ne : el κ z y Φ = 0
      · rw [ne, norm_zero]; exact mul_nonneg A0 (zero_le_wg _ _ _)
      obtain ⟨c1, c3, y1, y2, y3, y4⟩ := h κ M Φ z y t U Q hκ hΦ' I ea ne
      have q1 := one_le_Qh z
      have q2 := one_le_Qh y
      have l' := l _ ((one_le_mul_of_one_le_of_one_le q1 q2).trans y1) y3
      have S0 := norm_nonneg (el κ z y Φ)
      generalize ‖el κ z y Φ‖ = S at *
      generalize PairHeightBound c z y = Y at *
      have z1 : ArchimedeanTorusHeight z ≤ Y := by nlinarith
      have z2 : ArchimedeanTorusHeight y ≤ Y := by nlinarith
      have z3 : 1 ≤ ad z * Y := by rwa [inv_le_iff_one_le_mul₀' a0] at y2
      have Y0 : 0 ≤ Y := by linarith
      have : S * (ArchimedeanTorusHeight z ^ M₁ * ArchimedeanTorusHeight y ^ M₂ * UnitaryConverseTheorem.hI g ^ B) ≤ C * c' ^ B * M * ad z ^ s :=
        calc _ ≤ S * (Y ^ M₁ * Y ^ M₂ * (c' * Y) ^ B) * (ad z * Y) ^ s :=
              le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ z3))
          _ = S * Y ^ (M₁ + M₂ + B + s) * (c' ^ B * ad z ^ s) := by ring
          _ ≤ C * M * (c' ^ B * ad z ^ s) := by gcongr
          _ = _ := by ring
      rw [wg, wg, if_pos c1, if_pos c3]
      refine ((le_div_iff₀ (by positivity)).2 this).trans (le_of_eq ?_)
      field_simp
    · rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right b _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul A0, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
  refine (lintegral_mono pw).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_right_comm _ (ENNReal.toReal _) M, ENNReal.ofReal_mul (by positivity) (q := ENNReal.toReal _),
    ENNReal.ofReal_toReal hi.ne]
end CyclicBaseChange.E
end
end
