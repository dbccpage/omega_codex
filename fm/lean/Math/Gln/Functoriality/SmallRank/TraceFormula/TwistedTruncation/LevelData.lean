import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.ConstantTerm
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
variable {N : ℕ} {I I' Ik Ik' : Finset ℕ}
theorem blockIndex_eq_mono (h : I ⊆ I') {a b : Fin N} (e : bk I' a = bk I' b) : bk I a = bk I b := by
  rcases le_total a b with hab | hab
  · exact (FundamentalDomainFolding.bk_eq_iff_of_le hab).2 fun i hi => (FundamentalDomainFolding.bk_eq_iff_of_le hab).1 e i (h hi)
  · exact ((FundamentalDomainFolding.bk_eq_iff_of_le hab).2 fun i hi => (FundamentalDomainFolding.bk_eq_iff_of_le hab).1 e.symm i (h hi)).symm
theorem blockDiagonal_mono {R : Type} [Zero R] (h : I ⊆ I') {x : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I' x) : isBlockDiagonalFor I x :=
  fun a b e => hx a b fun e' => e (blockIndex_eq_mono h e')
theorem inLevi_mono (h : I ⊆ I') {x : Matrix (Fin N) (Fin N) ℂ} (hx : inM I' x) : inM I x := blockDiagonal_mono h hx
theorem adelicLevi₂_mono {E : Type} [Field E] [NumberField E] (h : I ⊆ I') {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I') : x ∈ AdelicLevi₂ E (N := N) I := by
  have := FundamentalDomainFolding.mem_adelicLevi.1 hx
  exact FundamentalDomainFolding.mem_adelicLevi.2 ⟨fun w => blockDiagonal_mono h (this.1 w), fun w => blockDiagonal_mono h (this.2.1 w), blockDiagonal_mono h this.2.2⟩
theorem inLevi_mul {x y : Matrix (Fin N) (Fin N) ℂ} (hx : inM I x) (hy : inM I y) : inM I (x * y) := FundamentalDomainFolding.blockDiagonal_mul₄ hx hy
def BlockProjectionMatrix (I : Finset ℕ) (c : ℕ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => if bk I a = c then 1 else 0
theorem inLevi_iff_commute {x : Matrix (Fin N) (Fin N) ℂ} : inM I x ↔ ∀ c, Commute (BlockProjectionMatrix I c) x := by
  constructor
  · intro h c
    ext a b
    simp only [BlockProjectionMatrix, diagonal_mul, mul_diagonal]
    by_cases e : bk I a = bk I b
    · simp [e]
    · simp [h a b e]
  · intro h a b e
    have := congrFun (congrFun (h (bk I a)).eq a) b
    simp only [BlockProjectionMatrix, diagonal_mul, mul_diagonal] at this
    simpa [Ne.symm e] using this
theorem inLevi_exp {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1) (t : ℝ) : inM I (((SymmetricComplexGL N).ex Z t : GC N) : Matrix (Fin N) (Fin N) ℂ) := by
  have e : (((SymmetricComplexGL N).ex Z t : GC N) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp ((t : ℂ) • Z.1) := rfl
  rw [e, inLevi_iff_commute]
  intro c
  exact ((inLevi_iff_commute.1 hZ c).smul_right _).exp_right
theorem dRl_congr {φ φ' : GC N → ℂ} (h : ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → φ y = φ' y) (l : List (SymmetricComplexGL N).g)
    (hl : ∀ Z ∈ l, inM I Z.1) : ∀ x : GC N, inM I (x : Matrix (Fin N) (Fin N) ℂ) → iteratedRightDeriv l φ x = iteratedRightDeriv l φ' x := by
  induction l with
  | nil => exact h
  | cons Z l ih =>
    intro x hx
    have ih' := ih fun Z' hZ' => hl Z' (List.mem_cons_of_mem _ hZ')
    have hZ := hl Z List.mem_cons_self
    show deriv (fun t => iteratedRightDeriv l φ (x * (SymmetricComplexGL N).ex Z t)) 0 = deriv (fun t => iteratedRightDeriv l φ' (x * (SymmetricComplexGL N).ex Z t)) 0
    congr 1
    funext t
    exact ih' _ (inLevi_mul hx (inLevi_exp hZ t))
theorem hasBoundedLeviDerivs_congr {φ φ' : GC N → ℂ} {r : ℕ} {B : ℝ} (hb : HasBoundedLeviDerivs I r φ B)
    (h : ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → φ y = φ' y) : HasBoundedLeviDerivs I r φ' B := fun l hl hZ x hx => by
  rw [← dRl_congr h l (fun Z hz => (hZ Z hz).1) x hx]
  exact hb l hl hZ x hx
theorem _root_.TwistedTraceFormula.C.HasBoundedLeviDerivs.mono {φ : GC N → ℂ} {r r' : ℕ} {B B' : ℝ} (hb : HasBoundedLeviDerivs I r φ B) (hr : r' ≤ r) (hB : B ≤ B') : HasBoundedLeviDerivs I r' φ B' :=
  fun l hl hZ x hx => (hb l (hl.trans hr) hZ x hx).trans hB
theorem dRl_mul (c : ℂ) (φ : GC N → ℂ) (l : List (SymmetricComplexGL N).g) : iteratedRightDeriv l (fun y => c * φ y) = fun y => c * iteratedRightDeriv l φ y := by
  induction l with
  | nil => rfl
  | cons Z l ih =>
    funext x
    show deriv (fun t => iteratedRightDeriv l (fun y => c * φ y) (x * (SymmetricComplexGL N).ex Z t)) 0 = c * deriv (fun t => iteratedRightDeriv l φ (x * (SymmetricComplexGL N).ex Z t)) 0
    rw [ih]
    exact deriv_const_mul_field c
theorem _root_.TwistedTraceFormula.C.HasBoundedLeviDerivs.mul {φ : GC N → ℂ} {r : ℕ} {B : ℝ} (hb : HasBoundedLeviDerivs I r φ B) (c : ℂ) : HasBoundedLeviDerivs I r (fun y => c * φ y) (‖c‖ * B) :=
  fun l hl hZ x hx => by
    rw [dRl_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb l hl hZ x hx) (norm_nonneg _)
theorem isSmoothAlongLevi_of_empty {φ : GC N → ℂ} (h : IsSmoothAlongLevi ∅ φ) : IsSmoothAlongLevi I φ := fun x _ => by
  obtain ⟨F, hF, e⟩ := h x (fun a b hab => (hab (by simp [bk])).elim)
  refine ⟨F, hF, ?_⟩
  filter_upwards [e] with y hy _
  exact hy fun a b hab => (hab (by simp [bk])).elim
theorem isSmoothAlongLevi_congr {φ φ' : GC N → ℂ} (hs : IsSmoothAlongLevi I φ)
    (h : ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → φ y = φ' y) : IsSmoothAlongLevi I φ' := fun x hx => by
  obtain ⟨F, hF, e⟩ := hs x hx
  refine ⟨F, hF, ?_⟩
  filter_upwards [e] with y hy hy'
  rw [← h y hy', hy hy']
theorem _root_.TwistedTraceFormula.C.IsSmoothAlongLevi.mul {φ : GC N → ℂ} (hs : IsSmoothAlongLevi I φ) (c : ℂ) : IsSmoothAlongLevi I fun y => c * φ y := fun x hx => by
  obtain ⟨F, hF, e⟩ := hs x hx
  refine ⟨fun X => c * F X, contDiff_const.mul hF, ?_⟩
  filter_upwards [e] with y hy hy'
  rw [hy hy']
theorem ball_mono_radius {R R' : ℝ} (h : R ≤ R') {y : GC N} (hy : memExpEntryBall R y) : memExpEntryBall R' y := fun a b =>
  ⟨(hy a b).1.trans (Real.exp_le_exp.2 h), (hy a b).2.trans (Real.exp_le_exp.2 h)⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem _root_.TwistedTraceFormula.C.LeviLevelData.mono {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R R' B B' : ℝ} {r r' : ℕ} {S S' : Set (AutomorphicRepresentationsGL.CP E)} {t : ProductTestFunction₄ E N}
    (h : LeviLevelData I Ik J R r B S t) (hR : R ≤ R') (hr : r' ≤ r) (hB : B ≤ B') (hS : S' ⊆ S) (hk : Ik ⊆ Ik') :
    LeviLevelData I Ik' J R' r' B' S' t where
  sm w hw := h.sm w (hS hw)
  bd w hw := (h.bd w (hS hw)).mono hr hB
  sup w hw y hy e := ball_mono_radius hR (h.sup w (hS hw) y hy e)
  inv w hw g hg hm y hy := h.inv w (hS hw) g hg (inLevi_mono hk hm) y hy
  jinv := h.jinv
  finite_compactSupport := h.finite_compactSupport
  finite_bound₂ y hy := (h.finite_bound₂ y hy).trans hB
  finite_support_condition y hy e := ⟨(h.finite_support_condition y hy e).1.trans hR, (h.finite_support_condition y hy e).2.trans hR⟩
  finite_invariance k hk' y hy := h.finite_invariance k ⟨hk'.1, adelicLevi₂_mono hk hk'.2⟩ y hy
theorem _root_.TwistedTraceFormula.C.IsLeviAdmissibleField.mono {ψ : GC N → Matrix (Fin N) (Fin N) ℂ} {R R' B B' : ℝ} {r : ℕ} (h : IsLeviAdmissibleField I ψ R r B) (hR : R ≤ R')
    (hB : B ≤ B') : IsLeviAdmissibleField I ψ R' r B' where
  sm := h.sm
  val := h.val
  eqv := h.eqv
  supp y hy e := ball_mono_radius hR (h.supp y hy e)
  bd A hA := (h.bd A hA).mono le_rfl hB
section eq
variable [MeasurableSpace (AdelicGeneralLinear E N)]
theorem leviKernel_congr (hI : IsThetaStableBreakSet N I) {h h' : AdelicGeneralLinear E N → ℂ} (e : ∀ y ∈ AdelicLevi₂ E (N := N) I, h y = h' y) {b : AdelicGeneralLinear E N}
    (hb : b ∈ AdelicLevi₂ E (N := N) I) : leviTwistedKernel I h b = leviTwistedKernel I h' b := by
  refine tsum_congr fun p => e _ ?_
  have h1 := FundamentalDomainFolding.adelicInvolution_mem_adelicLevi hI hb
  have h2 := FundamentalDomainFolding.rational_mem_adelicLevi p.1.2
  have h3 := FundamentalDomainFolding.twoPowScalar_mem (E := E) (N := N) (I := I) p.2
  exact ((AdelicLevi₂ E I).mul_mem ((AdelicLevi₂ E I).mul_mem ((AdelicLevi₂ E I).mul_mem ((AdelicLevi₂ E I).inv_mem h1) h2) h3) hb)
theorem EQ_congr (hI : IsThetaStableBreakSet N I) {μ : Measure (AdelicLeviType E N I)} {α : AdelicLeviType E N I → ℝ} {g : AdelicGeneralLinear E N → ℝ} {h h' : AdelicGeneralLinear E N → ℂ}
    (e : ∀ y ∈ AdelicLevi₂ E (N := N) I, h y = h' y) : LevelIntegral I μ α g h id = LevelIntegral I μ α g h' id := by
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  simp only [id]
  rw [leviKernel_congr hI e m.2]
theorem EQ_g {μ : Measure (AdelicLeviType E N I)} {α : AdelicLeviType E N I → ℝ} {g g' : AdelicGeneralLinear E N → ℝ} {h : AdelicGeneralLinear E N → ℂ} {β : AdelicGeneralLinear E N → AdelicGeneralLinear E N}
    (e : ∀ m ∈ AdelicLevi₂ E (N := N) I, g m = g' m) : LevelIntegral I μ α g h β = LevelIntegral I μ α g' h β := by
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  simp only [e m.1 m.2]
theorem EQ_smul {μ : Measure (AdelicLeviType E N I)} {α : AdelicLeviType E N I → ℝ} (a : ℝ) (g : AdelicGeneralLinear E N → ℝ) (h : AdelicGeneralLinear E N → ℂ) (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N) :
    LevelIntegral I μ α (fun m => a * g m) h β = a * LevelIntegral I μ α g h β := by
  simp only [LevelIntegral]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  simp only []
  push_cast
  ring
theorem EQ_zero {μ : Measure (AdelicLeviType E N I)} {α : AdelicLeviType E N I → ℝ} {g : AdelicGeneralLinear E N → ℝ} (hg : ∀ m, g m = 0) (h : AdelicGeneralLinear E N → ℂ)
    (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N) : LevelIntegral I μ α g h β = 0 := by
  simp [LevelIntegral, hg]
theorem EQ_mul {μ : Measure (AdelicLeviType E N I)} {α : AdelicLeviType E N I → ℝ} (c : ℂ) (g : AdelicGeneralLinear E N → ℝ) (h : AdelicGeneralLinear E N → ℂ) (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N) :
    LevelIntegral I μ α g (fun y => c * h y) β = c * LevelIntegral I μ α g h β := by
  simp only [LevelIntegral]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  simp only [leviTwistedKernel]
  rw [tsum_mul_left]
  ring
end eq
def dq (N i : ℕ) (a : Fin N) : ℂ := (if (a : ℕ) < i then 1 else 0) + (if (a : ℕ) < N - i then 1 else 0) - 1
theorem lq_eq (i : ℕ) (Z : Matrix (Fin N) (Fin N) ℂ) : lq i Z = 2 * (diagonal (dq N i) * Z).trace := by
  simp only [lq, trace, diag, diagonal_mul, dq, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp
theorem norm_dq_le_one (i : ℕ) (a : Fin N) : ‖dq N i a‖ ≤ 1 := by
  simp only [dq]
  split_ifs <;> simp
theorem norm_diagonal_dq_le_one (i : ℕ) (a b : Fin N) : ‖diagonal (dq N i) a b‖ ≤ 1 := by
  by_cases e : a = b
  · subst e
    simpa using norm_dq_le_one i a
  · simp [diagonal_apply_ne _ e]
theorem lt_iff_of_blockIndex_eq {n : ℕ} (hn : n ∈ I) {a b : Fin N} (e : bk I a = bk I b) : (a : ℕ) < n ↔ (b : ℕ) < n := by
  rcases le_total a b with hab | hab
  · have h1 := (FundamentalDomainFolding.bk_eq_iff_of_le hab).1 e n hn
    have : (a : ℕ) ≤ b := hab
    omega
  · have h1 := (FundamentalDomainFolding.bk_eq_iff_of_le hab).1 e.symm n hn
    have : (b : ℕ) ≤ a := hab
    omega
theorem lq_conj {n : ℕ} (h1 : n ∈ I) (h2 : N - n ∈ I) (g : GC N) (hg : inM I (g : Matrix (Fin N) (Fin N) ℂ))
    (Z : Matrix (Fin N) (Fin N) ℂ) : lq n (((g⁻¹ : GC N) : Matrix _ _ ℂ) * Z * (g : Matrix (Fin N) (Fin N) ℂ)) = lq n Z := by
  have hc : diagonal (dq N n) * (g : Matrix (Fin N) (Fin N) ℂ) = (g : Matrix (Fin N) (Fin N) ℂ) * diagonal (dq N n) := by
    ext a b
    simp only [diagonal_mul, mul_diagonal]
    by_cases e : bk I a = bk I b
    · have : dq N n a = dq N n b := by
        simp only [dq, lt_iff_of_blockIndex_eq h1 e, lt_iff_of_blockIndex_eq h2 e]
      rw [this, mul_comm]
    · simp [hg a b e]
  have hgi : ((g⁻¹ : GC N) : Matrix _ _ ℂ) * (g : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [← Units.val_mul]; simp
  have hgi' : (g : Matrix (Fin N) (Fin N) ℂ) * ((g⁻¹ : GC N) : Matrix _ _ ℂ) = 1 := by
    rw [← Units.val_mul]; simp
  rw [lq_eq, lq_eq]
  congr 1
  calc (diagonal (dq N n) * (((g⁻¹ : GC N) : Matrix _ _ ℂ) * Z * (g : Matrix (Fin N) (Fin N) ℂ))).trace
      = ((g : Matrix (Fin N) (Fin N) ℂ) * diagonal (dq N n) * ((g⁻¹ : GC N) : Matrix _ _ ℂ) * Z).trace := by
        have : diagonal (dq N n) * (((g⁻¹ : GC N) : Matrix _ _ ℂ) * Z * (g : Matrix (Fin N) (Fin N) ℂ)) =
            (diagonal (dq N n) * (((g⁻¹ : GC N) : Matrix _ _ ℂ) * Z)) * (g : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [Matrix.mul_assoc]
        rw [this, trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (diagonal (dq N n) * Z).trace := by
        rw [← hc, Matrix.mul_assoc (diagonal _), hgi', Matrix.mul_one]
theorem levelData_update_linearForm {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r n : ℕ} {w : AutomorphicRepresentationsGL.CP E} {t : ProductTestFunction₄ E N}
    {ψ : GC N → Matrix (Fin N) (Fin N) ℂ} (hI : I ⊆ Ik) (h1 : n ∈ Ik) (h2 : N - n ∈ Ik) (h : LeviLevelData I I J R r B {w}ᶜ t)
    (hψ : IsLeviAdmissibleField I ψ R r B') (hB : 2 * B' ≤ B) :
    LeviLevelData I Ik J R r B Set.univ (t.upd w fun y => lq n (ψ y)) := by
  classical
  have hl : (fun y => lq n (ψ y)) = fun y => (2 : ℂ) * (diagonal (dq N n) * ψ y).trace := by
    funext y; exact lq_eq n _
  have hk := h.mono le_rfl le_rfl le_rfl (le_refl _) hI
  have fi : ∀ v, v ≠ w → (t.upd w fun y => lq n (ψ y)).fi v = t.fi v := fun v hv => by
    simp only [ProductTestFunction₄.upd]
    convert Function.update_of_ne hv _ _
  have fw : (t.upd w fun y => lq n (ψ y)).fi w = fun y => lq n (ψ y) := by
    simp only [ProductTestFunction₄.upd]
    convert Function.update_self _ _ _
  refine ⟨fun v _ => ?_, fun v _ => ?_, fun v _ y hy e => ?_, fun v _ g hg hm y hy => ?_, hk.jinv, hk.finite_compactSupport, hk.finite_bound₂, hk.finite_support_condition, hk.finite_invariance⟩
  · by_cases e : v = w
    · subst e
      rw [fw, hl]
      exact IsSmoothAlongLevi.mul (isSmoothAlongLevi_of_empty (hψ.sm _)) 2
    · rw [fi v e]
      exact hk.sm v e
  · by_cases e : v = w
    · subst e
      rw [fw, hl]
      refine ((hψ.bd _ (norm_diagonal_dq_le_one n)).mul 2).mono le_rfl ?_
      simpa using hB
    · rw [fi v e]
      exact hk.bd v e
  · by_cases e' : v = w
    · subst e'
      rw [fw] at e
      refine hψ.supp y hy fun e0 => e ?_
      simp only [e0]
      rw [lq_eq]
      simp
    · rw [fi v e'] at e
      exact hk.sup v e' y hy e
  · by_cases e : v = w
    · subst e
      rw [fw]
      show lq n (ψ _) = lq n (ψ y)
      rw [hψ.eqv g hg (inLevi_mono hI hm) y hy]
      exact lq_conj h1 h2 g hm _
    · rw [fi v e]
      exact hk.inv v e g hg hm y hy
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
def LevelBoundForWeight (h2 : DegreeSupermodularNorthcott) (B : Finset (Fin (N / 2))) (U : Finset (AutomorphicRepresentationsGL.CP E)) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i))
    (μ : Measure (AdelicLeviType E N (SymmetricBreakSet N B))) (α : AdelicLeviType E N (SymmetricBreakSet N B) → ℝ) : Prop :=
  ∃ r0 : ℕ, ∀ r ≥ r0, ∃ (r' : ℕ) (C C' T1 : ℝ), ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
    (k : ∀ i, GC N → CochainMatrix N (δ i)), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → IsAdmissibleProfile N B r' c ρ →
    (∀ i ∈ U, Chain (w i) (k i) ∧ (∀ y, k i y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k i) ≤ Bd ∧
      ∀ m : GC N, inM (SymmetricBreakSet N B) (m : Matrix (Fin N) (Fin N) ℂ) → t.fi i m = cT (SymmetricBreakSet N B) (fun y => fk (w i) (k i) (AntidiagonalPermGL N * y)) m) →
    LeviLevelData (SymmetricBreakSet N B) (SymmetricBreakSet N B) J R r Bd (↑U)ᶜ t →
    ‖LevelIntegral (SymmetricBreakSet N B) μ α (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m) t.fn id‖ ≤
      C' * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)
def Cl (h2 : DegreeSupermodularNorthcott) (B : Finset (Fin (N / 2))) (U : Finset (AutomorphicRepresentationsGL.CP E)) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)) : Prop :=
  ∀ (μ : Measure (AdelicLeviType E N (SymmetricBreakSet N B))) (α : AdelicLeviType E N (SymmetricBreakSet N B) → ℝ), μ.IsHaarMeasure →
    FdW ((RationalLeviTwoPowerGroup E (N := N) (SymmetricBreakSet N B)).subgroupOf (AdelicLevi₂ E (SymmetricBreakSet N B))) α → LevelBoundForWeight h2 B U J δ w μ α
theorem exp_mul_le {x y R : ℝ} (h : x ≤ y) (hR : 0 ≤ R) : Real.exp (x * R) ≤ Real.exp (y * R) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h hR)
theorem C_exp_le {C a R : ℝ} (h : C ≤ a) (ha : 0 ≤ a) (hR : 0 ≤ R) : C * Real.exp (C * R) ≤ a * Real.exp (a * R) := by
  rcases le_or_gt C 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le).trans (mul_nonneg ha (Real.exp_pos _).le)
  · exact mul_le_mul h (exp_mul_le h hR) (Real.exp_pos _).le ha
theorem arith {X Y E0 s P W R a Cu Cu' Ci Ci' : ℝ} {d : ℕ} (hs : 0 ≤ s) (hP : 0 < P) (hW : 0 < W) (hR : 0 ≤ R) (ha : 1 ≤ a)
    (hX : X ≤ P * E0 + s * Y) (hE : E0 ≤ Cu' * Real.exp (Cu * R) * W)
    (hY : Y ≤ Ci' * P * Real.exp (Ci * (a * R)) * ((a * Real.exp (a * R)) ^ d * W)) :
    X ≤ (|Cu'| + s * (|Ci'| * a ^ d)) * P * Real.exp ((|Cu| + |Ci| * a + d * a) * R) * W := by
  have e0 : 0 < Real.exp ((|Cu| + |Ci| * a + d * a) * R) := Real.exp_pos _
  have hd : (0 : ℝ) ≤ d := by positivity
  have ha0 : 0 ≤ a := by linarith
  have h1 : Cu' * Real.exp (Cu * R) * W ≤ |Cu'| * Real.exp ((|Cu| + |Ci| * a + d * a) * R) * W := by
    refine mul_le_mul_of_nonneg_right ?_ hW.le
    refine mul_le_mul (le_abs_self _) (exp_mul_le ?_ hR) (Real.exp_pos _).le (abs_nonneg _)
    nlinarith [le_abs_self Cu, abs_nonneg Ci]
  have h2 : Ci' * P * Real.exp (Ci * (a * R)) * ((a * Real.exp (a * R)) ^ d * W) ≤
      |Ci'| * a ^ d * P * Real.exp ((|Cu| + |Ci| * a + d * a) * R) * W := by
    have e : Real.exp ((|Cu| + |Ci| * a + d * a) * R) =
        Real.exp (|Cu| * R) * Real.exp (|Ci| * (a * R)) * Real.exp (a * R) ^ d := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (Ci * (a * R)) ≤ Real.exp (|Ci| * (a * R)) := exp_mul_le (le_abs_self _) (by positivity)
    have h4 : 1 ≤ Real.exp (|Cu| * R) := Real.one_le_exp (by positivity)
    rw [e, mul_pow]
    have h5 : 0 < Real.exp (a * R) ^ d := by positivity
    have h6 : 0 < a ^ d := by positivity
    have h7 : Ci' * P * Real.exp (Ci * (a * R)) ≤ |Ci'| * P * (Real.exp (|Cu| * R) * Real.exp (|Ci| * (a * R))) := by
      have : Ci' * P ≤ |Ci'| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP.le
      refine mul_le_mul this ?_ (Real.exp_pos _).le (by positivity)
      nlinarith [Real.exp_pos (|Ci| * (a * R))]
    have := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ a ^ d * Real.exp (a * R) ^ d * W)
    nlinarith
  have h8 : P * E0 ≤ P * (|Cu'| * Real.exp ((|Cu| + |Ci| * a + d * a) * R) * W) :=
    mul_le_mul_of_nonneg_left (hE.trans h1) hP.le
  have h9 : s * Y ≤ s * (|Ci'| * a ^ d * P * Real.exp ((|Cu| + |Ci| * a + d * a) * R) * W) :=
    mul_le_mul_of_nonneg_left (hY.trans h2) hs
  nlinarith
theorem child (hU : LeviUnfolding) (hC : ConstantTermStep) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
    {B : Finset (Fin (N / 2))} {U' : Finset (AutomorphicRepresentationsGL.CP E)} {i : Fin (N / 2)} (hi : i ∉ B)
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)}
    (μ : Measure (AdelicLeviType E N (SymmetricBreakSet N B))) (αQ : AdelicLeviType E N (SymmetricBreakSet N B) → ℝ) (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N)
    (μ' : Measure (AdelicLeviType E N (SymmetricBreakSet N (insert i B)))) (α' : AdelicLeviType E N (SymmetricBreakSet N (insert i B)) → ℝ)
    (ν : Measure (AdelicRelativeUnipotent E N (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B))))
    (hμ : μ.IsHaarMeasure) (hμ' : μ'.IsHaarMeasure) (hν : ν.IsHaarMeasure)
    (hαQ : FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B))).subgroupOf (AdelicLevi₂ E (SymmetricBreakSet N B))) αQ)
    (hα' : FdW ((RationalLeviTwoPowerGroup E (N := N) (SymmetricBreakSet N (insert i B))).subgroupOf (AdelicLevi₂ E (SymmetricBreakSet N (insert i B)))) α')
    (hβm : Measurable β) (hβ : IwP (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) β)
    (hCl : LevelBoundForWeight h2 (insert i B) U' J δ w μ' α') :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ (r' : ℕ) (C C' T1 : ℝ), ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
      (k : ∀ i, GC N → CochainMatrix N (δ i)), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → 0 < c → IsAdmissibleProfile N (insert i B) r' c ρ →
      (∀ v ∈ U', Chain (w v) (k v) ∧ (∀ y, k v y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k v) ≤ Bd ∧
        ∀ m : GC N, inM (SymmetricBreakSet N (insert i B)) (m : Matrix (Fin N) (Fin N) ℂ) →
          complexRelativeConstantTerm (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) (t.fi v) m = cT (SymmetricBreakSet N (insert i B)) (fun y => fk (w v) (k v) (AntidiagonalPermGL N * y)) m) →
      LeviLevelData (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) J R r Bd Set.univ t →
      ‖LevelIntegral (SymmetricBreakSet N B) μ αQ (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) t.fn β‖ ≤
        C' * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T) := by
  have hI := SymB_IB (N := N) B
  have hI' := SymB_IB (N := N) (insert i B)
  have e' := IB_insert_eq_union (N := N) B i
  have hiI : (i : ℕ) + 1 ∉ SymmetricBreakSet N B := fun e => hi ((succ_mem_symmetricBreakSet_iff B i).1 e)
  have hi2 := i.2
  obtain ⟨ru, c₀, Cu, Cu', Tu, hUN⟩ := hU d1 h2 dd fa cp E N (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) ((i : ℕ) + 1) J hI hiI (by omega) (by omega)
    e' hJo hJc μ μ' ν αQ α' hμ hμ' hν hαQ hα' ((N : ℝ) ^ 2 + 1)
  obtain ⟨c₁, hCT⟩ := hC E N (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) ((i : ℕ) + 1) J hI hiI (by omega) (by omega) e' hJo hJc ν hν
  obtain ⟨r0', hIH⟩ := hCl
  refine ⟨max ru r0', fun r hr => ?_⟩
  obtain ⟨Cc, hcc⟩ := hCT r
  obtain ⟨r', Ci, Ci', Ti, hih⟩ := hIH r ((le_max_right _ _).trans hr)
  obtain ⟨a, ha⟩ : ∃ a, a = max Cc 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := ha ▸ le_max_right _ _
  have haC : Cc ≤ a := ha ▸ le_max_left _ _
  have ha0 : 0 ≤ a := by linarith
  refine ⟨r', |Cu| + |Ci| * a + ((Fintype.card (AutomorphicRepresentationsGL.CP E) + 1 : ℕ) : ℝ) * a,
    |Cu'| + ‖c₀ * c₁‖ * (|Ci'| * a ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1)), max (max |Tu| (|Ti| * a)) 1, ?_⟩
  intro R Bd T c ρ t k hR hBd hT hc hρ hUh hL
  have hR0 : 0 ≤ R := by linarith
  have hTu : Tu * R ≤ T := ((mul_le_mul_of_nonneg_right (le_abs_self Tu) hR0).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hR0)).trans hT
  have hTi : Ti * (a * R) ≤ T := by
    have h1 : Ti * (a * R) ≤ |Ti| * a * R := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    exact (h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hR0)).trans hT
  have hT1 : 1 ≤ T := by
    have h1 : (1 : ℝ) ≤ max (max |Tu| (|Ti| * a)) 1 := le_max_right _ _
    nlinarith
  have hT0 : 0 < T := by linarith
  obtain ⟨t', hL', hcth, hct⟩ := hcc R Bd t hR hBd hL
  have hρc : ∀ j s, |ρ j s| ≤ c := fun j s => by simpa using hρ.bd j 0 (Nat.zero_le _) s
  obtain ⟨P, hPd⟩ : ∃ P, P = c ^ (N / 2) := ⟨_, rfl⟩
  have hP : 0 < P := hPd ▸ pow_pos hc _
  let G : (Fin (N / 2) → ℝ) → ℝ := fun v => P⁻¹ * ProfileProduct N (truncatedProfile N ρ) T v
  have hGm : ∀ x : AdelicGeneralLinear E N, G (halfPolygonVector h2 x) = P⁻¹ * ProfileProduct N ρ T (halfPolygonVector h2 x) := fun x => by
    simp only [G]
    rw [GP_cutP_eq_of_nonneg ρ hT0 (qv_apply_nonneg h2 x)]
  have hGabs : ∀ y, |G y| ≤ 1 := fun y => by
    simp only [G]
    rw [abs_mul, abs_of_pos (inv_pos.2 hP), inv_mul_le_iff₀ hP, mul_one, hPd]
    exact abs_GP_le_pow (abs_truncatedProfile_le hρc) T y
  have hGcs : HasCompactSupport G := (hasCompactSupport_GP_cutP hρ.supp hT0).mul_left (f := fun _ => P⁻¹)
  have hne : ∀ v, G v ≠ 0 → ProfileProduct N (truncatedProfile N ρ) T v ≠ 0 := fun v e => right_ne_zero_of_mul e
  have hup : ∀ v, G v ≠ 0 → ∀ j, v j / T - cj N j ≤ 1 / 2 := fun v e j =>
    not_lt.1 fun e' => (factor_ne_zero_of_GP_cutP_ne_zero (hne v e) j).1 (hρ.supp j _ e')
  have hGL : ∀ v, G v ≠ 0 → ∀ j, v j ≤ ((N : ℝ) ^ 2 + 1) * T := fun v e j => by
    have h1 := hup v e j
    have h2 := cj_add_half_le j
    have : v j / T ≤ (N : ℝ) ^ 2 + 1 := by linarith
    rwa [div_le_iff₀ hT0] at this
  have hgap : ∀ m ∈ AdelicLevi₂ E (N := N) (SymmetricBreakSet N B), G (halfPolygonVector h2 m) ≠ 0 →
      T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1)) := fun m _ e => by
    refine gap_sum h2 m T hT0 i ?_ (hup _ e)
    exact not_lt.1 fun e' => (factor_ne_zero_of_GP_cutP_ne_zero (hne _ e) i).1 (hρ.profileEqZeroOfNeg i (Finset.mem_insert_self _ _) _ e')
  have hun := hUN R Bd t G T β hR hBd hTu (hL.mono le_rfl ((le_max_left _ _).trans hr) le_rfl subset_rfl subset_rfl)
    hGabs hGcs (measurable_const.mul (contDiff_GP_cutP hρ.sm T).continuous.measurable) hGL hβm hβ hgap
  obtain ⟨X, hX⟩ : ∃ X, X = LevelIntegral (SymmetricBreakSet N B) μ αQ (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) t.fn β := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = LevelIntegral (SymmetricBreakSet N (insert i B)) μ' α' (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) t'.fn id := ⟨_, rfl⟩
  have eX : LevelIntegral (SymmetricBreakSet N B) μ αQ (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) t.fn β = ((P⁻¹ : ℝ) : ℂ) * X := by
    rw [hX, ← EQ_smul]
    exact EQ_g fun m _ => by rw [hGm]; ring
  have eY : LevelIntegral (SymmetricBreakSet N (insert i B)) μ' α' (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) (cTh (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) ν t.fn) id =
      ((P⁻¹ : ℝ) : ℂ) * (c₁ * Y) := by
    rw [EQ_congr hI' hcth, hY, EQ_mul, mul_left_comm, ← EQ_smul]
    congr 1
    exact EQ_g fun m _ => by rw [hGm]; ring
  rw [eX, eY] at hun
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = a * Real.exp (a * R) * Bd := ⟨_, rfl⟩
  have hBdB : Bd ≤ Bb := by
    have : 1 ≤ a * Real.exp (a * R) := by
      have := Real.one_le_exp (by positivity : 0 ≤ a * R)
      nlinarith
    rw [hBb]
    nlinarith
  have hYb := hih (a * R) Bb T c ρ t' k (by nlinarith) (hBd.trans hBdB) hTi hρ (fun v hv => by
      obtain ⟨q1, q2, q3, q4⟩ := hUh v hv
      refine ⟨q1, fun y e => ball_mono_radius (by nlinarith) (q2 y e), q3.trans hBdB, fun m hm => ?_⟩
      rw [hct v m hm, q4 m hm])
    (hL'.mono (mul_le_mul_of_nonneg_right haC hR0) le_rfl
      (by
        rw [hBb]
        exact mul_le_mul_of_nonneg_right (C_exp_le haC ha0 hR0) (by linarith)) (Set.subset_univ _) subset_rfl)
  rw [← hY, ← hPd] at hYb
  have hfin : ‖X‖ ≤ P * (Cu' * Real.exp (Cu * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)) + ‖c₀ * c₁‖ * ‖Y‖ := by
    have e1 : X = (P : ℂ) * (((P⁻¹ : ℝ) : ℂ) * X - c₀ * (((P⁻¹ : ℝ) : ℂ) * (c₁ * Y))) + c₀ * c₁ * Y := by
      have : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
      push_cast
      field_simp
      ring
    calc ‖X‖ = ‖(P : ℂ) * (((P⁻¹ : ℝ) : ℂ) * X - c₀ * (((P⁻¹ : ℝ) : ℂ) * (c₁ * Y))) + c₀ * c₁ * Y‖ := by rw [← e1]
      _ ≤ ‖(P : ℂ) * (((P⁻¹ : ℝ) : ℂ) * X - c₀ * (((P⁻¹ : ℝ) : ℂ) * (c₁ * Y)))‖ + ‖c₀ * c₁ * Y‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul (c₀ * c₁), Complex.norm_of_nonneg hP.le]
        have := mul_le_mul_of_nonneg_left hun hP.le
        linarith
  have := arith (d := Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) (norm_nonneg (c₀ * c₁)) hP
    (by positivity : 0 < Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)) hR0 ha1 (X := ‖X‖) (Y := ‖Y‖)
    (E0 := Cu' * Real.exp (Cu * R) * (Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)))
    (Cu := Cu) (Cu' := Cu') (Ci := Ci) (Ci' := Ci')
    (by simpa only [mul_assoc] using hfin) le_rfl (by
      refine hYb.trans (le_of_eq ?_)
      rw [hBb, mul_pow]
      ring)
  rw [← hX, ← hPd]
  simpa only [mul_assoc] using this
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def LeviHaarAndWeightsExist : Prop := DegreeInvariance → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
  (I I' : Finset ℕ), 1 ≤ N → (∃ μ : Measure (AdelicLeviType E N I), μ.IsHaarMeasure) ∧ (∃ ν : Measure (AdelicRelativeUnipotent E N I I'), ν.IsHaarMeasure) ∧
    (∃ α, FdW ((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) α) ∧ (∃ α, FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) α)
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
variable {N : ℕ} {I I' : Finset ℕ}
theorem inLevi_twisted_conj (hI : IsThetaStableBreakSet N I) {g y : GC N} (hg : inM I (g : Matrix (Fin N) (Fin N) ℂ))
    (hy : inM I (y : Matrix (Fin N) (Fin N) ℂ)) : inM I (((TwistedTraceFormula.thJ g)⁻¹ * y * g : GC N) : Matrix (Fin N) (Fin N) ℂ) := by
  rw [FundamentalDomainFolding.localInvolution_eq_revStarInv]
  have h1 : inM I ((UnitaryLift.stU g : GC N) : Matrix (Fin N) (Fin N) ℂ) := FundamentalDomainFolding.blockDiagonal_revStarInv hI hg
  have h2 : inM I ((((UnitaryLift.stU g : GC N))⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) := FundamentalDomainFolding.blockDiagonal_inv₂ h1
  rw [Units.val_mul, Units.val_mul]
  exact inLevi_mul (inLevi_mul h2 hy) hg
theorem inLevi_unipotentCoordinates (I I' : Finset ℕ) (u : RelativeUnipotentIndex N I I' → ℂ) : inM I (nV I I' u) := by
  intro a b e
  have h : a ≠ b := fun e' => e (by rw [e'])
  simp only [nV, Matrix.add_apply, one_apply_ne h, of_apply, zero_add]
  rw [dif_neg]
  exact fun h' => e h'.1
theorem ctl_congr_of_eq_on_inM (hs : I ⊆ I') {φ φ' : GC N → ℂ} (e : ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → φ y = φ' y)
    {m : GC N} (hm : inM I' (m : Matrix (Fin N) (Fin N) ℂ)) : complexRelativeConstantTerm I I' φ m = complexRelativeConstantTerm I I' φ' m := by
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [fM]
  split_ifs with h
  · refine e _ ?_
    exact inLevi_mul (inLevi_mono hs hm) (inLevi_unipotentCoordinates I I' u)
  · rfl
theorem adm_deriv {B : Finset (Fin (N / 2))} {r : ℕ} {c : ℝ} {ρ : Fin (N / 2) → ℝ → ℝ} (h : IsAdmissibleProfile N B r c ρ) (i : Fin (N / 2))
    {s : ℝ} (hs : deriv (ρ i) s ≠ 0) : 0 ≤ s ∧ s ≤ 1 / 2 := by
  constructor
  · by_contra e
    have e' : s < 0 := not_le.1 e
    refine hs ?_
    by_cases hi : i ∈ B
    · have : ρ i =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds e'] with x hx
        exact h.profileEqZeroOfNeg i hi x hx
      rw [this.deriv_eq]
      simp
    · have : ρ i =ᶠ[𝓝 s] fun _ => ρ i 0 := by
        filter_upwards [Iio_mem_nhds e'] with x hx
        exact h.flat i hi x (le_of_lt hx)
      rw [this.deriv_eq]
      simp
  · by_contra e
    have e' : 1 / 2 < s := not_le.1 e
    refine hs ?_
    have : ρ i =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds e'] with x hx
      exact h.supp i x hx
    rw [this.deriv_eq]
    simp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem lev_U {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R R1 Bd B1 : ℝ} {r : ℕ} {U : Finset (AutomorphicRepresentationsGL.CP E)} {w0 : AutomorphicRepresentationsGL.CP E} {t : ProductTestFunction₄ E N}
    (hL : LeviLevelData I I J R r Bd (↑U)ᶜ t) (hR : R ≤ R1) (hB : Bd ≤ B1)
    (hU : ∀ v ∈ U, v ≠ w0 → IsSmoothAlongLevi I (t.fi v) ∧ HasBoundedLeviDerivs I r (t.fi v) B1 ∧
      (∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → t.fi v y ≠ 0 → memExpEntryBall R1 y) ∧
      ∀ g ∈ (SymmetricComplexGL N).K, inM I (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) →
        t.fi v ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = t.fi v y) : LeviLevelData I I J R1 r B1 {w0}ᶜ t := by
  have hL' := hL.mono hR le_rfl hB subset_rfl subset_rfl
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, hL'.jinv, hL'.finite_compactSupport, hL'.finite_bound₂, hL'.finite_support_condition, hL'.finite_invariance⟩
  all_goals
    by_cases e : v ∈ U
  · exact (hU v e hv).1
  · exact hL'.sm v e
  · exact (hU v e hv).2.1
  · exact hL'.bd v e
  · exact (hU v e hv).2.2.1
  · exact hL'.sup v e
  · exact (hU v e hv).2.2.2
  · exact hL'.inv v e
theorem constantTerm_place_data (hI : IsThetaStableBreakSet N I) {φ f : GC N → ℂ} {r : ℕ} {b R1 : ℝ} (e : ∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → φ m = f m)
    (h1 : IsSmoothAlongLevi I f) (h2 : HasBoundedLeviDerivs I r f b) (h3 : ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → f y ≠ 0 → memExpEntryBall R1 y)
    (h4 : ∀ g ∈ (SymmetricComplexGL N).K, inM I (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) →
      f ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = f y) :
    IsSmoothAlongLevi I φ ∧ HasBoundedLeviDerivs I r φ b ∧ (∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) → φ y ≠ 0 → memExpEntryBall R1 y) ∧
      ∀ g ∈ (SymmetricComplexGL N).K, inM I (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, inM I (y : Matrix (Fin N) (Fin N) ℂ) →
        φ ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = φ y :=
  ⟨isSmoothAlongLevi_congr h1 fun y hy => (e y hy).symm, hasBoundedLeviDerivs_congr h2 fun y hy => (e y hy).symm,
    fun y hy ne => h3 y hy (by rwa [← e y hy]), fun g hg hm y hy => by
      rw [e _ (inLevi_twisted_conj hI hm hy), e y hy, h4 g hg hm y hy]⟩
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
def NextLevelConclusion (h2 : DegreeSupermodularNorthcott) (B : Finset (Fin (N / 2))) (i : Fin (N / 2)) (U' : Finset (AutomorphicRepresentationsGL.CP E)) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i))
    (μ : Measure (AdelicLeviType E N (SymmetricBreakSet N B))) (αQ : AdelicLeviType E N (SymmetricBreakSet N B) → ℝ) (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N) (r r' : ℕ) (C C' T1 : ℝ) : Prop :=
  ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
      (k : ∀ i, GC N → CochainMatrix N (δ i)), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → 0 < c → IsAdmissibleProfile N (insert i B) r' c ρ →
      (∀ v ∈ U', Chain (w v) (k v) ∧ (∀ y, k v y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k v) ≤ Bd ∧
        ∀ m : GC N, inM (SymmetricBreakSet N (insert i B)) (m : Matrix (Fin N) (Fin N) ℂ) →
          complexRelativeConstantTerm (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) (t.fi v) m = cT (SymmetricBreakSet N (insert i B)) (fun y => fk (w v) (k v) (AntidiagonalPermGL N * y)) m) →
      LeviLevelData (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) J R r Bd Set.univ t →
      ‖LevelIntegral (SymmetricBreakSet N B) μ αQ (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) t.fn β‖ ≤
        C' * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T)
theorem term_arith {X Ci Ci' P W R a : ℝ} {d : ℕ} (hP : 0 < P) (hW : 0 < W) (hR : 0 ≤ R) (ha : 1 ≤ a) {S : ℝ} (hS : |Ci| ≤ S)
    (hX : X ≤ Ci' * P * Real.exp (Ci * (a * R)) * ((2 * a * Real.exp (a * R)) ^ d * W)) :
    X ≤ |Ci'| * (2 * a) ^ d * P * Real.exp ((S * a + d * a) * R) * W := by
  have ha0 : 0 ≤ a := by linarith
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS
  have e : Real.exp ((S * a + d * a) * R) = Real.exp (S * (a * R)) * Real.exp (a * R) ^ d := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  refine hX.trans ?_
  have h3 : Real.exp (Ci * (a * R)) ≤ Real.exp (S * (a * R)) := exp_mul_le ((le_abs_self _).trans hS) (by positivity)
  have h7 : Ci' * P * Real.exp (Ci * (a * R)) ≤ |Ci'| * P * Real.exp (S * (a * R)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hP.le) h3 (Real.exp_pos _).le (by positivity)
  have := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ (2 * a) ^ d * Real.exp (a * R) ^ d * W)
  rw [mul_pow]
  nlinarith
theorem step_of_field_hypothesis [DecidableEq (AutomorphicRepresentationsGL.CP E)] (hIB : LeviIntegrationByParts) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
    (h0 : ConstantTermIsLevelData (N := N)) (hcmp : ConstantTermsCompose (N := N)) (hNpos : 0 < N / 2)
    {B : Finset (Fin (N / 2))} {U : Finset (AutomorphicRepresentationsGL.CP E)} {w0 : AutomorphicRepresentationsGL.CP E}
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)}
    (hch : ∀ i, i ∉ B → Cl h2 (insert i B) (U.erase w0) J δ w)
    (μ : Measure (AdelicLeviType E N (SymmetricBreakSet N B))) (α : AdelicLeviType E N (SymmetricBreakSet N B) → ℝ) (hμ : μ.IsHaarMeasure)
    (hα : FdW ((RationalLeviTwoPowerGroup E (N := N) (SymmetricBreakSet N B)).subgroupOf (AdelicLevi₂ E (SymmetricBreakSet N B))) α) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∀ CL : ℝ, ∃ (r' : ℕ) (C C' T1 : ℝ), ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
      (k : ∀ i, GC N → CochainMatrix N (δ i)) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → IsAdmissibleProfile N B r' c ρ →
      (∀ i ∈ U, i ≠ w0 → Chain (w i) (k i) ∧ (∀ y, k i y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k i) ≤ Bd ∧
        ∀ m : GC N, inM (SymmetricBreakSet N B) (m : Matrix (Fin N) (Fin N) ℂ) → t.fi i m = cT (SymmetricBreakSet N B) (fun y => fk (w i) (k i) (AntidiagonalPermGL N * y)) m) →
      IsLeviAdmissibleField (SymmetricBreakSet N B) ψ (CL * R) r (CL * Real.exp (CL * R) * Bd) →
      (∀ m : GC N, inM (SymmetricBreakSet N B) (m : Matrix (Fin N) (Fin N) ℂ) → t.fi w0 m = dv ψ m) →
      LeviLevelData (SymmetricBreakSet N B) (SymmetricBreakSet N B) J R r Bd (↑U)ᶜ t →
      ‖LevelIntegral (SymmetricBreakSet N B) μ α (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m) t.fn id‖ ≤
        C' * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T) := by
  classical
  have hI := SymB_IB (N := N) B
  obtain ⟨Cb, Tb, hIBP⟩ := hIB d1 h2 dd fa cp E N (SymmetricBreakSet N B) J hI hJo hJc
  have hN1 : 1 ≤ N := by omega
  choose αQ hαQ using fun n : ℕ => (hF d1 E N (SymmetricBreakSet N B) (SymmetricBreakSet N B ∪ {n, N - n}) hN1).2.2.2
  choose β hβm hβ using fun n : ℕ => hW E N (SymmetricBreakSet N B) (SymmetricBreakSet N B ∪ {n, N - n}) Finset.subset_union_left
  have hc : ∀ i : Fin (N / 2), ∃ r0 : ℕ, i ∉ B → ∀ r ≥ r0, ∃ (r' : ℕ) (C C' T1 : ℝ),
      NextLevelConclusion h2 B i (U.erase w0) J δ w μ (αQ ((i : ℕ) + 1)) (β ((i : ℕ) + 1)) r r' C C' T1 := by
    intro i
    by_cases hi : i ∈ B
    · exact ⟨0, fun h => (h hi).elim⟩
    have e := IB_insert_eq_union (N := N) B i
    obtain ⟨⟨μ', hμ'⟩, _, ⟨α', hα'⟩, _⟩ := hF d1 E N (SymmetricBreakSet N (insert i B)) ∅ hN1
    obtain ⟨_, ⟨ν, hν⟩, _, _⟩ := hF d1 E N (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) hN1
    have a1 := hαQ ((i : ℕ) + 1)
    have a2 := hβ ((i : ℕ) + 1)
    rw [← e] at a1 a2
    obtain ⟨r0, hr0⟩ := child hU hC d1 h2 dd fa cp hi hJo hJc μ (αQ ((i : ℕ) + 1)) (β ((i : ℕ) + 1)) μ' α' ν hμ hμ' hν a1 hα'
      (hβm _) a2 (hch i hi μ' α' hμ' hα')
    exact ⟨r0, fun _ => hr0⟩
  choose r0 hr0 using hc
  refine ⟨Finset.univ.sup r0 + 1, fun r hr CL => ?_⟩
  have hr1 : 1 ≤ r := by omega
  have hri : ∀ i, r0 i ≤ r := fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)
  have hc2 : ∀ i : Fin (N / 2), ∃ (r' : ℕ) (C C' T1 : ℝ), i ∉ B →
      NextLevelConclusion h2 B i (U.erase w0) J δ w μ (αQ ((i : ℕ) + 1)) (β ((i : ℕ) + 1)) r r' C C' T1 := by
    intro i
    by_cases hi : i ∈ B
    · exact ⟨0, 0, 0, 0, fun h => (h hi).elim⟩
    obtain ⟨r', C, C', T1, h⟩ := hr0 i hi r (hri i)
    exact ⟨r', C, C', T1, fun _ => h⟩
  choose rf Cf Cf' Tf hf using hc2
  choose Cv hCv using fun v => h0 (δ v) (w v) (SymmetricBreakSet N B) hI r
  obtain ⟨a, hadef⟩ : ∃ a, a = 1 + |CL| + ∑ v, |Cv v| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ v, |Cv v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha1 : 1 ≤ a := by rw [hadef]; linarith [abs_nonneg CL]
  have haL : CL ≤ a := by rw [hadef]; linarith [le_abs_self CL]
  have haV : ∀ v, Cv v ≤ a := fun v => by
    have := Finset.single_le_sum (f := fun v => |Cv v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
    rw [hadef]
    linarith [le_abs_self (Cv v), abs_nonneg CL]
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card (AutomorphicRepresentationsGL.CP E) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, |Cf i| := ⟨_, rfl⟩
  have hSi : ∀ i, |Cf i| ≤ S := fun i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => |Cf i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨Tm, hTm⟩ : ∃ Tm, Tm = |Tb| + ∑ i, |Tf i| := ⟨_, rfl⟩
  have hTm0 : 0 ≤ Tm := by
    rw [hTm]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨1 + ∑ i, rf i, S * a + d * a, (∑ i, |Cf' i|) * (2 * a) ^ d, Tm * a + 1, ?_⟩
  intro R Bd T c ρ t k ψ hR hBd hT hρ hUh hψ hdv hL
  have hR0 : 0 ≤ R := by linarith
  have hρc : ∀ j s, |ρ j s| ≤ c := fun j s => by simpa using hρ.bd j 0 (Nat.zero_le _) s
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hρc ⟨0, hNpos⟩ 0)
  have hP0 : 0 ≤ c ^ (N / 2) := pow_nonneg hc0 _
  have hT1 : 1 ≤ T := by nlinarith [mul_nonneg hTm0 ha0]
  have hT0 : 0 < T := by linarith
  have hTa : Tm * (a * R) ≤ T := by nlinarith [mul_nonneg (mul_nonneg hTm0 ha0) hR0]
  rcases hc0.eq_or_lt with hc00 | hcpos
  · have : ∀ m : AdelicGeneralLinear E N, ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m = 0 := fun m => by
      have : ProfileProduct N ρ T (halfPolygonVector h2 m) = 0 := by
        have := abs_GP_le_pow hρc T (halfPolygonVector h2 m)
        rw [← hc00, zero_pow hNpos.ne'] at this
        exact abs_nonpos_iff.1 this
      rw [this, zero_mul]
    rw [EQ_zero this, ← hc00, zero_pow hNpos.ne']
    simp
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = a * R := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = a * Real.exp (a * R) * Bd := ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by linarith
  have hRR1 : R ≤ R1 := by rw [hR1]; nlinarith
  have hone : 1 ≤ a * Real.exp (a * R) := by
    have := Real.one_le_exp (by positivity : 0 ≤ a * R)
    nlinarith
  have hBdq : Bd ≤ Bq := by rw [hBq]; nlinarith
  have hBq2 : Bq ≤ 2 * Bq := by linarith
  have hψ' : IsLeviAdmissibleField (SymmetricBreakSet N B) ψ R1 r Bq := hψ.mono (by rw [hR1]; exact mul_le_mul_of_nonneg_right haL hR0)
    (by rw [hBq]; exact mul_le_mul_of_nonneg_right (C_exp_le haL ha0 hR0) hBd0)
  have hLw : LeviLevelData (SymmetricBreakSet N B) (SymmetricBreakSet N B) J R1 r (2 * Bq) {w0}ᶜ t := lev_U hL hRR1 (hBdq.trans hBq2) fun v hv hv' => by
    obtain ⟨p1, p2, p3, p4⟩ := hUh v hv hv'
    obtain ⟨s1, s2, s3, s4⟩ := hCv v R Bd (k v) hR p1 p2 p3
    exact constantTerm_place_data hI p4 s1 (HasBoundedLeviDerivs.mono s2 le_rfl (le_trans
      (by rw [hBq]; exact mul_le_mul_of_nonneg_right (C_exp_le (haV v) ha0 hR0) hBd0) hBq2))
      (fun y hy e => ball_mono_radius (by rw [hR1]; exact mul_le_mul_of_nonneg_right (haV v) hR0) (s3 y hy e)) s4
  have hG : ∀ x : AdelicGeneralLinear E N, ProfileProduct N (truncatedProfile N ρ) T (halfPolygonVector h2 x) = ProfileProduct N ρ T (halfPolygonVector h2 x) := fun x => GP_cutP_eq_of_nonneg ρ hT0 (qv_apply_nonneg h2 x)
  have hup : ∀ v, ProfileProduct N (truncatedProfile N ρ) T v ≠ 0 → ∀ j, v j / T - cj N j ≤ 1 / 2 := fun v e j =>
    not_lt.1 fun e' => (factor_ne_zero_of_GP_cutP_ne_zero e j).1 (hρ.supp j _ e')
  have gap3 : ∀ m ∈ AdelicLevi₂ E (N := N) (SymmetricBreakSet N B), ProfileProduct N (truncatedProfile N ρ) T (halfPolygonVector h2 m) ≠ 0 → standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m = 1 → ∀ j ∈ SymmetricBreakSet N B,
      T ≤ (adelicDegreeFunction h2 m).gap j + (adelicDegreeFunction h2 m).gap (N - j) := by
    intro m _ e _ j hj
    have key : ∀ j0 ∈ B, T ≤ (adelicDegreeFunction h2 m).gap ((j0 : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((j0 : ℕ) + 1)) := fun j0 hj0 =>
      gap_sum h2 m T hT0 j0 (not_lt.1 fun e' => (factor_ne_zero_of_GP_cutP_ne_zero e j0).1 (hρ.profileEqZeroOfNeg j0 hj0 _ e')) (hup _ e)
    simp only [SymmetricBreakSet, Finset.mem_union, Finset.mem_image] at hj
    rcases hj with ⟨j0, h, rfl⟩ | ⟨j0, h, rfl⟩
    · exact key j0 h
    · have := j0.2
      have e2 : N - (N - ((j0 : ℕ) + 1)) = (j0 : ℕ) + 1 := by omega
      rw [e2, add_comm]
      exact key j0 h
  have gap4 : ∀ m ∈ AdelicLevi₂ E (N := N) (SymmetricBreakSet N B), ∀ i : Fin (N / 2), fderiv ℝ (ProfileProduct N (truncatedProfile N ρ) T) (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
      T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1)) := by
    intro m _ i e
    rw [fderiv_truncatedProfileProduct hρ.sm hT0 (qv_apply_nonneg h2 m) i] at e
    have e2 := factor_ne_zero_of_GP_ne_zero (right_ne_zero_of_mul e)
    have ei : deriv (ρ i) (halfPolygonVector h2 m i / T - cj N i) ≠ 0 := by simpa using e2 i
    refine gap_sum h2 m T hT0 i (adm_deriv hρ i ei).1 fun j => ?_
    by_cases ej : j = i
    · subst ej
      exact (adm_deriv hρ j ei).2
    · have := e2 j
      rw [Function.update_of_ne ej] at this
      exact not_lt.1 fun e' => this (hρ.supp j _ e')
  have hTmb : |Tb| ≤ Tm := by
    rw [hTm]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => abs_nonneg (Tf i)]
  have hTmi : ∀ i, |Tf i| ≤ Tm := fun i => by
    have := Finset.single_le_sum (f := fun i => |Tf i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hTm]
    linarith [abs_nonneg Tb]
  have hTx : ∀ x, |x| ≤ Tm → x * R1 ≤ T := fun x hx => by
    have h1 : x * R1 ≤ Tm * R1 := mul_le_mul_of_nonneg_right ((le_abs_self x).trans hx) (by rw [hR1]; positivity)
    rw [hR1] at h1 ⊢
    linarith
  have h1R : 1 ≤ R1 := by linarith
  have hmain := hIBP r R1 (2 * Bq) w0 ψ t (ProfileProduct N (truncatedProfile N ρ) T) T μ α αQ β h1R hr1 (hTx _ hTmb) hμ (hψ'.mono le_rfl hBq2) hLw
    hdv (contDiff_GP_cutP hρ.sm T) (hasCompactSupport_GP_cutP hρ.supp hT0) gap3 gap4 hα hαQ hβ
  have e0 : LevelIntegral (SymmetricBreakSet N B) μ α (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m) t.fn id =
      LevelIntegral (SymmetricBreakSet N B) μ α (fun m => ProfileProduct N (truncatedProfile N ρ) T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m) t.fn id := EQ_g fun m _ => by rw [hG]
  rw [e0, hmain, norm_neg, ← hd]
  obtain ⟨P, hPd⟩ : ∃ P, P = c ^ (N / 2) := ⟨_, rfl⟩
  have hP : 0 < P := hPd ▸ pow_pos hcpos _
  rw [← hPd]
  obtain ⟨W, hWd⟩ : ∃ W, W = Bd ^ d * Real.exp (-T) := ⟨_, rfl⟩
  have hW' : 0 < W := by rw [hWd]; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (2 * a) ^ d * P * Real.exp ((S * a + d * a) * R) * W := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hterm : ∀ i : Fin (N / 2), ‖(if (i : ℕ) + 1 ∈ SymmetricBreakSet N B then 0 else
      LevelIntegral (SymmetricBreakSet N B) μ (αQ ((i : ℕ) + 1)) (fun m => fderiv ℝ (ProfileProduct N (truncatedProfile N ρ) T) (halfPolygonVector h2 m) (Pi.single i 1) *
        standardFlagPolygonIndicator h2 (SymmetricBreakSet N B ∪ {(i : ℕ) + 1, N - ((i : ℕ) + 1)}) m)
        (t.upd w0 fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1)) : ℂ)‖ ≤ |Cf' i| * Z := by
    intro i
    split_ifs with hmem
    · rw [norm_zero]
      positivity
    have hi : i ∉ B := fun h => hmem ((succ_mem_symmetricBreakSet_iff B i).2 h)
    have e := IB_insert_eq_union (N := N) B i
    rw [← e]
    have hsub : SymmetricBreakSet N B ⊆ SymmetricBreakSet N (insert i B) := e ▸ Finset.subset_union_left
    have e1 : LevelIntegral (SymmetricBreakSet N B) μ (αQ ((i : ℕ) + 1)) (fun m => fderiv ℝ (ProfileProduct N (truncatedProfile N ρ) T) (halfPolygonVector h2 m) (Pi.single i 1) *
        standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) (t.upd w0 fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1)) =
        ((T⁻¹ : ℝ) : ℂ) * LevelIntegral (SymmetricBreakSet N B) μ (αQ ((i : ℕ) + 1)) (fun m => ProfileProduct N (Function.update ρ i (deriv (ρ i))) T (halfPolygonVector h2 m) *
          standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) (t.upd w0 fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1)) := by
      rw [← EQ_smul]
      exact EQ_g fun m _ => by rw [fderiv_truncatedProfileProduct hρ.sm hT0 (qv_apply_nonneg h2 m) i]; ring
    have hX := hf i hi R1 (2 * Bq) T c (Function.update ρ i (deriv (ρ i))) (t.upd w0 fun y => lq ((i : ℕ) + 1) (ψ y)) k h1R
      (by linarith) (hTx _ (hTmi i)) hcpos
      (AdmP.der (AdmP.mono hρ (by
        have := Finset.single_le_sum (f := rf) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega)) hi)
      (fun v hv => by
        have hv1 : v ≠ w0 := Finset.ne_of_mem_erase hv
        obtain ⟨p1, p2, p3, p4⟩ := hUh v (Finset.mem_of_mem_erase hv) hv1
        refine ⟨p1, fun y e' => ball_mono_radius hRR1 (p2 y e'), p3.trans (by linarith), fun m hm => ?_⟩
        have : (t.upd w0 fun y => lq ((i : ℕ) + 1) (ψ y)).fi v = t.fi v := by
          simp only [ProductTestFunction₄.upd]
          convert Function.update_of_ne hv1 _ _
        rw [this, ctl_congr_of_eq_on_inM hsub p4 hm, ← hcmp (δ v) (w v) (SymmetricBreakSet N B) (SymmetricBreakSet N (insert i B)) (k v) hsub p1 m hm])
      (levelData_update_linearForm hsub (by rw [e]; simp) (by rw [e]; simp) hLw hψ' le_rfl)
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hT0.le)]
    have hX2 := term_arith (d := d) (X := ‖LevelIntegral (SymmetricBreakSet N B) μ (αQ ((i : ℕ) + 1)) (fun m => ProfileProduct N (Function.update ρ i (deriv (ρ i))) T (halfPolygonVector h2 m) *
          standardFlagPolygonIndicator h2 (SymmetricBreakSet N (insert i B)) m) (t.upd w0 fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1))‖) (Ci := Cf i) (Ci' := Cf' i)
      hP hW' hR0 ha1 (hSi i) (hX.trans (le_of_eq (by
        rw [← hd, ← hPd, hR1, hBq, hWd]
        ring)))
    calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hT1) (norm_nonneg _)
      _ ≤ _ := by
        rw [one_mul, hZ]
        exact hX2.trans (le_of_eq (by ring))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, hZ, hWd]
  ring
theorem step [DecidableEq (AutomorphicRepresentationsGL.CP E)] (hIB : LeviIntegrationByParts) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
    (hLL : LocLem' (N := N)) (h0 : ConstantTermIsLevelData (N := N)) (hcmp : ConstantTermsCompose (N := N))
    {B : Finset (Fin (N / 2))} (hB : B.Nonempty) {U : Finset (AutomorphicRepresentationsGL.CP E)} {w0 : AutomorphicRepresentationsGL.CP E} (hw0 : w0 ∈ U)
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)}
    (hch : ∀ i, i ∉ B → Cl h2 (insert i B) (U.erase w0) J δ w) : Cl h2 B U J δ w := by
  intro μ α hμ hα
  obtain ⟨j, hj⟩ := id hB
  have hNpos : 0 < N / 2 := j.pos
  have hne : (SymmetricBreakSet N B).Nonempty := ⟨(j : ℕ) + 1, (succ_mem_symmetricBreakSet_iff B j).2 hj⟩
  obtain ⟨r0, h⟩ := step_of_field_hypothesis hIB hU hC hW hF d1 h2 dd fa cp h0 hcmp hNpos hJo hJc hch μ α hμ hα
  refine ⟨r0, fun r hr => ?_⟩
  obtain ⟨CL, hCL⟩ := hLL (δ w0) (w w0) (SymmetricBreakSet N B) (SymB_IB B) hne r
  obtain ⟨r', C, C', T1, hb⟩ := h r hr CL
  refine ⟨r', C, C', T1, fun R Bd T c ρ t k hR hBd hT hρ hUh hL => ?_⟩
  obtain ⟨q1, q2, q3, q4⟩ := hUh w0 hw0
  obtain ⟨ψ, hψ, hdv⟩ := hCL R Bd (k w0) hR q1 q2 q3
  exact hb R Bd T c ρ t k ψ hR hBd hT hρ (fun v hv _ => hUh v hv) hψ (fun m hm => by rw [q4 m hm, hdv m hm]) hL
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
section
open Matrix Topology
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace RightDerivativeLeibniz
open UnitaryBaseChange
variable {N : ℕ} {I : Finset ℕ}
theorem rightDeriv_mul {f h : GC N → ℂ} (hf : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) (hh : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG h) (Z : (SymmetricComplexGL N).g) :
    rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (fun y => f y * h y) = fun x => rightLieDerivative₂ (SymmetricComplexGL N).toLG Z f x * h x + f x * rightLieDerivative₂ (SymmetricComplexGL N).toLG Z h x := by
  funext x
  have c := (hf.hR Z x).fun_mul (hh.hR Z x)
  simp only [(SymmetricComplexGL N).toLG.ex_zero, mul_one] at c
  exact c.deriv
theorem dRl_add {f g : GC N → ℂ} (hf : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) (hg : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG g) (l : List (SymmetricComplexGL N).g) :
    C.iteratedRightDeriv l (fun y => f y + g y) = fun x => C.iteratedRightDeriv l f x + C.iteratedRightDeriv l g x := by
  have := ComplexConstantTerm.iteratedRightDeriv_mul_add 1 hf hg l
  simpa only [one_mul] using this
theorem hasBoundedLeviDerivs_rightDeriv {f : GC N → ℂ} {n : ℕ} {B : ℝ} (h : C.HasBoundedLeviDerivs I (n + 1) f B) {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1)
    (hu : ∀ a b, ‖Z.1 a b‖ ≤ 1) : C.HasBoundedLeviDerivs I n (rightLieDerivative₂ (SymmetricComplexGL N).toLG Z f) B := fun l hl hw x hx => by
  rw [← ComplexConstantTerm.dRl_snoc]
  refine h _ (by simpa using hl) (fun W hW => ?_) x hx
  rcases List.mem_append.1 hW with e | e
  · exact hw W e
  · obtain rfl := List.mem_singleton.1 e; exact ⟨hZ, hu⟩
theorem mul_aux (n : ℕ) : ∀ (f h : GC N → ℂ) (B1 B2 : ℝ), IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f → IsLocallySmoothRestriction (SymmetricComplexGL N).toLG h → 0 ≤ B1 → 0 ≤ B2 →
    C.HasBoundedLeviDerivs I n f B1 → C.HasBoundedLeviDerivs I n h B2 → C.HasBoundedLeviDerivs I n (fun y => f y * h y) (2 ^ n * (B1 * B2)) := by
  induction n with
  | zero =>
    intro f h B1 B2 sf sh p1 p2 b1 b2 l hl hw x hx
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have a1 : ‖f x‖ ≤ B1 := b1 [] (by simp) (by simp) x hx
    have a2 : ‖h x‖ ≤ B2 := b2 [] (by simp) (by simp) x hx
    show ‖f x * h x‖ ≤ _
    rw [norm_mul, pow_zero, one_mul]
    exact mul_le_mul a1 a2 (norm_nonneg _) p1
  | succ n ih =>
    intro f h B1 B2 sf sh p1 p2 b1 b2 l hl hw x hx
    have P : 0 ≤ B1 * B2 := mul_nonneg p1 p2
    have Q : (0 : ℝ) ≤ 2 ^ n := by positivity
    by_cases hn : l.length ≤ n
    · refine (ih f h B1 B2 sf sh p1 p2 (b1.mono (by omega) le_rfl) (b2.mono (by omega) le_rfl) l hn hw x hx).trans ?_
      rw [pow_succ]
      nlinarith [mul_nonneg Q P]
    · obtain ⟨l', Z, rfl⟩ := ComplexConstantTerm.snoc_of (l := l) (by rintro rfl; simp at hn)
      have len : l'.length ≤ n := by simpa using hl
      have hw' : ∀ W ∈ l', inM I W.1 ∧ ∀ a b, ‖W.1 a b‖ ≤ 1 := fun W hW => hw W (by simp [hW])
      obtain ⟨hZ, hu⟩ := hw Z (by simp)
      rw [ComplexConstantTerm.dRl_snoc, rightDeriv_mul sf sh, dRl_add ((sf.smooth_rightLieDerivative Z).mul sh) (sf.mul (sh.smooth_rightLieDerivative Z))]
      have a1 := ih _ h B1 B2 (sf.smooth_rightLieDerivative Z) sh p1 p2 (hasBoundedLeviDerivs_rightDeriv b1 hZ hu) (b2.mono (by omega) le_rfl) l' len hw' x hx
      have a2 := ih f _ B1 B2 sf (sh.smooth_rightLieDerivative Z) p1 p2 (b1.mono (by omega) le_rfl) (hasBoundedLeviDerivs_rightDeriv b2 hZ hu) l' len hw' x hx
      refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
      ring
theorem one_M : inM I ((1 : GC N) : Matrix (Fin N) (Fin N) ℂ) := fun a b h => by
  have : a ≠ b := fun e => h (by rw [e])
  simpa using Matrix.one_apply_ne this
def SmoothTransitionDeriv (k : ℕ) : ℝ → ℝ := iteratedDeriv k Real.smoothTransition
theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
theorem hasDerivAt_Wk (k : ℕ) (u : ℝ) : HasDerivAt (SmoothTransitionDeriv k) (SmoothTransitionDeriv (k + 1) u) u := by
  have d : Differentiable ℝ (iteratedDeriv k Real.smoothTransition) :=
    contDiff_smoothTransition.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
  have := (d u).hasDerivAt
  rw [show SmoothTransitionDeriv (k + 1) u = deriv (iteratedDeriv k Real.smoothTransition) u by
    simp only [SmoothTransitionDeriv, iteratedDeriv_succ]]
  exact this
theorem continuous_Wk (k : ℕ) : Continuous (SmoothTransitionDeriv k) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_Wk k u).continuousAt
theorem Wk_succ_eventuallyEq_zero (k : ℕ) {u : ℝ} (hu : u ∉ Set.Icc (0 : ℝ) 1) : SmoothTransitionDeriv (k + 1) =ᶠ[𝓝 u] fun _ => 0 := by
  induction k generalizing u with
  | zero =>
    have key : ∀ v : ℝ, v ∉ Set.Icc (0 : ℝ) 1 → SmoothTransitionDeriv 1 v = 0 := fun v hv => by
      have e : SmoothTransitionDeriv 1 v = deriv Real.smoothTransition v := by simp [SmoothTransitionDeriv]
      rw [e]
      rcases lt_or_ge v 0 with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 v] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with w hw using Real.smoothTransition.zero_of_nonpos (le_of_lt hw)
        simpa using this.deriv_eq
      · have h1 : 1 < v := by
          by_contra h2
          exact hv ⟨h, not_lt.1 h2⟩
        have : Real.smoothTransition =ᶠ[𝓝 v] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with w hw using Real.smoothTransition.one_of_one_le (le_of_lt hw)
        simpa using this.deriv_eq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with v hv using key v hv
  | succ k ih =>
    have o : IsOpen (Set.Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
    filter_upwards [o.mem_nhds hu] with v hv
    have := (ih hv).deriv_eq
    simpa [SmoothTransitionDeriv, iteratedDeriv_succ] using this
theorem exists_abs_Wk_le (k : ℕ) : ∃ M : ℝ, ∀ x, |SmoothTransitionDeriv k x| ≤ M := by
  cases k with
  | zero =>
    refine ⟨1, fun x => ?_⟩
    have e : SmoothTransitionDeriv 0 x = Real.smoothTransition x := by simp [SmoothTransitionDeriv]
    rw [e, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  | succ k =>
    have c : HasCompactSupport (SmoothTransitionDeriv (k + 1)) :=
      HasCompactSupport.intro isCompact_Icc fun x hx => (Wk_succ_eventuallyEq_zero k hx).eq_of_nhds
    obtain ⟨M, hM⟩ := (continuous_Wk (k + 1)).bounded_above_of_compact_support c
    exact ⟨M, fun x => by simpa using hM x⟩
theorem dR_comp_eq_mul {W W' : ℝ → ℝ} (hW : ∀ u, HasDerivAt W (W' u) u) {tt : GC N → ℝ}
    (hadd : ∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m') {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1)
    {l : ℝ} (hl : HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s)) l 0) (x : GC N) (hx : inM I x.val) :
    rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (fun y => ((W (tt y) : ℝ) : ℂ)) x = (l : ℂ) * ((W' (tt x) : ℝ) : ℂ) := by
  have t0 : tt 1 = 0 := by
    have := hadd 1 1 one_M one_M
    rw [mul_one] at this
    linarith
  have e0 : tt ((SymmetricComplexGL N).ex Z 0) = 0 := by rw [(SymmetricComplexGL N).toLG.ex_zero]; exact t0
  have hs : HasDerivAt (fun s => tt x + tt ((SymmetricComplexGL N).ex Z s)) l 0 := hl.const_add _
  have hw : HasDerivAt W (W' (tt x)) (tt x + tt ((SymmetricComplexGL N).ex Z 0)) := by rw [e0, add_zero]; exact hW _
  have hc := (HasDerivAt.comp (0 : ℝ) hw hs).ofReal_comp
  have fe : (fun t => ((W (tt (x * (SymmetricComplexGL N).ex Z t)) : ℝ) : ℂ)) = fun t => ((W (tt x + tt ((SymmetricComplexGL N).ex Z t)) : ℝ) : ℂ) :=
    funext fun t => by rw [hadd x _ hx (ComplexConstantTerm.ex_M hZ t)]
  show deriv (fun t => ((W (tt (x * (SymmetricComplexGL N).ex Z t)) : ℝ) : ℂ)) 0 = _
  rw [fe]
  have := hc.deriv
  simp only [Function.comp_def] at this
  rw [this]
  push_cast
  ring
theorem step_aux {tt : GC N → ℝ} {L : ℝ}
    (hadd : ∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m')
    (hder : ∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → (∀ a b, ‖Z.1 a b‖ ≤ 1) → ∃ l : ℝ, |l| ≤ L ∧ HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s)) l 0)
    {Mb : ℕ → ℝ} (hM : ∀ k x, |SmoothTransitionDeriv k x| ≤ Mb k) (n : ℕ) : ∀ (k : ℕ) (l : List (SymmetricComplexGL N).g), l.length = n → ComplexConstantTerm.IsUnitLeviDirectionList I l →
    ∀ x : GC N, inM I x.val → ‖C.iteratedRightDeriv l (fun y => ((SmoothTransitionDeriv k (tt y) : ℝ) : ℂ)) x‖ ≤ |L| ^ n * Mb (k + n) := by
  induction n with
  | zero =>
    intro k l hl _ x hx
    obtain rfl := List.length_eq_zero_iff.1 hl
    show ‖((SmoothTransitionDeriv k (tt x) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul]
    exact hM k _
  | succ n ih =>
    intro k l hl hU x hx
    obtain ⟨l', Z, rfl⟩ := ComplexConstantTerm.snoc_of (l := l) (by rintro rfl; simp at hl)
    have len : l'.length = n := by simpa using hl
    have U' : ComplexConstantTerm.IsUnitLeviDirectionList I l' := fun W hW => hU W (by simp [hW])
    obtain ⟨hZ, hu⟩ := hU Z (by simp)
    obtain ⟨c, hc, hd⟩ := hder Z hZ hu
    rw [ComplexConstantTerm.dRl_snoc, C.LevelDataPolygons.dRl_congr (φ' := fun y => (c : ℂ) * ((SmoothTransitionDeriv (k + 1) (tt y) : ℝ) : ℂ))
      (fun y hy => dR_comp_eq_mul (hasDerivAt_Wk k) hadd hZ hd y hy) l' (fun W hW => (U' W hW).1) x hx, C.LevelDataPolygons.dRl_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have a := ih (k + 1) l' len U' x hx
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [e] at a
    have c1 : |c| ≤ |L| := hc.trans (le_abs_self L)
    calc _ ≤ |L| * (|L| ^ n * Mb (k + (n + 1))) := mul_le_mul c1 a (norm_nonneg _) (abs_nonneg _)
      _ = _ := by ring
end RightDerivativeLeibniz
open RightDerivativeLeibniz in
theorem bdMul : BdMul := fun N I r f h B1 B2 sf sh p1 p2 b1 b2 => mul_aux r f h B1 B2 sf sh p1 p2 b1 b2
open RightDerivativeLeibniz in
theorem bdStep : BdStep := fun N I r L => by
  choose Mb0 hM0 using exists_abs_Wk_le
  have hM : ∀ k x, |SmoothTransitionDeriv k x| ≤ |Mb0 k| := fun k x => (hM0 k x).trans (le_abs_self _)
  have nn : ∀ n ∈ Finset.range (r + 1), 0 ≤ |L| ^ n * |Mb0 n| := fun n _ => by positivity
  refine ⟨∑ n ∈ Finset.range (r + 1), |L| ^ n * |Mb0 n|, Finset.sum_nonneg nn, fun tt _ hadd hder l hl hU x hx => ?_⟩
  have a := step_aux hadd hder hM l.length 0 l rfl hU x hx
  have e : (fun y => ((SmoothTransitionDeriv 0 (tt y) : ℝ) : ℂ)) = fun y => ((Real.smoothTransition (tt y) : ℝ) : ℂ) := by
    funext y; simp [SmoothTransitionDeriv]
  rw [e, zero_add] at a
  exact a.trans (Finset.single_le_sum nn (Finset.mem_range.2 (by omega)))
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
