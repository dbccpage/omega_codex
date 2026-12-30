import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LevelData
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviProjection
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonInvariance
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.IwasawaIntegration
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Folding
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.EmptyLevel
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Duality
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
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
theorem cl_all (hIB : LeviIntegrationByParts) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
    (hLL : LocLem' (N := N)) (h0 : ConstantTermIsLevelData (N := N)) (hcmp : ConstantTermsCompose (N := N))
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)} (p : ℕ) :
    ∀ (B : Finset (Fin (N / 2))) (U : Finset (AutomorphicRepresentationsGL.CP E)), B.Nonempty → N / 2 ≤ B.card + p → N / 2 + 1 ≤ U.card + B.card →
      Cl h2 B U J δ w := by
  classical
  induction p with
  | zero =>
    intro B U hB hp hc
    have hBc : B.card ≤ N / 2 := by simpa using Finset.card_le_univ B
    obtain ⟨w0, hw0⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    refine step hIB hU hC hW hF d1 h2 dd fa cp hLL h0 hcmp hB hw0 hJo hJc fun i hi => ?_
    have : B = Finset.univ := Finset.eq_univ_of_card B (by simp; omega)
    exact (hi (this ▸ Finset.mem_univ i)).elim
  | succ p ih =>
    intro B U hB hp hc
    have hBc : B.card ≤ N / 2 := by simpa using Finset.card_le_univ B
    obtain ⟨w0, hw0⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    refine step hIB hU hC hW hF d1 h2 dd fa cp hLL h0 hcmp hB hw0 hJo hJc fun i hi => ?_
    have e1 := Finset.card_insert_of_notMem hi
    have e2 := Finset.card_erase_of_mem hw0
    have e3 : 0 < U.card := Finset.card_pos.2 ⟨w0, hw0⟩
    exact ih _ _ (Finset.insert_nonempty _ _) (by omega) (by omega)
end LevelDataPolygons
theorem rec (hIB : LeviIntegrationByParts) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) : LeviBreakInduction := by
  intro d1 h2 dd fa cp E _ _ _ N _ _ hLL h0 hcmp B U J δ _ _ w μ α hB hc hJo hJc hμ hα
  obtain ⟨r0, h⟩ := LevelDataPolygons.cl_all hIB hU hC hW hF d1 h2 dd fa cp hLL h0 hcmp hJo hJc (w := w) (N / 2) B U hB (by omega) hc μ α hμ hα
  obtain ⟨r', C, C', T1, hfin⟩ := h r0 le_rfl
  exact ⟨r0, r', C, C', T1, hfin⟩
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
namespace BreakInductionStep
open LevelDataPolygons
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem bounds_of_mem_tsupport_profileProduct {B : Finset (Fin (N / 2))} {r : ℕ} {c T : ℝ} {ρ : Fin (N / 2) → ℝ → ℝ} (hρ : IsAdmissibleProfile N B r c ρ)
    {v : Fin (N / 2) → ℝ} (hv : v ∈ tsupport (ProfileProduct N (truncatedProfile N ρ) T)) :
    (∀ j ∈ B, 0 ≤ v j / T - cj N j) ∧ ∀ j, v j / T - cj N j ≤ 1 / 2 := by
  have hcl : IsClosed {v : Fin (N / 2) → ℝ | (∀ j ∈ B, 0 ≤ v j / T - cj N j) ∧ ∀ j, v j / T - cj N j ≤ 1 / 2} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)
  have hs : Function.support (ProfileProduct N (truncatedProfile N ρ) T) ⊆ {v : Fin (N / 2) → ℝ | (∀ j ∈ B, 0 ≤ v j / T - cj N j) ∧ ∀ j, v j / T - cj N j ≤ 1 / 2} := by
    intro u e
    exact ⟨fun j hj => not_lt.1 fun e' => (factor_ne_zero_of_GP_cutP_ne_zero e j).1 (hρ.profileEqZeroOfNeg j hj _ e'),
      fun j => not_lt.1 fun e' => (factor_ne_zero_of_GP_cutP_ne_zero e j).1 (hρ.supp j _ e')⟩
  exact closure_minimal hs hcl hv
theorem step_of_field_at_first_place [DecidableEq (AutomorphicRepresentationsGL.CP E)] (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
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
  have gap3 : ∀ m ∈ AdelicLevi₂ E (N := N) (SymmetricBreakSet N B), halfPolygonVector h2 m ∈ tsupport (ProfileProduct N (truncatedProfile N ρ) T) → standardFlagPolygonIndicator h2 (SymmetricBreakSet N B) m = 1 → ∀ j ∈ SymmetricBreakSet N B,
      T ≤ (adelicDegreeFunction h2 m).gap j + (adelicDegreeFunction h2 m).gap (N - j) := by
    intro m _ e _ j hj
    obtain ⟨e1, e2⟩ := bounds_of_mem_tsupport_profileProduct hρ e
    have key : ∀ j0 ∈ B, T ≤ (adelicDegreeFunction h2 m).gap ((j0 : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((j0 : ℕ) + 1)) := fun j0 hj0 =>
      gap_sum h2 m T hT0 j0 (e1 j0 hj0) e2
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
theorem step [DecidableEq (AutomorphicRepresentationsGL.CP E)] (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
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
  obtain ⟨r0, h⟩ := step_of_field_at_first_place hIB hU hC hW hF d1 h2 dd fa cp h0 hcmp hNpos hJo hJc hch μ α hμ hα
  refine ⟨r0, fun r hr => ?_⟩
  obtain ⟨CL, hCL⟩ := hLL (δ w0) (w w0) (SymmetricBreakSet N B) (SymB_IB B) hne r
  obtain ⟨r', C, C', T1, hb⟩ := h r hr CL
  refine ⟨r', C, C', T1, fun R Bd T c ρ t k hR hBd hT hρ hUh hL => ?_⟩
  obtain ⟨q1, q2, q3, q4⟩ := hUh w0 hw0
  obtain ⟨ψ, hψ, hdv⟩ := hCL R Bd (k w0) hR q1 q2 q3
  exact hb R Bd T c ρ t k ψ hR hBd hT hρ (fun v hv _ => hUh v hv) hψ (fun m hm => by rw [q4 m hm, hdv m hm]) hL
end BreakInductionStep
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
namespace BreakInductionStep
open LevelDataPolygons
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem cl_all (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
    (hLL : LocLem' (N := N)) (h0 : ConstantTermIsLevelData (N := N)) (hcmp : ConstantTermsCompose (N := N))
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)} (p : ℕ) :
    ∀ (B : Finset (Fin (N / 2))) (U : Finset (AutomorphicRepresentationsGL.CP E)), B.Nonempty → N / 2 ≤ B.card + p → N / 2 + 1 ≤ U.card + B.card →
      Cl h2 B U J δ w := by
  classical
  induction p with
  | zero =>
    intro B U hB hp hc
    have hBc : B.card ≤ N / 2 := by simpa using Finset.card_le_univ B
    obtain ⟨w0, hw0⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    refine step hIB hU hC hW hF d1 h2 dd fa cp hLL h0 hcmp hB hw0 hJo hJc fun i hi => ?_
    have : B = Finset.univ := Finset.eq_univ_of_card B (by simp; omega)
    exact (hi (this ▸ Finset.mem_univ i)).elim
  | succ p ih =>
    intro B U hB hp hc
    have hBc : B.card ≤ N / 2 := by simpa using Finset.card_le_univ B
    obtain ⟨w0, hw0⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    refine step hIB hU hC hW hF d1 h2 dd fa cp hLL h0 hcmp hB hw0 hJo hJc fun i hi => ?_
    have e1 := Finset.card_insert_of_notMem hi
    have e2 := Finset.card_erase_of_mem hw0
    have e3 : 0 < U.card := Finset.card_pos.2 ⟨w0, hw0⟩
    exact ih _ _ (Finset.insert_nonempty _ _) (by omega) (by omega)
end BreakInductionStep
theorem rec' (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) : LeviBreakInduction := by
  intro d1 h2 dd fa cp E _ _ _ N _ _ hLL h0 hcmp B U J δ _ _ w μ α hB hc hJo hJc hμ hα
  obtain ⟨r0, h⟩ := BreakInductionStep.cl_all hIB hU hC hW hF d1 h2 dd fa cp hLL h0 hcmp hJo hJc (w := w) (N / 2) B U hB (by omega) hc μ α hμ hα
  obtain ⟨r', C, C', T1, hfin⟩ := h r0 le_rfl
  exact ⟨r0, r', C, C', T1, hfin⟩
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
section lin
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem fr_span {v : ℕ → V} {k : ℕ} (h : LinearIndepOn K v (Set.Iio k)) : finrank K (Submodule.span K (v '' Set.Iio k)) = k := by
  have := finrank_span_eq_card (R := K) (b := fun c : Set.Iio k => v c) h
  rw [← Set.image_eq_range] at this
  rw [this]
  simp
theorem seq_flag (S : Finset ℕ) (W : ℕ → Submodule K V) (N : ℕ) (hN : finrank K V = N)
    (h1 : ∀ j ∈ S, j ≤ N ∧ finrank K (W j) = j) (h2 : ∀ j ∈ S, ∀ l ∈ S, j ≤ l → W j ≤ W l) (k : ℕ) (hk : k ≤ N) :
    ∃ v : ℕ → V, LinearIndepOn K v (Set.Iio k) ∧ (∀ j ∈ S, j ≤ k → Submodule.span K (v '' Set.Iio j) = W j) ∧
      ∀ j ∈ S, k ≤ j → Submodule.span K (v '' Set.Iio k) ≤ W j := by
  classical
  induction k with
  | zero =>
    refine ⟨0, by simp, fun j hj e => ?_, fun j _ _ => by simp⟩
    have : j = 0 := by omega
    subst this
    have h3 := (h1 0 hj).2
    rw [Submodule.finrank_eq_zero] at h3
    simp [h3]
  | succ k ih =>
    obtain ⟨v, l1, l2, l3⟩ := ih (by omega)
    have hZ := fr_span l1
    obtain ⟨Wt, t1, t2, t3⟩ : ∃ Wt : Submodule K V, Submodule.span K (v '' Set.Iio k) ≤ Wt ∧ k < finrank K Wt ∧
        ∀ j ∈ S, k + 1 ≤ j → Wt ≤ W j := by
      by_cases hT : (S.filter (k + 1 ≤ ·)).Nonempty
      · have hm := Finset.min'_mem _ hT
        have hm' := Finset.mem_filter.1 hm
        refine ⟨W ((S.filter (k + 1 ≤ ·)).min' hT), l3 _ hm'.1 (by omega), ?_, fun j hj e => ?_⟩
        · rw [(h1 _ hm'.1).2]
          omega
        · exact h2 _ hm'.1 j hj (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hj, e⟩))
      · refine ⟨⊤, le_top, ?_, fun j hj e => (hT ⟨j, Finset.mem_filter.2 ⟨hj, e⟩⟩).elim⟩
        rw [finrank_top, hN]
        omega
    have hlt : Submodule.span K (v '' Set.Iio k) < Wt := lt_of_le_of_ne t1 fun e => by
      rw [← e, hZ] at t2
      exact lt_irrefl _ t2
    obtain ⟨x, hx, hxZ⟩ := SetLike.exists_of_lt hlt
    have ev : ∀ c, c < k → Function.update v k x c = v c := fun c hc => Function.update_of_ne hc.ne _ _
    have eim : ∀ j, j ≤ k → Function.update v k x '' Set.Iio j = v '' Set.Iio j := fun j hj =>
      Set.image_congr fun c hc => ev c (lt_of_lt_of_le hc hj)
    have eins : Set.Iio (k + 1) = insert k (Set.Iio k) := by
      ext c
      simp only [Set.mem_Iio, Set.mem_insert_iff]
      omega
    have eim2 : Function.update v k x '' Set.Iio (k + 1) = insert x (v '' Set.Iio k) := by
      rw [eins, Set.image_insert_eq, eim k le_rfl, Function.update_self]
    have hle : Submodule.span K (Function.update v k x '' Set.Iio (k + 1)) ≤ Wt := by
      rw [eim2, Submodule.span_insert]
      exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx) t1
    have hli : LinearIndepOn K (Function.update v k x) (Set.Iio (k + 1)) := by
      rw [eins, linearIndepOn_insert (by simp)]
      refine ⟨l1.congr fun c hc => (ev c hc).symm, ?_⟩
      rw [eim k le_rfl, Function.update_self]
      exact hxZ
    refine ⟨Function.update v k x, hli, fun j hj e => ?_, fun j hj e => hle.trans (t3 j hj e)⟩
    rcases Nat.lt_or_ge j (k + 1) with e' | e'
    · rw [eim j (by omega)]
      exact l2 j hj (by omega)
    · have : j = k + 1 := by omega
      subst this
      refine Submodule.eq_of_le_of_finrank_eq (hle.trans (t3 _ hj le_rfl)) ?_
      rw [fr_span hli, (h1 _ hj).2]
end lin
variable {N : ℕ} {E : Type} [Field E] [NumberField E] {I I' : Finset ℕ}
theorem rk_gl (γ : GL (Fin N) E) (W : Submodule E (Fin N → E)) : finrank E (W.map (Matrix.toLin' γ.val)) = finrank E W :=
  LinearEquiv.finrank_map_eq (AntidiagonalForm.glE γ) W
theorem exists_gl (S : Finset ℕ) (W : ℕ → Submodule E (Fin N → E)) (h1 : ∀ j ∈ S, j ≤ N ∧ finrank E (W j) = j)
    (h2 : ∀ j ∈ S, ∀ l ∈ S, j ≤ l → W j ≤ W l) :
    ∃ δ : GL (Fin N) E, ∀ j ∈ S, (standardFlagSubspace E N j).map (Matrix.toLin' δ.val) = W j := by
  obtain ⟨v, l1, l2, _⟩ := seq_flag S W N (finrank_fin_fun E) h1 h2 N le_rfl
  let A : Matrix (Fin N) (Fin N) E := Matrix.of fun a c => v c a
  have hcol : LinearIndependent E A.col := by
    have l1' : LinearIndependent E (fun c : Set.Iio N => v c) := l1
    exact l1'.comp (fun c : Fin N => (⟨c, c.2⟩ : Set.Iio N)) (fun a b e => Fin.ext (congrArg Subtype.val e))
  obtain ⟨δ, hδ⟩ := Matrix.linearIndependent_cols_iff_isUnit.1 hcol
  refine ⟨δ, fun j hj => ?_⟩
  have hjN := (h1 j hj).1
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [rk_gl, Ch.rk_std hjN, (h1 j hj).2])
  rw [standardFlagSubspace, Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [← l2 j hj hjN]
  refine Submodule.subset_span ⟨a, ha, ?_⟩
  rw [hδ]
  ext c
  simp [Matrix.toLin'_apply, Matrix.mulVec_single_one, A, Matrix.col]
theorem lev_std {δ : GL (Fin N) E} (hQ : isBlockUpperTriangularFor I δ.val) (W : Submodule E (Fin N → E)) {j : ℕ} (hj : j ≤ N)
    (h1 : (standardFlagSubspace E N j).map (Matrix.toLin' δ.val) = W)
    (h2 : ∀ i ∈ I, i ≤ j → standardFlagSubspace E N i ≤ W) : (standardFlagSubspace E N j).map (Matrix.toLin' (FundamentalDomainFolding.lev δ hQ).val) = W := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [rk_gl, ← h1, rk_gl])
  rw [standardFlagSubspace, Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  have hx : Matrix.toLin' δ.val (Pi.single a 1) ∈ W := by
    rw [← h1]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, ha, rfl⟩)
  have hd : Matrix.toLin' δ.val (Pi.single a 1) - Matrix.toLin' (FundamentalDomainFolding.lev δ hQ).val (Pi.single a 1) ∈ W := by
    have e : Matrix.toLin' δ.val (Pi.single a 1) - Matrix.toLin' (FundamentalDomainFolding.lev δ hQ).val (Pi.single a (1 : E)) =
        ∑ b : Fin N, (if bk I b = bk I a then 0 else δ.val b a) • (Pi.single b (1 : E) : Fin N → E) := by
      ext c
      simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply, FundamentalDomainFolding.lev_val, FundamentalDomainFolding.blockDiagonalMask, of_apply,
        Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      by_cases e' : bk I c = bk I a <;> simp [e']
    rw [e]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases e1 : bk I b = bk I a
    · simp [e1]
    rw [if_neg e1]
    by_cases e2 : δ.val b a = 0
    · simp [e2]
    have e3 : bk I b < bk I a := by
      rcases lt_trichotomy (bk I b) (bk I a) with h | h | h
      · exact h
      · exact (e1 h).elim
      · exact (e2 (hQ b a h)).elim
    obtain ⟨i, hi, b1, b2⟩ := FundamentalDomainFolding.exists_break e3
    have ha' : (a : ℕ) < j := ha
    refine W.smul_mem _ (h2 i hi (by omega) (Submodule.subset_span ⟨b, b1, rfl⟩))
  have := W.sub_mem hx hd
  simpa using this
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ}
theorem exists_W (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {j : ℕ} (h1 : 1 ≤ j) (hj : j < N) (hg : 0 < (adelicDegreeFunction h2 x).gap j) :
    ∃ W : Submodule E (Fin N → E), finrank E W = j ∧ deg x W = (adelicDegreeFunction h2 x).p j := by
  have a := (hn1 E (Fin N → E) (adelicDegreeFunction h2 x)).2.2.1 j (by rw [finrank_fin_fun]; omega)
  have b := (hn2 E (Fin N → E) (adelicDegreeFunction h2 x)).2.1 j h1 (by rwa [finrank_fin_fun]) hg
  obtain ⟨W, w1, w2⟩ := a
  exact ⟨W, w1, w2.trans b⟩
theorem uniq_W (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {j : ℕ} (h1 : 1 ≤ j) (hj : j < N) (hg : 0 < (adelicDegreeFunction h2 x).gap j)
    {W W' : Submodule E (Fin N → E)} (a1 : finrank E W = j) (a2 : deg x W = (adelicDegreeFunction h2 x).p j) (b1 : finrank E W' = j)
    (b2 : deg x W' = (adelicDegreeFunction h2 x).p j) : W = W' :=
  (hn2 E (Fin N → E) (adelicDegreeFunction h2 x)).2.2.1 j W W' h1 (by rwa [finrank_fin_fun]) a1 b1
    (by show _ < deg x W; linarith) (by show _ < deg x W'; linarith)
theorem map_inv_map (g : GL (Fin N) E) (W : Submodule E (Fin N → E)) :
    (W.map (Matrix.toLin' (g⁻¹).val)).map (Matrix.toLin' g.val) = W := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul]
  simp
theorem translate_attains_polygon_iff (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (δ : GL (Fin N) E) (k : ℤ) (x : AdelicGeneralLinear E N) {j : ℕ} (hj : j ≤ N) :
    deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x) (standardFlagSubspace E N j) = (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x)).p j ↔
      deg x ((standardFlagSubspace E N j).map (Matrix.toLin' (δ⁻¹).val)) = (adelicDegreeFunction h2 x).p j := by
  have e1 := (d1 E N (sc2 E k * x)).2.1 δ ((standardFlagSubspace E N j).map (Matrix.toLin' (δ⁻¹).val))
  rw [map_inv_map] at e1
  have e2 := AntidiagonalForm.deg_sc x k ((standardFlagSubspace E N j).map (Matrix.toLin' (δ⁻¹).val))
  rw [rk_gl, Ch.rk_std hj] at e2
  rw [mul_assoc, e1, FundamentalDomainFolding.p_rat d1 _ _ hj, FundamentalDomainFolding.p_sc _ _ hj, e2]
  constructor <;> intro h <;> linarith
theorem form_H (H : Subgroup (GL (Fin N) E)) {x : AdelicGeneralLinear E N}
    (hx : x ∈ Subgroup.closure ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) '' (H : Set (GL (Fin N) E))) ∪ Set.range (sc2 E (N := N)))) :
    ∃ (δ : GL (Fin N) E) (k : ℤ), δ ∈ H ∧ x = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k := by
  refine Subgroup.closure_induction (p := fun x _ => ∃ (δ : GL (Fin N) E) (k : ℤ), δ ∈ H ∧ x = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k) ?_ ?_ ?_ ?_ hx
  · rintro x (⟨γ, hγ, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨γ, 0, hγ, by simp [FundamentalDomainFolding.twoPowScalar_zero]⟩
    · exact ⟨1, k, H.one_mem, by simp⟩
  · exact ⟨1, 0, H.one_mem, by simp [FundamentalDomainFolding.twoPowScalar_zero]⟩
  · rintro x y _ _ ⟨p, k, hp, rfl⟩ ⟨q, l, hq, rfl⟩
    refine ⟨p * q, k + l, H.mul_mem hp hq, ?_⟩
    simp only [map_mul, FundamentalDomainFolding.twoPowScalar_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (sc2 E k), FundamentalDomainFolding.twoPowScalar_mul_comm, mul_assoc]
  · rintro x _ ⟨p, k, hp, rfl⟩
    refine ⟨p⁻¹, -k, H.inv_mem hp, ?_⟩
    have e : (sc2 E (N := N) k)⁻¹ = sc2 E (-k) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← FundamentalDomainFolding.twoPowScalar_add, add_neg_cancel, FundamentalDomainFolding.twoPowScalar_zero]
    simp only [_root_.mul_inv_rev, map_inv, e]
    exact FundamentalDomainFolding.twoPowScalar_mul_comm _ _
theorem standardIndicator_eq_zero_or_one (h2 : DegreeSupermodularNorthcott) (J : Finset ℕ) (x : AdelicGeneralLinear E N) : standardFlagPolygonIndicator h2 J x = 0 ∨ (standardFlagPolygonIndicator h2 J x = 1 ∧ ∀ j ∈ J, deg x (standardFlagSubspace E N j) = (adelicDegreeFunction h2 x).p j) := by
  classical
  unfold standardFlagPolygonIndicator
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl
theorem standardIndicator_eq_one_of_deg_eq (h2 : DegreeSupermodularNorthcott) (J : Finset ℕ) (x : AdelicGeneralLinear E N) (h : ∀ j ∈ J, deg x (standardFlagSubspace E N j) = (adelicDegreeFunction h2 x).p j) : standardFlagPolygonIndicator h2 J x = 1 := by
  classical
  unfold standardFlagPolygonIndicator
  rw [if_pos h]
theorem flag_sum [MeasurableSpace (AdelicGeneralLinear E N)] (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hs : I ⊆ I') (hI' : ∀ j ∈ I', 1 ≤ j ∧ j < N)
    {αQ : AdelicLeviType E N I → ℝ} (hαQ : FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) αQ) (m : AdelicLeviType E N I)
    (hS : ∀ j ∈ I, deg (m : AdelicGeneralLinear E N) (standardFlagSubspace E N j) = (adelicDegreeFunction h2 (m : AdelicGeneralLinear E N)).p j)
    (hg : ∀ j ∈ I', 0 < (adelicDegreeFunction h2 (m : AdelicGeneralLinear E N)).gap j) :
    HasSum (fun γ : (RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I) => αQ (γ.1 * m) * standardFlagPolygonIndicator h2 I' ((γ.1 * m : AdelicLeviType E N I) : AdelicGeneralLinear E N)) 1 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : AdelicGeneralLinear E N, x = m := ⟨_, rfl⟩
  rw [← hx] at hS hg
  have hex : ∀ j ∈ I', ∃ W : Submodule E (Fin N → E), finrank E W = j ∧ deg x W = (adelicDegreeFunction h2 x).p j := fun j hj =>
    exists_W h2 x (hI' j hj).1 (hI' j hj).2 (hg j hj)
  choose! Wf r1 r2 using hex
  have hWI : ∀ j ∈ I, Wf j = standardFlagSubspace E N j := fun j hj => uniq_W h2 x (hI' j (hs hj)).1 (hI' j (hs hj)).2 (hg j (hs hj))
    (r1 j (hs hj)) (r2 j (hs hj)) (Ch.rk_std (hI' j (hs hj)).2.le) (hS j hj)
  have hch : ∀ j ∈ I', ∀ l ∈ I', j ≤ l → Wf j ≤ Wf l := fun j hj l hl e => by
    rcases e.lt_or_eq with e | rfl
    · exact (hn2 E (Fin N → E) (adelicDegreeFunction h2 x)).2.2.2 j l (Wf j) (Wf l) (hI' j hj).1 e (by rw [finrank_fin_fun]; exact (hI' l hl).2)
        (hg j hj) (hg l hl) (r1 j hj) (r1 l hl) (r2 j hj) (r2 l hl)
    · exact le_rfl
  obtain ⟨δ, hδ⟩ := exists_gl I' Wf (fun j hj => ⟨(hI' j hj).2.le, r1 j hj⟩) hch
  have hQ : isBlockUpperTriangularFor I δ.val := FundamentalDomainFolding.blockTriangular_of_stabilises_standard fun j hj v hv => by
    have := hδ j (hs hj)
    rw [hWI j hj] at this
    rw [← this]
    exact Submodule.mem_map_of_mem hv
  obtain ⟨η, hηd⟩ : ∃ η, η = FundamentalDomainFolding.lev δ hQ := ⟨_, rfl⟩
  have hηM : isBlockDiagonalFor I η.val := hηd ▸ FundamentalDomainFolding.blockDiagonal_blockDiagonalPart _
  have hη : ∀ j ∈ I', (standardFlagSubspace E N j).map (Matrix.toLin' η.val) = Wf j := fun j hj => hηd ▸
    lev_std hQ (Wf j) (hI' j hj).2.le (hδ j hj) fun i hi e => by
      rw [← hWI i hi]
      exact hch i (hs hi) j hj e
  have hηI : η ∈ RationalLevi E (N := N) I := FundamentalDomainFolding.mem_rationalLevi.2 hηM
  have hinvMemRationalLevi : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) η⁻¹ ∈ RationalLeviTwoPowerGroup E (N := N) I :=
    Subgroup.subset_closure (Or.inl ⟨η⁻¹, (RationalLevi E I).inv_mem hηI, rfl⟩)
  have hinvMemAdelicLevi : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) η⁻¹ ∈ AdelicLevi₂ E (N := N) I := FundamentalDomainFolding.rational_mem_adelicLevi ((RationalLevi E I).inv_mem hηI)
  obtain ⟨γ0, hγ0⟩ : ∃ γ0 : AdelicLeviType E N I, γ0.1 = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) η⁻¹ := ⟨⟨_, hinvMemAdelicLevi⟩, rfl⟩
  have hy1 : standardFlagPolygonIndicator h2 I' ((γ0 * m : AdelicLeviType E N I) : AdelicGeneralLinear E N) = 1 := by
    refine standardIndicator_eq_one_of_deg_eq h2 I' _ fun j hj => ?_
    have := (translate_attains_polygon_iff d1 h2 η⁻¹ 0 x (hI' j hj).2.le).2 (by rw [inv_inv, hη j hj]; exact r2 j hj)
    rw [FundamentalDomainFolding.twoPowScalar_zero, mul_one, hx] at this
    rw [Subgroup.coe_mul, hγ0]
    exact this
  let f : ↥((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) → ↥((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) := fun a =>
    ⟨a.1 * γ0, Subgroup.mem_subgroupOf.2 (by
      rw [Subgroup.coe_mul, hγ0]
      exact (RationalLeviTwoPowerGroup E I).mul_mem (parabolicLattice_le I I' (Subgroup.mem_subgroupOf.1 a.2)) hinvMemRationalLevi)⟩
  have hf : Function.Injective f := fun a b e => by
    have : a.1 * γ0 = b.1 * γ0 := congrArg Subtype.val e
    exact Subtype.ext (mul_right_cancel this)
  refine (Function.Injective.hasSum_iff hf ?_).1 ?_
  · intro γ hγ
    rcases standardIndicator_eq_zero_or_one h2 I' ((γ.1 * m : AdelicLeviType E N I) : AdelicGeneralLinear E N) with h0 | ⟨_, hat⟩
    · rw [h0, mul_zero]
    exfalso
    obtain ⟨δ', k, hδ', e⟩ := form_H (RationalLevi E (N := N) I) (Subgroup.mem_subgroupOf.1 γ.2)
    have hW : ∀ j ∈ I', (standardFlagSubspace E N j).map (Matrix.toLin' (δ'⁻¹).val) = (standardFlagSubspace E N j).map (Matrix.toLin' η.val) := fun j hj => by
      have h3 := hat j hj
      rw [Subgroup.coe_mul, e, ← hx] at h3
      have h4 := (translate_attains_polygon_iff d1 h2 δ' k x (hI' j hj).2.le).1 h3
      rw [hη j hj]
      exact uniq_W h2 x (hI' j hj).1 (hI' j hj).2 (hg j hj) (by rw [rk_gl, Ch.rk_std (hI' j hj).2.le]) h4 (r1 j hj) (r2 j hj)
    have hεQ : isBlockUpperTriangularFor I' (δ' * η).val := FundamentalDomainFolding.blockTriangular_of_stabilises_standard fun j hj v hv => by
      have h5 : Matrix.toLin' η.val v ∈ (standardFlagSubspace E N j).map (Matrix.toLin' (δ'⁻¹).val) := by
        rw [hW j hj]
        exact Submodule.mem_map_of_mem hv
      obtain ⟨u, hu, eu⟩ := h5
      have h6 : Matrix.toLin' (δ' * η).val v = u := by
        rw [Units.val_mul, Matrix.toLin'_mul, LinearMap.comp_apply, ← eu, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Units.val_mul]
        simp
      rw [h6]
      exact hu
    have hεM : δ' * η ∈ RationalLevi E (N := N) I := (RationalLevi E I).mul_mem hδ' hηI
    have a1 : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) (δ' * η) * sc2 E k ∈ RationalParabolicLeviTwoPowerGroup E (N := N) I I' :=
      (RationalParabolicLeviTwoPowerGroup E I I').mul_mem (Subgroup.subset_closure (Or.inl ⟨δ' * η, ⟨FundamentalDomainFolding.mem_rationalParabolic.2 hεQ, hεM⟩, rfl⟩))
        (Subgroup.subset_closure (Or.inr ⟨k, rfl⟩))
    have a2 : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) (δ' * η) * sc2 E k ∈ AdelicLevi₂ E (N := N) I := (AdelicLevi₂ E I).mul_mem (FundamentalDomainFolding.rational_mem_adelicLevi hεM) (FundamentalDomainFolding.twoPowScalar_mem k)
    refine hγ ⟨⟨⟨_, a2⟩, Subgroup.mem_subgroupOf.2 a1⟩, ?_⟩
    refine Subtype.ext (Subtype.ext ?_)
    show AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) (δ' * η) * sc2 E k * γ0.1 = γ.1.1
    rw [hγ0, e, map_mul, map_inv, mul_assoc, FundamentalDomainFolding.twoPowScalar_mul_comm k ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin N) η)⁻¹)]
    group
  · have h7 := hαQ.2.2 (γ0 * m)
    have hIN : ∀ j ∈ I', j ≤ N := fun j hj => (hI' j hj).2.le
    have e9 : (fun γ : ↥((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) => αQ (γ.1 * m) * standardFlagPolygonIndicator h2 I' ((γ.1 * m : AdelicLeviType E N I) : AdelicGeneralLinear E N)) ∘ f =
        fun a : ↥((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) => αQ (a.1 * (γ0 * m)) := by
      funext a
      show αQ (a.1 * γ0 * m) * standardFlagPolygonIndicator h2 I' ((a.1 * γ0 * m : AdelicLeviType E N I) : AdelicGeneralLinear E N) = αQ (a.1 * (γ0 * m))
      rw [mul_assoc]
      obtain ⟨ε, k, hε, e⟩ := form_H (RationalParabolic₃ E (N := N) I' ⊓ RationalLevi E I) (Subgroup.mem_subgroupOf.1 a.2)
      have hA : standardFlagPolygonIndicator h2 I' ((a.1 * (γ0 * m) : AdelicLeviType E N I) : AdelicGeneralLinear E N) = 1 := by
        rw [Subgroup.coe_mul, e, mul_assoc, FundamentalDomainFolding.standardIndicator_rational_mul d1 (FundamentalDomainFolding.mem_rationalParabolic.1 hε.1) hIN, FundamentalDomainFolding.standardIndicator_twoPowScalar_mul _ hIN, hy1]
      rw [hA, mul_one]
    rw [e9]
    exact h7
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
namespace LevelDataPolygons
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem inLevi_empty (x : Matrix (Fin N) (Fin N) ℂ) : inM ∅ x := fun a b h => (h (by simp [bk])).elim
theorem blockDiagonal_empty_set {R : Type} [Zero R] (x : Matrix (Fin N) (Fin N) R) : isBlockDiagonalFor ∅ x := fun a b h => (h (by simp [bk])).elim
theorem mem_adelicLevi_empty (x : AdelicGeneralLinear E N) : x ∈ AdelicLevi₂ E (N := N) ∅ := FundamentalDomainFolding.mem_adelicLevi.2 ⟨fun w => blockDiagonal_empty_set _, fun w => blockDiagonal_empty_set _, blockDiagonal_empty_set _⟩
theorem sym0 : IsThetaStableBreakSet N ∅ := ⟨by simp, by simp⟩
variable {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
theorem fn_tw (ht : LeviLevelData ∅ ∅ J R r B Set.univ t) {a : AdelicGeneralLinear E N} (ha : a ∈ LeviMaximalCompact₃ E (N := N) ∅) (z : AdelicGeneralLinear E N) :
    t.fn ((thJ a)⁻¹ * z * a) = t.fn z := by
  have hK := AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 ha.1
  unfold ProductTestFunction₄.fn
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    have e : ((thJ a)⁻¹ * z * a).1.2 w = (TwistedTraceFormula.thJ (a.1.2 w))⁻¹ * z.1.2 w * a.1.2 w := by
      rw [FundamentalDomainFolding.adelicInvolution_eq_revStarInv, FundamentalDomainFolding.localInvolution_eq_revStarInv]
      rfl
    rw [e]
    exact ht.inv w (Set.mem_univ w) _ (hK.2.1 w) (inLevi_empty _) _ (inLevi_empty _)
  · exact ht.finite_invariance a ha z.2 (blockDiagonal_empty_set _)
theorem ker_K (ht : LeviLevelData ∅ ∅ J R r B Set.univ t) {a : AdelicGeneralLinear E N} (ha : a ∈ LeviMaximalCompact₃ E (N := N) ∅) (m : AdelicGeneralLinear E N) :
    leviTwistedKernel ∅ t.fn (m * a) = leviTwistedKernel ∅ t.fn m := by
  rw [FundamentalDomainFolding.leviKernel_eq_tsum, FundamentalDomainFolding.leviKernel_eq_tsum]
  refine tsum_congr fun p => ?_
  rw [FundamentalDomainFolding.yy_mul_right, fn_tw ht ha]
theorem ker_fin (d1 : DegreeInvariance) (hN : 1 ≤ N) (ht : LeviLevelData ∅ ∅ J R r B Set.univ t) {D : Set (AdelicGeneralLinear E N)} (hD : IsCompact D) :
    ∃ P : Finset (↥(RationalLevi E (N := N) ∅) × ℤ), ∀ m ∈ D, ∀ p ∉ P, t.fn (FundamentalDomainFolding.yy m p) = 0 := by
  obtain ⟨C, hC, hz⟩ := WeightedUnfolding.lev_cpt ht
  have hf := FundamentalDomainFolding.fin_y (I := ∅) d1 hN hD hC
  refine ⟨hf.toFinset, fun m hm p hp => ?_⟩
  by_contra e
  exact hp (hf.mem_toFinset.2 ⟨m, hm, hz _ (mem_adelicLevi_empty _) e⟩)
theorem fn_bd (ht : LeviLevelData ∅ ∅ J R r B Set.univ t) : ∃ c : ℝ, ∀ z, ‖t.fn z‖ ≤ c := by
  refine ⟨|B| ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * |B|, fun z => ?_⟩
  unfold ProductTestFunction₄.fn
  rw [norm_mul, norm_prod]
  have h1 : ∀ w, ‖t.fi w (z.1.2 w)‖ ≤ |B| := fun w =>
    (ht.bd w (Set.mem_univ w) [] (by simp) (by simp) _ (inLevi_empty _)).trans (le_abs_self _)
  refine mul_le_mul ?_ ((ht.finite_bound₂ _ (blockDiagonal_empty_set _)).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  calc _ ≤ ∏ _w : AutomorphicRepresentationsGL.CP E, |B| := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => h1 w
    _ = _ := by simp
theorem ker_bd (d1 : DegreeInvariance) (hN : 1 ≤ N) (ht : LeviLevelData ∅ ∅ J R r B Set.univ t) {D : Set (AdelicGeneralLinear E N)} (hD : IsCompact D) :
    ∃ c : ℝ, ∀ m ∈ D, ‖leviTwistedKernel ∅ t.fn m‖ ≤ c := by
  obtain ⟨P, hP⟩ := ker_fin d1 hN ht hD
  obtain ⟨c, hc⟩ := fn_bd ht
  refine ⟨P.card * c, fun m hm => ?_⟩
  rw [FundamentalDomainFolding.leviKernel_eq_tsum, tsum_eq_sum fun p hp => hP m hm p hp]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _p ∈ P, c := Finset.sum_le_sum fun p _ => hc _
    _ = _ := by simp
theorem summable_over_ME_of_levH (d1 : DegreeInvariance) (hN : 1 ≤ N) (ht : LeviLevelData ∅ ∅ J R r B Set.univ t) (m : AdelicGeneralLinear E N) :
    Summable fun p : ↥(RationalLevi E (N := N) ∅) × ℤ => t.fn (FundamentalDomainFolding.yy m p) := by
  obtain ⟨P, hP⟩ := ker_fin d1 hN ht (isCompact_singleton (x := m))
  exact summable_of_finite_support (P.finite_toSet.subset fun p hp => by
    by_contra e
    exact hp (hP m rfl p e))
theorem ker_meas [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (d1 : DegreeInvariance) (hN : 1 ≤ N) (ht : LeviLevelData ∅ ∅ J R r B Set.univ t)
    (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) : Measurable fun m : AdelicLeviType E N ∅ => leviTwistedKernel ∅ t.fn (m : AdelicGeneralLinear E N) := by
  have hm : Measurable t.fn := by
    have := WeightedUnfolding.meas_ind ht hJ
    have e : ((AdelicLevi₂ E (N := N) ∅ : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)).indicator t.fn = t.fn := by
      funext x
      exact Set.indicator_of_mem (mem_adelicLevi_empty x) _
    rwa [e] at this
  refine WeightedUnfolding.meas_tsum (fun p => ?_) fun m => summable_over_ME_of_levH d1 hN ht _
  have hc : Continuous fun m : AdelicLeviType E N ∅ => FundamentalDomainFolding.yy (m : AdelicGeneralLinear E N) p := by
    simp only [FundamentalDomainFolding.yy]
    exact (((FundamentalDomainFolding.continuous_adelicInvolution.comp continuous_subtype_val).inv.mul continuous_const).mul continuous_const).mul continuous_subtype_val
  exact hm.comp hc.measurable
theorem cL_nonneg (hN : 1 ≤ N) : 0 ≤ WeightedUnfolding.cL N E := by
  have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  unfold WeightedUnfolding.cL
  positivity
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
namespace LevelDataPolygons
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem gaps_pos (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B T : ℝ} {r : ℕ}
    {t : ProductTestFunction₄ E N} (hN : 1 ≤ N) (hR : 1 ≤ R) (ht : LeviLevelData ∅ ∅ J R r B Set.univ t) (hT : 4 * WeightedUnfolding.cL N E * N * R < T) {a : ℕ} (a1 : 1 ≤ a) (a2 : a < N)
    {m : AdelicGeneralLinear E N} {p : ↥(RationalLevi E (N := N) ∅) × ℤ} (hp : t.fn (FundamentalDomainFolding.yy m p) ≠ 0)
    (hg : T ≤ (adelicDegreeFunction h2 m).gap a + (adelicDegreeFunction h2 m).gap (N - a)) : 0 < (adelicDegreeFunction h2 m).gap a ∧ 0 < (adelicDegreeFunction h2 m).gap (N - a) := by
  have hc := cL_nonneg (E := E) hN
  have hR0 : 0 ≤ R := by linarith
  have hl := WeightedUnfolding.lev_lip hN ht hR (mem_adelicLevi_empty _) hp
  have hne : FundamentalDomainFolding.lipschitzBallIndicator (WeightedUnfolding.cL N E * R) ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m) ≠ 0 := by
    have hl' : lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m) ≤ WeightedUnfolding.cL N E * R ∧
        lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m)⁻¹ ≤ WeightedUnfolding.cL N E * R := hl
    simp only [FundamentalDomainFolding.lipschitzBallIndicator]
    rw [if_pos hl']
    exact one_ne_zero
  obtain ⟨_, f2, _⟩ := fa d1 dd E N h2 _ (WeightedUnfolding.cL N E * R) m p.1.1 p.2 (mul_nonneg hc hR0) (FundamentalDomainFolding.lipschitzBallIndicator_support _) hne
  have b1 := f2 a a1 a2
  have b2 := f2 (N - a) (by omega) (by omega)
  have e : N - (N - a) = a := by omega
  rw [e] at b2
  have ca : (a : ℝ) ≤ N := by exact_mod_cast a2.le
  have cb : ((N - a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have q0 : 0 ≤ WeightedUnfolding.cL N E * R := mul_nonneg hc hR0
  have q1 : 4 * (WeightedUnfolding.cL N E * R) * a ≤ 4 * (WeightedUnfolding.cL N E * R) * N := mul_le_mul_of_nonneg_left ca (by positivity)
  have q2 : 4 * (WeightedUnfolding.cL N E * R) * ((N - a : ℕ) : ℝ) ≤ 4 * (WeightedUnfolding.cL N E * R) * N := mul_le_mul_of_nonneg_left cb (by positivity)
  have q3 : 4 * (WeightedUnfolding.cL N E * R) * N < T := by nlinarith
  constructor <;> linarith
theorem part (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness) (i : Fin (N / 2))
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (μ : Measure (AdelicLeviType E N ∅)) (α αQ : AdelicLeviType E N ∅ → ℝ) (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N) (hμ : μ.IsHaarMeasure)
    (hα : FdW ((RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅)) α)
    (hαQ : FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) ∅ (SymmetricBreakSet N {i})).subgroupOf (AdelicLevi₂ E ∅)) αQ) (hβ : IwP ∅ (SymmetricBreakSet N {i}) β) :
    ∃ T1 : ℝ, ∀ (R B T : ℝ) (r : ℕ) (t : ProductTestFunction₄ E N) (g : AdelicGeneralLinear E N → ℝ) (L G0 : ℝ), 1 ≤ R → T1 * R ≤ T →
      LeviLevelData ∅ ∅ J R r B Set.univ t → Measurable g → (∀ m, |g m| ≤ G0) →
      (∀ γ ∈ RationalLeviTwoPowerGroup E (N := N) ∅, ∀ m, g (γ * m) = g m) → (∀ m, g m ≠ 0 → ∀ j, halfPolygonVector h2 m j ≤ L) →
      (∀ m, g m ≠ 0 → T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1))) →
      LevelIntegral ∅ μ α g t.fn id = LevelIntegral ∅ μ αQ (fun m => g m * standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) m) t.fn β := by
  have hi := i.2
  have hN : 1 ≤ N := by omega
  have hc := cL_nonneg (E := E) hN
  refine ⟨4 * WeightedUnfolding.cL N E * N + 1, fun R B T r t g L G0 hR hT ht hgm hgb hgi hgL hgT => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hT' : 4 * WeightedUnfolding.cL N E * N * R < T := by nlinarith
  haveI : Countable ((RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅)) := gam_count le_rfl _
  haveI := hμ
  obtain ⟨K, hKd⟩ : ∃ K : AdelicLeviType E N ∅ → ℂ, K = fun m : AdelicLeviType E N ∅ => leviTwistedKernel ∅ t.fn (m : AdelicGeneralLinear E N) := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : AdelicLeviType E N ∅ → ℂ, H = fun m : AdelicLeviType E N ∅ => (g (m : AdelicGeneralLinear E N) : ℂ) * K m := ⟨_, rfl⟩
  have hKm : Measurable K := hKd ▸ ker_meas d1 hN ht hJo
  have hHm : Measurable H := hHd ▸ (Complex.measurable_ofReal.comp (hgm.comp measurable_subtype_coe)).mul hKm
  have hKinv : ∀ γ ∈ RationalLeviTwoPowerGroup E (N := N) ∅, ∀ x : AdelicGeneralLinear E N, leviTwistedKernel ∅ t.fn (γ * x) = leviTwistedKernel ∅ t.fn x := fun γ hγ x => by
    obtain ⟨δ, k, hδ, e⟩ := form_H (RationalLevi E (N := N) ∅) hγ
    rw [e, mul_assoc, FundamentalDomainFolding.ker_rat sym0 hδ, FundamentalDomainFolding.ker_sc]
  have hHi : ∀ γ ∈ (RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅), ∀ m : AdelicLeviType E N ∅, H (γ * m) = H m := fun γ hγ m => by
    have h1 := Subgroup.mem_subgroupOf.1 hγ
    simp only [hHd, hKd, Subgroup.coe_mul]
    rw [hgi _ h1, hKinv _ h1]
  have hne : ∀ m : AdelicLeviType E N ∅, H m ≠ 0 → g m ≠ 0 ∧ ∃ p : ↥(RationalLevi E (N := N) ∅) × ℤ, t.fn (FundamentalDomainFolding.yy (m : AdelicGeneralLinear E N) p) ≠ 0 := fun m e => by
    rw [hHd] at e
    have e1 := left_ne_zero_of_mul e
    have e2 := right_ne_zero_of_mul e
    refine ⟨by exact_mod_cast e1, ?_⟩
    by_contra c
    push Not at c
    apply e2
    rw [hKd]
    show leviTwistedKernel ∅ t.fn (m : AdelicGeneralLinear E N) = 0
    rw [FundamentalDomainFolding.leviKernel_eq_tsum]
    simp only [c, tsum_zero]
  obtain ⟨C, hC, hCm⟩ := FundamentalDomainFolding.cpt_M (E := E) (N := N) (I := ∅) d1 h2 dd fa cp sym0 hN |L| (WeightedUnfolding.cL N E * R) (mul_nonneg hc hR0)
  have hsup : ∀ m : AdelicLeviType E N ∅, H m ≠ 0 → ∃ γ ∈ RationalLeviTwoPowerGroup E (N := N) ∅, γ * (m : AdelicGeneralLinear E N) ∈ C := fun m e => by
    obtain ⟨e1, p, hp⟩ := hne m e
    exact hCm _ m.2 p.1.1 p.2 (WeightedUnfolding.lev_lip hN ht hR (mem_adelicLevi_empty _) hp)
      (fun j => by
        rw [abs_of_nonneg (qv_apply_nonneg h2 _ j)]
        exact (hgL _ e1 j).trans (le_abs_self _))
      (standardIndicator_eq_one_of_deg_eq h2 ∅ _ (by simp))
  obtain ⟨c, hcb⟩ := ker_bd d1 hN ht hC
  have hbd : ∀ m : AdelicLeviType E N ∅, ‖H m‖ ≤ |G0| * |c| := fun m => by
    by_cases e : H m = 0
    · rw [e, norm_zero]
      positivity
    obtain ⟨γ, hγ, hm⟩ := hsup m e
    have h3 := hcb _ hm
    rw [hKinv γ hγ] at h3
    rw [hHd]
    simp only [hKd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((hgb _).trans (le_abs_self _)) (h3.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  have hCM : IsCompact ((Subtype.val : AdelicLeviType E N ∅ → AdelicGeneralLinear E N) ⁻¹' C) :=
    (adelicLevi_isClosed (E := E) (N := N) (I := ∅)).isClosedEmbedding_subtypeVal.isCompact_preimage hC
  have hint0 : Integrable (fun m => α m * ‖H m‖) μ :=
    FundamentalDomainFolding.int_sat (Γ := (RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅)) hα hCM.isClosed.measurableSet hCM.measure_lt_top.ne hHm.norm (c := |G0| * |c|) (fun m => by rw [abs_norm]; exact hbd m) fun m e => by
      obtain ⟨γ, hγ, hm⟩ := hsup m (fun e' => e (by rw [e', norm_zero]))
      exact ⟨⟨γ, mem_adelicLevi_empty _⟩, Subgroup.mem_subgroupOf.2 hγ, hm⟩
  have hIC : Integrable (fun m => (α m : ℂ) * H m) μ :=
    hint0.mono' ((Complex.measurable_ofReal.comp hα.1).mul hHm).aestronglyMeasurable
      (Eventually.of_forall fun m => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα.2.1 m)])
  have hI' : ∀ j ∈ SymmetricBreakSet N {i}, 1 ≤ j ∧ j < N := fun j hj => (SymB_IB (N := N) {i}).1 j hj
  have hSm : Measurable fun m : AdelicLeviType E N ∅ => standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) (m : AdelicGeneralLinear E N) :=
    (FundamentalDomainFolding.measurable_standardIndicator d1 h2 fun j hj => (hI' j hj).2.le).comp measurable_subtype_coe
  have hs : ∀ m : AdelicLeviType E N ∅, H m ≠ 0 → HasSum (fun γ : ↥((RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅)) =>
      (fun m : AdelicLeviType E N ∅ => αQ m * standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) (m : AdelicGeneralLinear E N)) (γ.1 * m)) 1 := fun m e => by
    obtain ⟨e1, p, hp⟩ := hne m e
    refine flag_sum d1 h2 (Finset.empty_subset _) hI' hαQ m (by simp) fun j hj => ?_
    have hq := gaps_pos d1 h2 dd fa (a := (i : ℕ) + 1) hN hR ht hT' (by omega) (by omega) hp (hgT _ e1)
    simp only [SymmetricBreakSet, Finset.image_singleton, Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hq.1
    · exact hq.2
  have hu := (FundamentalDomainFolding.integral_weight_mul_eq (μ := μ) (Γ := (RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅)) (β := fun m : AdelicLeviType E N ∅ => αQ m * standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) (m : AdelicGeneralLinear E N)) hα (hαQ.1.mul hSm)
    (fun m => mul_nonneg (hαQ.2.1 m) (by
      show 0 ≤ standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) (m : AdelicGeneralLinear E N)
      rcases standardIndicator_eq_zero_or_one h2 (SymmetricBreakSet N {i}) (m : AdelicGeneralLinear E N) with h0 | ⟨h0, _⟩ <;> rw [h0] <;> norm_num)) hHm hHi hs hIC).2
  have E1 : LevelIntegral ∅ μ α g t.fn id = ∫ m, (α m : ℂ) * H m ∂μ := by
    simp only [LevelIntegral]
    refine integral_congr_ae (Eventually.of_forall fun m => ?_)
    simp only [hHd, hKd, id]
    push_cast
    ring
  have E2 : LevelIntegral ∅ μ αQ (fun m => g m * standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) m) t.fn β =
      ∫ m, ((αQ m * standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) (m : AdelicGeneralLinear E N) : ℝ) : ℂ) * H m ∂μ := by
    simp only [LevelIntegral]
    refine integral_congr_ae (Eventually.of_forall fun m => ?_)
    obtain ⟨k, hk, e, _⟩ := hβ m.1 m.2
    have : leviTwistedKernel ∅ t.fn (β m) = leviTwistedKernel ∅ t.fn (m : AdelicGeneralLinear E N) := by
      rw [e, ker_K ht ((LeviMaximalCompact₃ E (N := N) ∅).inv_mem hk)]
    simp only [hHd, hKd, this]
    push_cast
    ring
  rw [E1, E2]
  exact hu.symm
end LevelDataPolygons
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange.MatrixLatticeDatum
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section gen
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem symmetricBreakSet_empty : SymmetricBreakSet N (∅ : Finset (Fin (N / 2))) = ∅ := by simp [SymmetricBreakSet]
theorem child0 (hU : LeviUnfolding) (hC : ConstantTermStep) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
    {U' : Finset (AutomorphicRepresentationsGL.CP E)} (i : Fin (N / 2))
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)}
    (μ : Measure (AdelicLeviType E N ∅)) (αQ : AdelicLeviType E N ∅ → ℝ) (β : AdelicGeneralLinear E N → AdelicGeneralLinear E N)
    (μ' : Measure (AdelicLeviType E N (SymmetricBreakSet N {i}))) (α' : AdelicLeviType E N (SymmetricBreakSet N {i}) → ℝ)
    (ν : Measure (AdelicRelativeUnipotent E N ∅ (SymmetricBreakSet N {i})))
    (hμ : μ.IsHaarMeasure) (hμ' : μ'.IsHaarMeasure) (hν : ν.IsHaarMeasure)
    (hαQ : FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) ∅ (SymmetricBreakSet N {i})).subgroupOf (AdelicLevi₂ E ∅)) αQ)
    (hα' : FdW ((RationalLeviTwoPowerGroup E (N := N) (SymmetricBreakSet N {i})).subgroupOf (AdelicLevi₂ E (SymmetricBreakSet N {i}))) α')
    (hβm : Measurable β) (hβ : IwP ∅ (SymmetricBreakSet N {i}) β)
    (hCl : LevelDataPolygons.LevelBoundForWeight h2 {i} U' J δ w μ' α') :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ (r' : ℕ) (C C' T1 : ℝ), ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
      (k : ∀ i, GC N → CochainMatrix N (δ i)), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → 0 < c → IsAdmissibleProfile N {i} r' c ρ →
      (∀ v ∈ U', Chain (w v) (k v) ∧ (∀ y, k v y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k v) ≤ Bd ∧
        ∀ m : GC N, inM (SymmetricBreakSet N {i}) (m : Matrix (Fin N) (Fin N) ℂ) →
          complexRelativeConstantTerm ∅ (SymmetricBreakSet N {i}) (t.fi v) m = cT (SymmetricBreakSet N {i}) (fun y => fk (w v) (k v) (AntidiagonalPermGL N * y)) m) →
      LeviLevelData ∅ (SymmetricBreakSet N {i}) J R r Bd Set.univ t →
      ‖LevelIntegral ∅ μ αQ (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 (SymmetricBreakSet N {i}) m) t.fn β‖ ≤
        C' * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T) := by
  have h := fun μ αQ β μ' α' ν hμ hμ' hν hαQ hα' hβm hβ hCl => LevelDataPolygons.child (N := N) (E := E) hU hC d1 h2 dd fa cp (B := ∅) (U' := U') (i := i) (by simp) hJo hJc
    (δ := δ) (w := w) μ αQ β μ' α' ν hμ hμ' hν hαQ hα' hβm hβ hCl
  have e1 : (insert i (∅ : Finset (Fin (N / 2)))) = {i} := rfl
  rw [e1, symmetricBreakSet_empty] at h
  exact h μ αQ β μ' α' ν hμ hμ' hν hαQ hα' hβm hβ hCl
end gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n) {h2 : DegreeSupermodularNorthcott} {χ : ℝ → ℝ}
def ChH (J₁ : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (δ : AutomorphicRepresentationsGL.CP E → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (U : Finset (AutomorphicRepresentationsGL.CP E)) (i : Fin ((n + 1) / 2)) (r : ℕ) (R Bd : ℝ) (t : ProductTestFunction₄ E (n + 1)) (k : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) : Prop :=
  ∀ v ∈ U, Chain (w v) (k v) ∧ (∀ y, k v y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k v) ≤ Bd ∧
    ∀ m : GC (n + 1), inM (SymmetricBreakSet (n + 1) {i}) (m : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) →
      complexRelativeConstantTerm ∅ (SymmetricBreakSet (n + 1) {i}) (t.fi v) m = cT (SymmetricBreakSet (n + 1) {i}) (fun y => fk (w v) (k v) (AntidiagonalPermGL (n + 1) * y)) m
theorem bound_single_break_empty_level (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hχ : IsCutoffProfile χ) {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ}
    (hα : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀) {U : Finset (AutomorphicRepresentationsGL.CP E)}
    {J : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)}
    (i : Fin ((n + 1) / 2)) (hCl : LevelDataPolygons.Cl h2 {i} U J δ w) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ C C' T1 : ℝ, 1 ≤ T1 ∧ ∀ (R Bd s : ℝ) (t : ProductTestFunction₄ E (n + 1)) (k : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)),
      1 ≤ R → 1 ≤ Bd → T1 * R ≤ s → ChH J δ w U i r R Bd t k → LeviLevelData ∅ ∅ J R r Bd Set.univ t →
      ‖LevelIntegral ∅ (μ0 d) α₀ (DerivTruncationFunction h2 χ s i) t.fn id‖ ≤ C' * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-s) := by
  classical
  have := d.hS.lgA
  have hN1 : 1 ≤ n + 1 := by omega
  have hμ0 := μ0_haar d
  obtain ⟨-, ⟨ν, hν⟩, -, ⟨αQ, hαQ⟩⟩ := fdx deg1 E (n + 1) ∅ (SymmetricBreakSet (n + 1) {i}) hN1
  obtain ⟨⟨μ', hμ'⟩, -, ⟨α', hα'⟩, -⟩ := fdx deg1 E (n + 1) (SymmetricBreakSet (n + 1) {i}) ∅ hN1
  obtain ⟨β, hβm, hβ⟩ := hW E (n + 1) ∅ (SymmetricBreakSet (n + 1) {i}) (Finset.empty_subset _)
  obtain ⟨r0, hr0⟩ := child0 hU hC deg1 h2 dual polygonSymmetryOfKernelSupport_holds (cpt deg1) (U' := U) i hJo hJc (δ := δ) (w := w) (μ0 d) αQ β μ' α' ν hμ0 hμ' hν hαQ hα' hβm hβ
    (hCl μ' α' hμ' hα')
  obtain ⟨Tp, hTp⟩ := LevelDataPolygons.part deg1 h2 dual polygonSymmetryOfKernelSupport_holds (cpt deg1) i hJo (μ0 d) α₀ αQ β hμ0 hα hαQ hβ
  refine ⟨r0, fun r hr => ?_⟩
  obtain ⟨r', C, C', T1, hch⟩ := hr0 r hr
  obtain ⟨c, hc0, hadm⟩ := exists_admP_rI (N := n + 1) hχ r'
  refine ⟨C, C' * c ^ ((n + 1) / 2), 1 + |T1| + |Tp|, by linarith [abs_nonneg T1, abs_nonneg Tp], fun R Bd s t k hR hBd hs hUh hL => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hs1 : 0 < s := by nlinarith [abs_nonneg T1, abs_nonneg Tp]
  have hsT1 : T1 * R ≤ s := by nlinarith [le_abs_self T1, abs_nonneg Tp]
  have hsTp : Tp * R ≤ s := by nlinarith [le_abs_self Tp, abs_nonneg T1]
  have hTr := isTruncationFunction_deriv (E := E) (n := n) (h2 := h2) hχ hs1 i
  obtain ⟨G0, hG0⟩ := hTr.bd
  have hne : ∀ m : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), DerivTruncationFunction h2 χ s i m ≠ 0 → ∀ j, rI χ (n + 1) i j (halfPolygonVector h2 m j / s - LevelDataPolygons.cj (n + 1) j) ≠ 0 := fun m e j => LevelDataPolygons.factor_ne_zero_of_GP_ne_zero e j
  have hup : ∀ m : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), DerivTruncationFunction h2 χ s i m ≠ 0 → ∀ j, halfPolygonVector h2 m j / s - LevelDataPolygons.cj (n + 1) j ≤ 1 / 2 := fun m e j =>
    not_lt.1 fun e' => hne m e j ((hadm i).supp j _ e')
  have hlow : ∀ m : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), DerivTruncationFunction h2 χ s i m ≠ 0 → 0 ≤ halfPolygonVector h2 m i / s - LevelDataPolygons.cj (n + 1) i := fun m e =>
    not_lt.1 fun e' => hne m e i ((hadm i).profileEqZeroOfNeg i (by simp) _ e')
  rw [hTp R Bd s r t (DerivTruncationFunction h2 χ s i) (s * (((n + 1 : ℕ) : ℝ) ^ 2 + 1)) G0 hR hsTp hL hTr.meas hG0
    (fun γ hγ m => hTr.inv γ (leviLattice_eq.le hγ) m) (fun m e j => le_mul_of_GP_ne_zero (hadm i).supp hs1 e j)
    (fun m e => LevelDataPolygons.gap_sum h2 m s hs1 i (hlow m e) (hup m e))]
  have := hch R Bd s c (rI χ (n + 1) i) t k hR hBd hsT1 hc0 (hadm i) hUh (hL.mono le_rfl le_rfl le_rfl (subset_refl _) (Finset.empty_subset _))
  refine this.trans (le_of_eq ?_)
  ring
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange.MatrixLatticeDatum
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
theorem term_le {Ci Ci' a R B S s : ℝ} {D : ℕ} (hS : |Ci| ≤ S) (ha : 1 ≤ a) (hR : 0 ≤ R) (hB : 1 ≤ B) :
    Ci' * Real.exp (Ci * (a * R)) * (a * Real.exp (a * R) * B) ^ D * Real.exp (-s) ≤
      |Ci'| * a ^ D * Real.exp ((S * a + D * a) * R) * B ^ D * Real.exp (-s) := by
  have ha0 : 0 ≤ a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have e : Real.exp ((S * a + D * a) * R) = Real.exp (S * (a * R)) * Real.exp (a * R) ^ D := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (Ci * (a * R)) ≤ Real.exp (S * (a * R)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hS) (by positivity))
  have h1 : Ci' * Real.exp (Ci * (a * R)) ≤ |Ci'| * Real.exp (S * (a * R)) :=
    mul_le_mul (le_abs_self _) h3 (Real.exp_pos _).le (abs_nonneg _)
  have h2 : 0 ≤ (a * Real.exp (a * R) * B) ^ D * Real.exp (-s) := by positivity
  calc _ = (Ci' * Real.exp (Ci * (a * R))) * ((a * Real.exp (a * R) * B) ^ D * Real.exp (-s)) := by ring
    _ ≤ (|Ci'| * Real.exp (S * (a * R))) * ((a * Real.exp (a * R) * B) ^ D * Real.exp (-s)) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by rw [e, mul_pow, mul_pow]; ring
theorem chain_data {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {k : GC N → CochainMatrix N δ} {R B Cv a : ℝ} {r : ℕ}
    (h : IsSmoothAlongLevi ∅ (cT ∅ fun y => fk w k (AntidiagonalPermGL N * y)) ∧ HasBoundedLeviDerivs ∅ r (cT ∅ fun y => fk w k (AntidiagonalPermGL N * y)) (Cv * Real.exp (Cv * R) * B) ∧
      (∀ y : GC N, inM ∅ (y : Matrix (Fin N) (Fin N) ℂ) → cT ∅ (fun y => fk w k (AntidiagonalPermGL N * y)) y ≠ 0 → memExpEntryBall (Cv * R) y) ∧
      ∀ g ∈ (SymmetricComplexGL N).K, inM ∅ (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y : GC N, inM ∅ (y : Matrix (Fin N) (Fin N) ℂ) →
        cT ∅ (fun y => fk w k (AntidiagonalPermGL N * y)) ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = cT ∅ (fun y => fk w k (AntidiagonalPermGL N * y)) y)
    (hv : Cv ≤ a) (ha : 0 ≤ a) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    IsSmoothAlongLevi ∅ (fun y => fk w k (AntidiagonalPermGL N * y)) ∧ HasBoundedLeviDerivs ∅ r (fun y => fk w k (AntidiagonalPermGL N * y)) (a * Real.exp (a * R) * B) ∧
      (∀ y, fk w k (AntidiagonalPermGL N * y) ≠ 0 → memExpEntryBall (a * R) y) ∧
      ∀ g ∈ (SymmetricComplexGL N).K, ∀ y, fk w k (AntidiagonalPermGL N * ((TwistedTraceFormula.thJ g)⁻¹ * y * g)) = fk w k (AntidiagonalPermGL N * y) := by
  have e : cT ∅ (fun y => fk w k (AntidiagonalPermGL N * y)) = fun y => fk w k (AntidiagonalPermGL N * y) := funext (cT_empty_apply _)
  rw [e] at h
  obtain ⟨s1, s2, s3, s4⟩ := h
  refine ⟨s1, s2.mono le_rfl (mul_le_mul_of_nonneg_right (LevelDataPolygons.C_exp_le hv ha hR) hB),
    fun y hy => LevelDataPolygons.ball_mono_radius (mul_le_mul_of_nonneg_right hv hR) (s3 y (LevelDataPolygons.inLevi_empty _) hy), fun g hg y => s4 g hg (LevelDataPolygons.inLevi_empty _) y (LevelDataPolygons.inLevi_empty _)⟩
theorem continuous_entry_of_smooth {N : ℕ} {X Y : Type} {k : GC N → Matrix X Y ℂ} (h : SmK k) (P : X) (Q : Y) : Continuous fun x => k x P Q :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨F, hF, he⟩ := h P Q x
    exact ContinuousAt.congr (hF.continuous.comp Units.continuous_val).continuousAt (he.mono fun _ h => h.symm)
theorem continuous_fk {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {k : GC N → CochainMatrix N δ} (h : SmK k) : Continuous (fk w k) := by
  unfold fk Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]
  exact continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun Q _ => continuous_const.mul (continuous_entry_of_smooth h Q P)
theorem hasCompactSupport_fk {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {k : GC N → CochainMatrix N δ} (h : HasCompactSupport k) : HasCompactSupport (fk w k) :=
  h.comp_left (g := fun M => (sI w * M).trace) (by simp)
end EmptyLevelBound
set_option maxHeartbeats 1000000 in
theorem truncatedIntegralAsymptConst_of_unfolding (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) : TruncatedIntegralAsymptConstOneRate := by
  intro E _ _ n d h2 χ hχ hLL h0 hcmp hcard δ _ _ w J hJo hJc
  classical
  have := d.hS.lgA
  by_cases hN0 : (n + 1) / 2 = 0
  · refine ⟨0, 0, 0, 0, fun R B T T' k φ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    have : IsEmpty (Fin ((n + 1) / 2)) := by rw [hN0]; exact Fin.isEmpty
    have e : ∀ T, (FT h2 χ T : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) = fun _ => 1 := fun T => by
      funext x
      simp [FT]
    rw [e, e]
    simp
  have hN1 : 1 ≤ n + 1 := by omega
  obtain ⟨J₁, a1, a2, a3, a4, a5, a6⟩ := EmptyLevelBound.exists_small_normal_subgroup_star_mem J hJo
  obtain ⟨-, -, ⟨α₀, hα₀⟩, -⟩ := fdx deg1 E (n + 1) ∅ ∅ hN1
  have hcl : ∀ i : Fin ((n + 1) / 2), LevelDataPolygons.Cl h2 {i} Finset.univ J₁ δ w := fun i =>
    BreakInductionStep.cl_all hIB hU hC hW fdx deg1 h2 dual polygonSymmetryOfKernelSupport_holds (cpt deg1) hLL h0 hcmp a1 a2 (w := w) ((n + 1) / 2) {i} Finset.univ ⟨i, by simp⟩
      (by omega) (by simpa using by omega)
  choose r0 hr0 using fun i => EmptyLevelBound.bound_single_break_empty_level d (h2 := h2) hU hC hW hχ hα₀ a1 a2 (δ := δ) (w := w) i (hcl i)
  obtain ⟨r, hr⟩ : ∃ r, r = Finset.univ.sup r0 := ⟨_, rfl⟩
  have hri : ∀ i, r ≥ r0 i := fun i => by rw [hr]; exact Finset.le_sup (Finset.mem_univ i)
  choose Ci Ci' Ti hTi hB using fun i => hr0 i r (hri i)
  have hsym : IsThetaStableBreakSet (n + 1) ∅ := LevelDataPolygons.sym0
  choose Cv hCv using fun v => h0 (δ v) (w v) ∅ hsym r
  obtain ⟨a, hadef⟩ : ∃ a, a = 1 + ∑ v, |Cv v| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ v, |Cv v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha1 : 1 ≤ a := by rw [hadef]; linarith
  have ha0 : 0 ≤ a := by linarith
  have haV : ∀ v, Cv v ≤ a := fun v => by
    have := Finset.single_le_sum (f := fun v => |Cv v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
    rw [hadef]
    linarith [le_abs_self (Cv v)]
  obtain ⟨D, hD⟩ : ∃ D, D = Fintype.card (AutomorphicRepresentationsGL.CP E) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, |Ci i| := ⟨_, rfl⟩
  have hSi : ∀ i, |Ci i| ≤ S := fun i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => |Ci i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨Tm, hTm⟩ : ∃ Tm, Tm = 1 + ∑ i, |Ti i| := ⟨_, rfl⟩
  have hTm1 : 1 ≤ Tm := by
    rw [hTm]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => abs_nonneg (Ti i)]
  have hTmi : ∀ i, Ti i ≤ Tm := fun i => by
    have := Finset.single_le_sum (f := fun i => |Ti i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hTm]
    linarith [le_abs_self (Ti i)]
  refine ⟨r, S * a + D * a, (∑ i, |Ci' i|) * a ^ D, Tm * a, fun R B T T' k φ hR hB1 hT hTT hch hball hCn hφJ hφc hφB hφl => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hφ := EmptyLevelBound.act_J a3 a4 hφJ
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = a * R := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = a * Real.exp (a * R) * B := ⟨_, rfl⟩
  have hRR : R ≤ R₁ := by rw [hR₁]; nlinarith
  have hone : 1 ≤ a * Real.exp (a * R) := by
    have := Real.one_le_exp (by positivity : 0 ≤ a * R)
    nlinarith
  have hBB : B ≤ B₁ := by rw [hB₁]; nlinarith
  have hT1 : 1 ≤ T := by nlinarith
  have hF1 : 1 ≤ R₁ := by linarith
  have hF2 : 1 ≤ B₁ := by linarith
  let A : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ := fun v => fk (w v) (k v)
  have hAc : ∀ v, Continuous (A v) := fun v => EmptyLevelBound.continuous_fk (w v) (hch v).1.sm
  have hAs : ∀ v, HasCompactSupport (A v) := fun v => EmptyLevelBound.hasCompactSupport_fk (w v) (hch v).1.cs
  have hφcont : Continuous φ := EmptyLevelBound.cont_of_right hJo fun j hj y => (hφJ j hj y).2
  let O := EmptyLevelBound.oO a1 hφ
  let t := EmptyLevelBound.tT A (EmptyLevelBound.avg O)
  have hL : LeviLevelData ∅ ∅ J₁ R₁ r B₁ Set.univ t := EmptyLevelBound.levelData_empty_average a3 hφJ a6 hφc (fun y => (hφB y).trans hBB)
    (fun y e => ⟨(hφl y e).1.trans hRR, (hφl y e).2.trans hRR⟩) A Set.univ ∅ fun v _ => by
      have := EmptyLevelBound.chain_data (hCv v R B (k v) hR (hch v) (hball v) (hCn v)) (haV v) ha0 hR0 hB0
      rw [hR₁, hB₁]
      exact this
  have hbar : Continuous (EmptyLevelBound.avg O) := EmptyLevelBound.cont_of_right a1 fun j hj y => EmptyLevelBound.avg_right a3 hφJ a6 hj y
  have hbarc : HasCompactSupport (EmptyLevelBound.avg O) := EmptyLevelBound.avg_cs hφc
  have hf := EmptyLevelBound.continuous_testFunction₂ d A _ hAc hbar
  have hfc := EmptyLevelBound.hasCompactSupport_testFunction d A _ hAs hbarc
  have hUh : ∀ i, EmptyLevelBound.ChH J₁ δ w Finset.univ i r R₁ B₁ t k := fun i v _ => ⟨hch v, fun y e => LevelDataPolygons.ball_mono_radius hRR (hball v y e),
    (hCn v).trans hBB, fun m hm => by
      have e : cT ∅ (fun y => fk (w v) (k v) (AntidiagonalPermGL (n + 1) * y)) = fun y => fk (w v) (k v) (AntidiagonalPermGL (n + 1) * y) := funext (EmptyLevelBound.cT_empty_apply _)
      have := hcmp (δ v) (w v) ∅ (SymmetricBreakSet (n + 1) {i}) (k v) (Finset.empty_subset _) (hch v) m hm
      rw [e] at this
      exact this.symm⟩
  have hbd : ∀ s, T ≤ s → ∀ i, ‖JT d (EmptyLevelBound.DerivTruncationFunction h2 χ s i) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct A) (EmptyLevelBound.avg O))‖ ≤
      |Ci' i| * a ^ D * Real.exp ((S * a + D * a) * R) * B ^ D * Real.exp (-s) := fun s hs i => by
    have hs1 : Ti i * R₁ ≤ s := by
      have h1 : Ti i * R₁ ≤ Tm * R₁ := mul_le_mul_of_nonneg_right (hTmi i) (by linarith)
      rw [hR₁] at h1 ⊢
      nlinarith
    have hs0 : 0 < s := by linarith
    rw [EmptyLevelBound.JT_eq_empty_level_integral d (EmptyLevelBound.isTruncationFunction_deriv hχ hs0 i) hα₀ hf hfc]
    have := hB i R₁ B₁ s t k hF1 hF2 hs1 (hUh i) hL
    refine this.trans ?_
    rw [hR₁, hB₁, ← hD]
    exact EmptyLevelBound.term_le (hSi i) ha1 hR0 hB1
  obtain ⟨M, hM⟩ : ∃ M, M = (∑ i, |Ci' i|) * a ^ D * Real.exp ((S * a + D * a) * R) * B ^ D := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => abs_nonneg (Ci' i)
    positivity
  have key := EmptyLevelBound.mvt (g := fun s => JT d (FT h2 χ s) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct A) (EmptyLevelBound.avg O)))
    (g' := fun s => -s⁻¹ * ∑ i, JT d (EmptyLevelBound.DerivTruncationFunction h2 χ s i) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct A) (EmptyLevelBound.avg O))) hTT
    (fun s hs => EmptyLevelBound.hasDerivAt_JT_FT d hχ hf hfc (by linarith)) (fun s hs => ?_) hM0
  · have e : ∀ s, 0 < s → JT d (FT h2 χ s) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ) = JT d (FT h2 χ s) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct A) (EmptyLevelBound.avg O)) :=
      fun s hs => (EmptyLevelBound.JT_average_eq d (EmptyLevelBound.isTruncationFunction_of_isCutoffProfile hχ hs) hAc hAs hφcont hφc hα₀).symm
    rw [e T (by linarith), e T' (by linarith), ← hD]
    refine key.trans (le_of_eq ?_)
    rw [hM]
  · have hs1 : 1 ≤ s := by linarith
    have hs0 : 0 < s := by linarith
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0)]
    have h1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    have h2' : ‖∑ i, JT d (EmptyLevelBound.DerivTruncationFunction h2 χ s i) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct A) (EmptyLevelBound.avg O))‖ ≤ M * Real.exp (-s) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hbd s hs i).trans (le_of_eq ?_)
      rw [hM, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    calc _ ≤ 1 * (M * Real.exp (-s)) := mul_le_mul h1 h2' (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange.MatrixLatticeDatum
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section gen
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem stepF0 [DecidableEq (AutomorphicRepresentationsGL.CP E)] (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hF : LeviHaarAndWeightsExist) (d1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (dd : DegreeDuality) (fa : PolygonSymmetryOfKernelSupport) (cp : MahlerCompactness)
    (h0 : ConstantTermIsLevelData (N := N)) (hcmp : ConstantTermsCompose (N := N)) (hNpos : 0 < N / 2)
    {U : Finset (AutomorphicRepresentationsGL.CP E)} {w0 : AutomorphicRepresentationsGL.CP E}
    {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hJo : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    (hJc : IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)}
    (hch : ∀ i, i ∉ (∅ : Finset (Fin (N / 2))) → LevelDataPolygons.Cl h2 (insert i ∅) (U.erase w0) J δ w)
    (μ : Measure (AdelicLeviType E N ∅)) (α : AdelicLeviType E N ∅ → ℝ) (hμ : μ.IsHaarMeasure)
    (hα : FdW ((RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E ∅)) α) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∀ CL : ℝ, ∃ (r' : ℕ) (C C' T1 : ℝ), ∀ (R Bd T c : ℝ) (ρ : Fin (N / 2) → ℝ → ℝ) (t : ProductTestFunction₄ E N)
      (k : ∀ i, GC N → CochainMatrix N (δ i)) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ), 1 ≤ R → 1 ≤ Bd → T1 * R ≤ T → IsAdmissibleProfile N ∅ r' c ρ →
      (∀ i ∈ U, i ≠ w0 → Chain (w i) (k i) ∧ (∀ y, k i y ≠ 0 → memExpEntryBall R y) ∧ CnK r (k i) ≤ Bd ∧
        ∀ m : GC N, inM ∅ (m : Matrix (Fin N) (Fin N) ℂ) → t.fi i m = cT ∅ (fun y => fk (w i) (k i) (AntidiagonalPermGL N * y)) m) →
      IsLeviAdmissibleField ∅ ψ (CL * R) r (CL * Real.exp (CL * R) * Bd) →
      (∀ m : GC N, inM ∅ (m : Matrix (Fin N) (Fin N) ℂ) → t.fi w0 m = dv ψ m) →
      LeviLevelData ∅ ∅ J R r Bd (↑U)ᶜ t →
      ‖LevelIntegral ∅ μ α (fun m => ProfileProduct N ρ T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 ∅ m) t.fn id‖ ≤
        C' * c ^ (N / 2) * Real.exp (C * R) * Bd ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T) := by
  have h := fun μ α hμ hα => BreakInductionStep.step_of_field_at_first_place (N := N) (E := E) hIB hU hC hW hF d1 h2 dd fa cp h0 hcmp hNpos (B := ∅) (U := U) (w0 := w0) hJo hJc (δ := δ) (w := w) hch μ α hμ hα
  rw [symmetricBreakSet_empty] at h
  exact h μ α hμ hα
end gen
theorem chi_adm {χ : ℝ → ℝ} {N : ℕ} (hχ : IsCutoffProfile χ) (r : ℕ) : ∃ c : ℝ, 0 < c ∧ IsAdmissibleProfile N ∅ r c fun _ => χ := by
  obtain ⟨C₀, h₀⟩ := bd_cs (contDiff_deriv_cutoffProfile hχ) (d_cs hχ) r
  refine ⟨1 + |C₀|, by positivity, fun _ => hχ.sm, fun _ s hs => hχ.zero s hs.le, fun _ _ s hs => ?_, fun _ h => (by simp at h), fun j m hm s => ?_⟩
  · rw [hχ.one s hs, hχ.one 0 le_rfl]
  · cases m with
    | zero =>
      have h01 := FiniteTestFunction₂.cutoffProfile_nonneg_le_one hχ s
      rw [iteratedDeriv_zero, abs_of_nonneg h01.1]
      linarith [abs_nonneg C₀]
    | succ m =>
      rw [iteratedDeriv_succ']
      have := (h₀ m (by omega) s).trans (le_abs_self _)
      linarith
theorem ball_bdd {N : ℕ} {X : Type} {k : GC N → X} [Zero X] [TopologicalSpace X] (h : HasCompactSupport k) : ∃ R : ℝ, 1 ≤ R ∧ ∀ y, k y ≠ 0 → memExpEntryBall R y := by
  have hg : Continuous fun y : GC N => ∑ a, ∑ b, (‖(y : Matrix (Fin N) (Fin N) ℂ) a b‖ + ‖((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b‖) := by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    have h1 : Continuous fun y : GC N => (y : Matrix (Fin N) (Fin N) ℂ) := Units.continuous_val
    have h2 : Continuous fun y : GC N => ((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) := Units.continuous_val.comp continuous_inv
    exact (((continuous_apply b).comp ((continuous_apply a).comp h1)).norm).add (((continuous_apply b).comp ((continuous_apply a).comp h2)).norm)
  obtain ⟨M, hM⟩ := (IsCompact.image h hg).bddAbove
  refine ⟨1 + |M|, by linarith [abs_nonneg M], fun y hy a b => ?_⟩
  have h1 : ∑ a, ∑ b, (‖(y : Matrix (Fin N) (Fin N) ℂ) a b‖ + ‖((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b‖) ≤ M := hM ⟨y, subset_tsupport _ hy, rfl⟩
  have h2 : ‖(y : Matrix (Fin N) (Fin N) ℂ) a b‖ + ‖((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤
      ∑ a, ∑ b, (‖(y : Matrix (Fin N) (Fin N) ℂ) a b‖ + ‖((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖(y : Matrix (Fin N) (Fin N) ℂ) a b‖ + ‖((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b‖)
      (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, (‖(y : Matrix (Fin N) (Fin N) ℂ) a b‖ + ‖((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b‖))
      (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ a))
  have h3 : M ≤ Real.exp (1 + |M|) := by
    have := Real.add_one_le_exp (1 + |M|)
    linarith [le_abs_self M, abs_nonneg M]
  have n1 := norm_nonneg ((y : Matrix (Fin N) (Fin N) ℂ) a b)
  have n2 := norm_nonneg (((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b)
  exact ⟨by linarith, by linarith⟩
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n) {h2 : DegreeSupermodularNorthcott} {χ : ℝ → ℝ}
theorem reduction_empty_level_average (hχ : IsCutoffProfile χ) {J J₁ : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {φ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ}
    {J₁o : IsOpen (J₁ : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))} {hφ : ∀ j ∈ J₁, act star j φ = φ}
    (hJ : J₁ ≤ J) (hJo : IsOpen (J : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (hφ' : ∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) (hn : ∀ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), ∀ j ∈ J₁, κ * j * κ⁻¹ ∈ J₁)
    (hcs : HasCompactSupport φ) {a : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ} (ha : ∀ i, Continuous (a i)) (hac : ∀ i, HasCompactSupport (a i))
    {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ} (hα : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀) {T : ℝ} (hT : 0 < T) :
    JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) φ) =
      LevelIntegral ∅ (μ0 d) α₀ (fun m => ProfileProduct (n + 1) (fun _ => χ) T (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 ∅ m) (tT a (avg (oO J₁o hφ))).fn id := by
  have hφc : Continuous φ := cont_of_right hJo fun j hj y => (hφ' j hj y).2
  have hbar : Continuous (avg (oO J₁o hφ)) := cont_of_right J₁o fun j hj y => avg_right hJ hφ' hn hj y
  rw [← JT_average_eq d (isTruncationFunction_of_isCutoffProfile hχ hT) ha hac hφc hcs hα (J₁o := J₁o) (hφ := hφ),
    JT_eq_empty_level_integral d (isTruncationFunction_of_isCutoffProfile hχ hT) hα (continuous_testFunction₂ d a _ ha hbar) (hasCompactSupport_testFunction d a _ hac (avg_cs hcs))]
  refine LevelDataPolygons.EQ_g fun m _ => ?_
  simp [standardFlagPolygonIndicator]
  rfl
theorem JT_sub_JT {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ} (hF : IsTruncationFunction F) {f₁ f₂ : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} (h1 : Continuous f₁) (h2' : Continuous f₂)
    (c1 : HasCompactSupport f₁) (c2 : HasCompactSupport f₂) : JT d F f₁ - JT d F f₂ = JT d F fun y => f₁ y - f₂ y := by
  have := d.hS.lgA
  simp only [JT_eq_integral_mul_Kd]
  refine Eq.trans (integral_sub (integrableOn_truncatedKernel d hF h1 c1) (integrableOn_truncatedKernel d hF h2' c2)).symm ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show WeightedTwistedKernel F f₁ x - WeightedTwistedKernel F f₂ x = _
  simp only [WeightedTwistedKernel, TwistedKernelDiagonal, SimpleTraceFormula.AutomorphicKernel]
  rw [Summable.tsum_sub (summable_twisted_conj (disc d) c1 x) (summable_twisted_conj (disc d) c2 x)]
  ring
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange.MatrixLatticeDatum
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n) {h2 : DegreeSupermodularNorthcott} {χ : ℝ → ℝ}
def upG [DecidableEq (AutomorphicRepresentationsGL.CP E)] (a : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ) (w₀ : AutomorphicRepresentationsGL.CP E) (c : GC (n + 1) → ℂ) : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ :=
  Function.update a w₀ c
set_option maxHeartbeats 1000000 in
theorem stepA [DecidableEq (AutomorphicRepresentationsGL.CP E)] (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) (hχ : IsCutoffProfile χ) (hLL : LocLem' (N := n + 1)) (h0 : ConstantTermIsLevelData (N := n + 1))
    (hcmp : ConstantTermsCompose (N := n + 1)) (hDJ : DivJ' (N := n + 1)) (hcard : (n + 1) / 2 + 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E))
    {δ : AutomorphicRepresentationsGL.CP E → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
    {J : Subgroup (SimpleTraceFormula.GF E (n + 1))} (hJo : IsOpen (J : Set (SimpleTraceFormula.GF E (n + 1)))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (hφJ : ∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) (hφc : HasCompactSupport φ) (w₀ : AutomorphicRepresentationsGL.CP E)
    {k₀ : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : ∀ v, Chain (w v) (k₀ v)) {hh₀ : GC (n + 1) → CochainMatrix (n + 1) (δ w₀)} (hK : Ker (w w₀) hh₀) (hD1 : LowersDegreeByOne hh₀)
    (c3 : Continuous (fk (w w₀) (dK (w w₀) 1 hh₀))) (s3 : HasCompactSupport (fk (w w₀) (dK (w w₀) 1 hh₀))) :
    Tendsto (fun T => JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct (upG (fun (v : AutomorphicRepresentationsGL.CP E) => fk (w v) (k₀ v)) w₀ (fk (w w₀) (dK (w w₀) 1 hh₀)))) φ)) atTop (𝓝 0) := by
  have := d.hS.lgA
  have hN1 : 1 ≤ n + 1 := by omega
  obtain ⟨J₁, a1, a2, a3, a4, a5, a6⟩ := exists_small_normal_subgroup_star_mem J hJo
  obtain ⟨-, -, ⟨α₀, hα₀⟩, -⟩ := fdx deg1 E (n + 1) ∅ ∅ hN1
  obtain ⟨A, hAdef⟩ : ∃ A, A = upG (fun (v : AutomorphicRepresentationsGL.CP E) => fk (w v) (k₀ v)) w₀ (fk (w w₀) (dK (w w₀) 1 hh₀)) := ⟨_, rfl⟩
  rw [← hAdef]
  have hAv : ∀ v, v ≠ w₀ → A v = fk (w v) (k₀ v) := fun v hv => by rw [hAdef, upG, Function.update_of_ne hv]
  have hAw : A w₀ = fk (w w₀) (dK (w w₀) 1 hh₀) := by rw [hAdef, upG, Function.update_self]
  have hAc : ∀ v, Continuous (A v) := fun v => by
    by_cases e : v = w₀
    · subst e; rw [hAw]; exact c3
    · rw [hAv v e]; exact continuous_fk (w v) (hk v).1.sm
  have hAs : ∀ v, HasCompactSupport (A v) := fun v => by
    by_cases e : v = w₀
    · subst e; rw [hAw]; exact s3
    · rw [hAv v e]; exact hasCompactSupport_fk (w v) (hk v).1.cs
  have hφ := act_J a3 a4 hφJ
  have hφcont : Continuous φ := cont_of_right hJo fun j hj y => (hφJ j hj y).2
  obtain ⟨Cφ, hCφ⟩ := hφcont.bounded_above_of_compact_support hφc
  choose Rv hRv1 hRv using fun v => ball_bdd (hk v).1.cs
  obtain ⟨Rh, hRh1, hRh⟩ := ball_bdd hK.cs
  obtain ⟨Rφ, hRφ1, hRφ⟩ := lip_bdd hφc
  obtain ⟨R, hRdef⟩ : ∃ R, R = 1 + ∑ v, Rv v + Rh + Rφ := ⟨_, rfl⟩
  have hRs0 : 0 ≤ ∑ v, Rv v := Finset.sum_nonneg fun v _ => by linarith [hRv1 v]
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have hRvR : ∀ v, Rv v ≤ R := fun v => by
    have := Finset.single_le_sum (f := Rv) (fun v _ => by linarith [hRv1 v]) (Finset.mem_univ v)
    rw [hRdef]; linarith
  have hRhR : Rh ≤ R := by rw [hRdef]; linarith
  have hRφR : Rφ ≤ R := by rw [hRdef]; linarith
  have hballk : ∀ v y, k₀ v y ≠ 0 → memExpEntryBall R y := fun v y e => LevelDataPolygons.ball_mono_radius (hRvR v) (hRv v y e)
  have hballh : ∀ y, hh₀ y ≠ 0 → memExpEntryBall R y := fun y e => LevelDataPolygons.ball_mono_radius hRhR (hRh y e)
  have hlip : ∀ y, φ y ≠ 0 → lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≤ R ∧ lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ ≤ R := fun y e =>
    ⟨(hRφ y (subset_tsupport _ e)).1.trans hRφR, (hRφ y (subset_tsupport _ e)).2.trans hRφR⟩
  have hfix : ∀ {v} {y : GC (n + 1)}, cT ∅ (fun y => fk (w v) (k₀ v) (AntidiagonalPermGL (n + 1) * y)) y = fk (w v) (k₀ v) (AntidiagonalPermGL (n + 1) * y) := fun {v y} => cT_empty_apply _ y
  by_cases hNp : 0 < (n + 1) / 2
  · have hch : ∀ i, i ∉ (∅ : Finset (Fin ((n + 1) / 2))) → LevelDataPolygons.Cl h2 (insert i ∅) (Finset.univ.erase w₀) J₁ δ w := fun i _ =>
      BreakInductionStep.cl_all hIB hU hC hW fdx deg1 h2 dual polygonSymmetryOfKernelSupport_holds (cpt deg1) hLL h0 hcmp a1 a2 (w := w) ((n + 1) / 2) (insert i ∅) (Finset.univ.erase w₀) ⟨i, by simp⟩
        (by omega) (by simp [Finset.card_erase_of_mem]; omega)
    obtain ⟨r, hr0⟩ := stepF0 hIB hU hC hW fdx deg1 h2 dual polygonSymmetryOfKernelSupport_holds (cpt deg1) h0 hcmp hNp (U := Finset.univ) (w0 := w₀) a1 a2 (δ := δ) (w := w) hch (μ0 d) α₀ (μ0_haar d) hα₀
    obtain ⟨CL, hCL⟩ := hDJ (δ w₀) (w w₀) r
    obtain ⟨r', C, C', T1, hmain⟩ := hr0 r le_rfl CL
    obtain ⟨c, hc0, hadm⟩ := chi_adm (N := n + 1) hχ r'
    obtain ⟨B, hBdef⟩ : ∃ B, B = 1 + ∑ v, |CnK r (k₀ v)| + |CnK r hh₀| + |Cφ| := ⟨_, rfl⟩
    have hBs0 : 0 ≤ ∑ v, |CnK r (k₀ v)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB1 : 1 ≤ B := by rw [hBdef]; linarith [abs_nonneg (CnK r hh₀), abs_nonneg Cφ]
    have hBv : ∀ v, CnK r (k₀ v) ≤ B := fun v => by
      have := Finset.single_le_sum (f := fun v => |CnK r (k₀ v)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
      rw [hBdef]
      linarith [abs_nonneg (CnK r hh₀), abs_nonneg Cφ, le_abs_self (CnK r (k₀ v))]
    have hBh : CnK r hh₀ ≤ B := by
      rw [hBdef]
      linarith [abs_nonneg Cφ, le_abs_self (CnK r hh₀)]
    have hBφ : ∀ y, ‖φ y‖ ≤ B := fun y => by
      rw [hBdef]
      linarith [hCφ y, abs_nonneg (CnK r hh₀), le_abs_self Cφ]
    obtain ⟨ψ, hψ, hdv⟩ := hCL R B hh₀ hR1 hK hD1 hballh hBh
    have hL : LeviLevelData ∅ ∅ J₁ R r B (↑(Finset.univ : Finset (AutomorphicRepresentationsGL.CP E)))ᶜ (tT A (avg (oO a1 hφ))) :=
      levelData_empty_average a3 hφJ a6 hφc hBφ hlip A _ ∅ fun v hv => absurd (Finset.mem_coe.2 (Finset.mem_univ v)) hv
    have hb : ∀ T, 0 < T → T1 * R ≤ T → ‖JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct A) φ)‖ ≤
        C' * c ^ ((n + 1) / 2) * Real.exp (C * R) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-T) := fun T hT h1 => by
      rw [reduction_empty_level_average d hχ a3 hJo hφJ a6 hφc hAc hAs hα₀ hT (J₁o := a1) (hφ := hφ)]
      refine hmain R B T c (fun _ => χ) _ k₀ ψ hR1 hB1 h1 hadm (fun v _ hv => ⟨hk v, hballk v, hBv v, fun m _ => ?_⟩) hψ (fun m _ => ?_) hL
      · show A v (AntidiagonalPermGL (n + 1) * m) = _
        rw [hAv v hv, hfix]
      · show A w₀ (AntidiagonalPermGL (n + 1) * m) = _
        rw [hAw]
        exact hdv m
    refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C' * c ^ ((n + 1) / 2) * Real.exp (C * R) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1)))
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (T1 * R)] with T h1 h2'
    exact hb T h1 h2'
  · have hN0 : (n + 1) / 2 = 0 := by omega
    have hE : IsEmpty (Fin ((n + 1) / 2)) := by rw [hN0]; exact Fin.isEmpty
    obtain ⟨Cb, Tb, hI⟩ := hIB deg1 h2 dual polygonSymmetryOfKernelSupport_holds (cpt deg1) E (n + 1) ∅ J₁ LevelDataPolygons.sym0 a1 a2
    obtain ⟨CL, hCL⟩ := hDJ (δ w₀) (w w₀) 1
    choose Cv hCv using fun v => h0 (δ v) (w v) ∅ LevelDataPolygons.sym0 1
    obtain ⟨a, hadef⟩ : ∃ a, a = 1 + |CL| + ∑ v, |Cv v| := ⟨_, rfl⟩
    have hsum0 : 0 ≤ ∑ v, |Cv v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have ha1 : 1 ≤ a := by rw [hadef]; linarith [abs_nonneg CL]
    have ha0 : 0 ≤ a := by linarith
    have haL : CL ≤ a := by rw [hadef]; linarith [le_abs_self CL]
    have haV : ∀ v, Cv v ≤ a := fun v => by
      have := Finset.single_le_sum (f := fun v => |Cv v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
      rw [hadef]
      linarith [le_abs_self (Cv v), abs_nonneg CL]
    obtain ⟨B, hBdef⟩ : ∃ B, B = 1 + ∑ v, |CnK 1 (k₀ v)| + |CnK 1 hh₀| + |Cφ| := ⟨_, rfl⟩
    have hBs0 : 0 ≤ ∑ v, |CnK 1 (k₀ v)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB1 : 1 ≤ B := by rw [hBdef]; linarith [abs_nonneg (CnK 1 hh₀), abs_nonneg Cφ]
    have hB0 : 0 ≤ B := by linarith
    have hBv : ∀ v, CnK 1 (k₀ v) ≤ B := fun v => by
      have := Finset.single_le_sum (f := fun v => |CnK 1 (k₀ v)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
      rw [hBdef]
      linarith [abs_nonneg (CnK 1 hh₀), abs_nonneg Cφ, le_abs_self (CnK 1 (k₀ v))]
    have hBh : CnK 1 hh₀ ≤ B := by
      rw [hBdef]
      linarith [abs_nonneg Cφ, le_abs_self (CnK 1 hh₀)]
    have hBφ : ∀ y, ‖φ y‖ ≤ B := fun y => by
      rw [hBdef]
      linarith [hCφ y, abs_nonneg (CnK 1 hh₀), le_abs_self Cφ]
    have hR0 : 0 ≤ R := by linarith
    obtain ⟨ψ, hψ, hdv⟩ := hCL R B hh₀ hR1 hK hD1 hballh hBh
    obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = a * R := ⟨_, rfl⟩
    obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = a * Real.exp (a * R) * B := ⟨_, rfl⟩
    have hRR : R ≤ R₁ := by rw [hR₁]; nlinarith
    have hone : 1 ≤ a * Real.exp (a * R) := by
      have := Real.one_le_exp (by positivity : 0 ≤ a * R)
      nlinarith
    have hBB : B ≤ B₁ := by rw [hB₁]; nlinarith
    have hψ' : IsLeviAdmissibleField ∅ ψ R₁ 1 B₁ := hψ.mono (by rw [hR₁]; exact mul_le_mul_of_nonneg_right haL hR0)
      (by rw [hB₁]; exact mul_le_mul_of_nonneg_right (LevelDataPolygons.C_exp_le haL ha0 hR0) hB0)
    have hL : LeviLevelData ∅ ∅ J₁ R₁ 1 B₁ {w₀}ᶜ (tT A (avg (oO a1 hφ))) :=
      levelData_empty_average a3 hφJ a6 hφc (fun y => (hBφ y).trans hBB) (fun y e => ⟨(hlip y e).1.trans hRR, (hlip y e).2.trans hRR⟩) A _ ∅ fun v hv => by
        rw [hAv v hv, hR₁, hB₁]
        exact chain_data (hCv v R B (k₀ v) hR1 (hk v) (hballk v) (hBv v)) (haV v) ha0 hR0 hB0
    choose αQ hαQ using fun i : ℕ => (fdx deg1 E (n + 1) ∅ (∅ ∪ {i, n + 1 - i}) hN1).2.2.2
    choose β hβm hβ using fun i : ℕ => hW E (n + 1) ∅ (∅ ∪ {i, n + 1 - i}) Finset.subset_union_left
    have hz : ∀ T, 0 < T → Tb * R₁ ≤ T → JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct A) φ) = 0 := fun T hT h1 => by
      rw [reduction_empty_level_average d hχ a3 hJo hφJ a6 hφc hAc hAs hα₀ hT (J₁o := a1) (hφ := hφ)]
      have := hI 1 R₁ B₁ w₀ ψ (tT A (avg (oO a1 hφ))) (fun _ => 1) T (μ0 d) α₀ αQ β (by linarith) le_rfl h1 (μ0_haar d) hψ' hL
        (fun m _ => by
          show A w₀ (AntidiagonalPermGL (n + 1) * m) = _
          rw [hAw]
          exact hdv m) contDiff_const (HasCompactSupport.of_compactSpace _) (fun m _ _ _ j hj => by simp at hj)
        (fun m _ i => (hE.false i).elim) hα₀ hαQ hβ
      rw [Finset.univ_eq_empty, Finset.sum_empty, neg_zero] at this
      rw [← this]
      refine LevelDataPolygons.EQ_g fun m _ => ?_
      simp [LevelDataPolygons.GP_eq_prod]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Tb * R₁)] with T h1 h2'
    exact (hz T h1 h2').symm
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange.MatrixLatticeDatum
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n)
theorem tf_prodI_sub_eq_tf_upG [DecidableEq (AutomorphicRepresentationsGL.CP E)] (a₁ a₂ : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ) (w₀ : AutomorphicRepresentationsGL.CP E) (c : GC (n + 1) → ℂ)
    (h : ∀ v, v ≠ w₀ → a₁ v = a₂ v) (hc : ∀ x, c x = a₁ w₀ x - a₂ w₀ x) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) (y : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) :
    TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a₁) φ y - TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a₂) φ y = TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct (upG a₁ w₀ c)) φ y := by
  rw [testFunction_prod_apply, testFunction_prod_apply, testFunction_prod_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
    ← Finset.mul_prod_erase Finset.univ (fun i => a₂ i (y.1.2 i)) (Finset.mem_univ w₀),
    ← Finset.mul_prod_erase Finset.univ (fun i => upG a₁ w₀ c i (y.1.2 i)) (Finset.mem_univ w₀)]
  have e2 : ∏ i ∈ Finset.univ.erase w₀, a₂ i (y.1.2 i) = ∏ i ∈ Finset.univ.erase w₀, a₁ i (y.1.2 i) :=
    Finset.prod_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]
  have e3 : ∏ i ∈ Finset.univ.erase w₀, upG a₁ w₀ c i (y.1.2 i) = ∏ i ∈ Finset.univ.erase w₀, a₁ i (y.1.2 i) :=
    Finset.prod_congr rfl fun i hi => by rw [upG, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e2, e3, upG, Function.update_self, hc]
  ring
end EmptyLevelBound
theorem truncatedIntegralHomotopy_of_unfolding (hIB : LeviIntegrationByPartsTsupport) (hU : LeviUnfolding) (hC : ConstantTermStep) (hW : MeasurableIwasawaPartExists) : TruncatedIntegralHomotopyEstimateCompact := by
  intro E _ _ n d h2 χ hχ hLL h0 hcmp hDJ hcard δ _ _ w k k' hh φ J hk hk' hhh hJo hJc hφJ hφc
  classical
  have := d.hS.lgA
  let kS : Finset (AutomorphicRepresentationsGL.CP E) → ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i) := fun S v => if v ∈ S then k' v else k v
  have hkS : ∀ S v, Chain (w v) (kS S v) := fun S v => by
    simp only [kS]
    split_ifs
    exacts [hk' v, hk v]
  have hφcont : Continuous φ := EmptyLevelBound.cont_of_right hJo fun j hj y => (hφJ j hj y).2
  have hAc : ∀ S, Continuous (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (kS S i)) φ) := fun S =>
    EmptyLevelBound.continuous_testFunction₂ d _ φ (fun v => EmptyLevelBound.continuous_fk (w v) (hkS S v).1.sm) hφcont
  have hAs : ∀ S, HasCompactSupport (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (kS S i)) φ) := fun S =>
    EmptyLevelBound.hasCompactSupport_testFunction d _ φ (fun v => EmptyLevelBound.hasCompactSupport_fk (w v) (hkS S v).1.cs) hφc
  have e0 : kS ∅ = k := by
    funext v
    simp [kS]
  have e1 : kS Finset.univ = k' := by
    funext v
    simp [kS]
  have hlin : ∀ v x, fk (w v) (dK (w v) 1 (hh v)) x = fk (w v) (k v) x - fk (w v) (k' v) x := fun v x => by
    simp only [fk]
    rw [← (hhh v).2.2 x, mul_sub, Matrix.trace_sub]
  have tel : ∀ S : Finset (AutomorphicRepresentationsGL.CP E), Tendsto (fun T => JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (k i)) φ) -
      JT d (FT h2 χ T) (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (kS S i)) φ)) atTop (𝓝 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [e0]
      simp
    | insert w₀ S hw ih =>
      have c3 : Continuous (fk (w w₀) (dK (w w₀) 1 (hh w₀))) := by
        have : fk (w w₀) (dK (w w₀) 1 (hh w₀)) = fun x => fk (w w₀) (k w₀) x - fk (w w₀) (k' w₀) x := funext (hlin w₀)
        rw [this]
        exact (EmptyLevelBound.continuous_fk _ (hk w₀).1.sm).sub (EmptyLevelBound.continuous_fk _ (hk' w₀).1.sm)
      have s3 : HasCompactSupport (fk (w w₀) (dK (w w₀) 1 (hh w₀))) := by
        have : fk (w w₀) (dK (w w₀) 1 (hh w₀)) = fun x => fk (w w₀) (k w₀) x - fk (w w₀) (k' w₀) x := funext (hlin w₀)
        rw [this]
        exact (EmptyLevelBound.hasCompactSupport_fk _ (hk w₀).1.cs).sub (EmptyLevelBound.hasCompactSupport_fk _ (hk' w₀).1.cs)
      have hs := EmptyLevelBound.stepA d (h2 := h2) hIB hU hC hW hχ hLL h0 hcmp hDJ hcard w hJo hφJ hφc w₀ (hkS S) (hhh w₀).1 (hhh w₀).2.1 c3 s3
      have hsum := ih.add hs
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      have hsub := EmptyLevelBound.JT_sub_JT d (EmptyLevelBound.isTruncationFunction_of_isCutoffProfile (h2 := h2) hχ hT) (hAc S) (hAc (insert w₀ S)) (hAs S) (hAs (insert w₀ S))
      have hfun : (fun y => TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (kS S i)) φ y - TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct fun (i : AutomorphicRepresentationsGL.CP E) => fk (w i) (kS (insert w₀ S) i)) φ y) =
          TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct (EmptyLevelBound.upG (fun (v : AutomorphicRepresentationsGL.CP E) => fk (w v) (kS S v)) w₀ (fk (w w₀) (dK (w w₀) 1 (hh w₀))))) φ := by
        funext y
        refine EmptyLevelBound.tf_prodI_sub_eq_tf_upG d _ _ w₀ _ (fun v hv => ?_) (fun x => ?_) φ y
        · simp only [kS, Finset.mem_insert, hv, false_or]
        · simp only [kS, Finset.mem_insert, true_or, if_true, if_neg hw]
          exact hlin w₀ x
      rw [← hfun, ← hsub]
      ring
  have := tel Finset.univ
  rwa [e1] at this
end C
end TwistedTraceFormula
end
end
