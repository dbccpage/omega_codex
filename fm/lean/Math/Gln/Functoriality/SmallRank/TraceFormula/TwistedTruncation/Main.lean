import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LevelData
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.TwistedDivergence
import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.Twist
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.OneParameterFlows
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.FiniteDifferences
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.HeightBound
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.IwasawaIntegration
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.BlockDegree
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Submodularity
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonDifferentiability
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.LeviDecomposition
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AbstractCountingBound
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.CountingBound
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.WeightedIntegral
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.ChainMapBound
import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.Bounds
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.BlockIwasawa
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace MirrorSums
variable {N : ℕ} {I : Finset ℕ}
theorem lt_iff {j : ℕ} (hj : j ∈ I) (hN : j < N) (a : Fin N) : (a : ℕ) < j ↔ bk I a < bk I (⟨j, hN⟩ : Fin N) := by
  constructor
  · intro h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨j, ?_, ?_⟩)
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
    · simp [hj]
    · simp only [Finset.mem_filter, not_and, not_le]
      intro _
      exact h
  · intro h
    by_contra c
    have := ComplexConstantTerm.blockIndex_mono I (show (⟨j, hN⟩ : Fin N) ≤ a from Fin.le_def.2 (by simpa using c))
    omega
theorem sum_lt (Z : Matrix (Fin N) (Fin N) ℂ) (c0 : ℕ) :
    (∑ a : Fin N, if bk I a < c0 then Z a a else 0) = ∑ c ∈ Finset.range c0, bTr I Z c := by
  simp only [bTr, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Finset.sum_ite_eq]
theorem sum_diag_eq_sum_bTr_card_sub (Z : Matrix (Fin N) (Fin N) ℂ) {c0 : ℕ} (h0 : c0 ≤ I.card) :
    (∑ a : Fin N, if I.card - bk I a < c0 then Z a a else 0) = ∑ c ∈ Finset.range c0, bTr I Z (I.card - c) := by
  simp only [bTr, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb := ArchimedeanBlockDecomposition.bk_le_card₂ I a
  by_cases h : I.card - bk I a < c0
  · rw [if_pos h, Finset.sum_eq_single (I.card - bk I a)]
    · rw [if_pos (by omega)]
    · intro c hc hne
      rw [if_neg]
      have := Finset.mem_range.1 hc
      omega
    · intro hc
      exact absurd (Finset.mem_range.2 h) hc
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [if_neg]
    have := Finset.mem_range.1 hc
    omega
theorem mirror (hI : IsThetaStableBreakSet N I) {j : ℕ} (hj : j ∈ I) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : IsHermitianBlockOrthogonal I Z) :
    (∑ a : Fin N, if (a : ℕ) < j then Z a a else 0) = ∑ a : Fin N, if ¬ (a : ℕ) < N - j then Z a a else 0 := by
  have hN : j < N := (hI.1 j hj).2
  have h0 : bk I (⟨j, hN⟩ : Fin N) ≤ I.card := ArchimedeanBlockDecomposition.bk_le_card₂ I _
  have e1 : (∑ a : Fin N, if (a : ℕ) < j then Z a a else 0) = ∑ a : Fin N, if bk I a < bk I (⟨j, hN⟩ : Fin N) then Z a a else 0 :=
    Finset.sum_congr rfl fun a _ => by simp only [lt_iff hj hN a]
  have e2 : (∑ a : Fin N, if ¬ (a : ℕ) < N - j then Z a a else 0) =
      ∑ a : Fin N, if I.card - bk I a < bk I (⟨j, hN⟩ : Fin N) then Z a a else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := lt_iff hj hN (Fin.rev a)
    rw [ArchimedeanBlockDecomposition.blockIndex_rev hI a, Fin.val_rev] at h1
    have h2 : (¬ (a : ℕ) < N - j) ↔ I.card - bk I a < bk I (⟨j, hN⟩ : Fin N) := by
      rw [← h1]
      have := a.2
      omega
    simp only [h2]
  rw [e1, e2, sum_lt, sum_diag_eq_sum_bTr_card_sub Z h0]
  refine Finset.sum_congr rfl fun c hc => hZ.2.2 c ?_
  have := Finset.mem_range.1 hc
  omega
theorem bTr_eq (Y : Matrix (Fin N) (Fin N) ℂ) (c : ℕ) : bTr I Y c = (LevelDataPolygons.BlockProjectionMatrix I c * Y).trace := by
  simp only [bTr, LevelDataPolygons.BlockProjectionMatrix, Matrix.trace, Matrix.diag, diagonal_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp
theorem bTr_conj {k ki Z : Matrix (Fin N) (Fin N) ℂ} (hk : inM I k) (h1 : ki * k = 1) (c : ℕ) :
    bTr I (k * Z * ki) c = bTr I Z c := by
  rw [bTr_eq, bTr_eq]
  have e : LevelDataPolygons.BlockProjectionMatrix I c * (k * Z * ki) = k * (LevelDataPolygons.BlockProjectionMatrix I c * Z * ki) := by
    rw [← mul_assoc, ← mul_assoc, (LevelDataPolygons.inLevi_iff_commute.1 hk c).eq]
    simp only [mul_assoc]
  rw [e, Matrix.trace_mul_comm, mul_assoc, h1, mul_one]
end MirrorSums
theorem leviLinearFormVanishes_holds : LeviLinearFormVanishes := by
  intro N I hI j hj Z hZ
  have hm := MirrorSums.mirror hI hj hZ
  have ht : Z.trace = (∑ a : Fin N, if (a : ℕ) < N - j then Z a a else 0) +
      ∑ a : Fin N, if ¬ (a : ℕ) < N - j then Z a a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : (a : ℕ) < N - j <;> simp [h]
  rw [lq, hm, ht]
  ring
theorem leviCompactPreservesHermitian_holds : LeviCompactPreservesHermitian := by
  intro N I k hk hkM Z hZ
  have hu : (k : Matrix (Fin N) (Fin N) ℂ)ᴴ * (k : Matrix (Fin N) (Fin N) ℂ) = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  have hi : ((k⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) = (k : Matrix (Fin N) (Fin N) ℂ)ᴴ :=
    Units.inv_eq_of_mul_eq_one_left hu
  have hiM : inM I ((k⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) := ComplexConstantTerm.inv_mem_blockLevi hkM
  have h1 : ((k⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) * (k : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [hi, hu]
  refine ⟨?_, LevelDataPolygons.inLevi_mul (LevelDataPolygons.inLevi_mul hkM hZ.2.1) hiM, fun c hc => ?_⟩
  · rw [hi, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hZ.1, mul_assoc]
  · rw [MirrorSums.bTr_conj hkM h1, MirrorSums.bTr_conj hkM h1]
    exact hZ.2.2 c hc
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
open FundamentalDomainFolding
theorem leviKernel_rank_zero {E : Type} [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E 0)] (I : Finset ℕ) (h : AdelicGeneralLinear E 0 → ℂ) (x : AdelicGeneralLinear E 0) : leviTwistedKernel I h x = 0 := by
  have : Subsingleton (AdelicGeneralLinear E 0) := by
    have : ∀ (R : Type) [CommRing R], Subsingleton (GL (Fin 0) R) := fun R _ => ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    infer_instance
  rw [leviKernel_eq_tsum]
  have e : (fun p : ↥(RationalLevi E (N := 0) I) × ℤ => h (yy x p)) = fun _ => h 1 := funext fun p => congrArg h (Subsingleton.elim _ _)
  rw [e, tsum_const, Nat.card_eq_zero_of_infinite]
  simp
theorem leviIntegrationByPartsTsupport_holds : LeviIntegrationByPartsTsupport := by
  intro h1 h2 hd hf hc E _ _ _ N _ _ I J hI hJo hJc
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    refine ⟨0, 0, fun r R B w ψ t G T μ α αQ β _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    have : IsEmpty (Fin (0 / 2)) := ⟨fun i => by have := i.2; simp at this⟩
    simp [LevelIntegral, leviKernel_rank_zero]
  obtain ⟨C₀, hC0, hRD⟩ := levelDataSplitAwayFromPlace_holds E N I J hN hI hJo
  have dfl : ∀ j : Fin (finrank ℝ (PS N I)), ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : AutomorphicRepresentationsGL.GA E (Fin N)) (w : AutomorphicRepresentationsGL.CP E) (W : Submodule E (Fin N → E)) (s : ℝ),
      |deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL (LeviHermitianBasisMatrix I j) s)) W - deg x W| ≤ c * |s| * finrank E W := fun j => deg_flow (Pp_Yp j).1
  choose cj cj0 hcj using dfl
  obtain ⟨c, hcdef⟩ : ∃ c, c = ∑ j, cj j := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hcdef ▸ Finset.sum_nonneg fun j _ => cj0 j
  have cle : ∀ j, cj j ≤ c := fun j => hcdef ▸ Finset.single_le_sum (f := cj) (fun j _ => cj0 j) (Finset.mem_univ j)
  refine ⟨0, 4 * C₀ * N + 24 * c * N + 1, ?_⟩
  intro r R B w ψ t G T μ α αQ β hR1 hr1 hT hμ hF hL hdiv hG hGc H1 H2 hα hαQ hβ
  obtain ⟨Cr, hr, sp1, sp2⟩ := hRD r R B w t hR1 hL
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have cn := mul_nonneg c0 (Nat.cast_nonneg (α := ℝ) N)
  have hg : CutoffAssumptions h2 I G T (C₀ * R) c E := ⟨fun m hm a b => H1 m hm (subset_tsupport _ a) b, by positivity, c0, by nlinarith⟩
  have hcl : ∀ j (x : AdelicGeneralLinear E N) (s : ℝ), Cl x (x * complexPlaceFlow w (LeviHermitianBasisMatrix I j) s) (c * |s|) := fun j x s W => by
    refine (hcj j x w W s).trans ?_
    have : cj j * |s| ≤ c * |s| := mul_le_mul_of_nonneg_right (cle j) (abs_nonneg s)
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ u ∈ tsupport G, ∀ i, |u i| ≤ A := by
    obtain ⟨A, hA⟩ := hGc.isCompact.isBounded.exists_norm_le
    exact ⟨A, fun u hu i => (norm_le_pi_norm u i).trans (hA u hu)⟩
  obtain ⟨C, cC, hC⟩ := cpt_M (E := E) h1 h2 hd hf hc hI hN A (C₀ * R) (by positivity)
  have cm : IsCompact (Subtype.val ⁻¹' C : Set (AdelicLeviType E N I)) :=
    (isClosed_adelicLevi (E := E) (N := N) (I := I)).isClosedEmbedding_subtypeVal.isCompact_preimage cC
  have hsat : ∀ m : AdelicLeviType E N I, IsInKernelSupport I w (rs t w) R m.1 → (∀ i, |halfPolygonVector h2 m.1 i| ≤ A) → standardFlagPolygonIndicator h2 I m.1 = 1 → ∃ γ ∈ LeviLatticeSubgroup E N I, γ * m ∈ (Subtype.val ⁻¹' C : Set (AdelicLeviType E N I)) := by
    rintro m ⟨p, a, b⟩ hq hs
    obtain ⟨g, gm, hin⟩ := hC m.1 m.2 p.1.1 p.2 (hr.lp _ (twistedConjugate_mem hI m.2 p) a b) hq hs
    exact ⟨⟨g, gam_le gm⟩, gm, hin⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = 4 * c * N := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hbdef]; positivity
  have hs : ∀ j, IsSmoothAlongLevi (N := N) ∅ (fA ψ (LeviHermitianBasisMatrix I j)) := fun j => hF.sm _
  have bsf : ∀ j, IsSupportedInLeviBall I R (fA ψ (LeviHermitianBasisMatrix I j)) := fun j => BS_fA_of_fldM hF _
  have hu : ∀ j (s : ℝ), μ.map (· * (⟨complexPlaceFlow w (LeviHermitianBasisMatrix I j) s, aF_mem_MA w (Pp_Yp j).2.1 s⟩ : AdelicLeviType E N I)) = μ :=
    fun j s => unip E N I μ w (LeviHermitianBasisMatrix I j) s _ hI hμ (Pp_Yp j).1 (Pp_Yp j).2.1
  have hα' : Wt (LeviLatticeSubgroup E N I) α := hα
  have := hμ
  have fi := fun j => flow_int (Y := LeviHermitianBasisLie I j) hg hr hI h1 hd hf hN hG hGc H2 (Pp_Yp j).1 (Pp_Yp j).2.1 (hcl j) (hs j) (bsf j) hα' (hu j) cm hA hsat
  rw [← hbdef] at fi
  have mK : ∀ j, Measurable fun m : AdelicLeviType E N I => Kf I w (rs t w) (fA ψ (LeviHermitianBasisMatrix I j)) m.1 := fun j =>
    (Kf_cont hr hI h1 hN (bsf j) (isSmoothAlongLevi_continuous (hs j))).measurable
  have mHi : ∀ i, Measurable fun m : AdelicLeviType E N I => IndexedDerivativeTerm h2 I G w (rs t w) ψ b i m.1 := fun i => by
    unfold IndexedDerivativeTerm
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ (mK j)
    exact Complex.measurable_ofReal.comp ((meas_Hij h1 h2 hI hG w _ b i).comp measurable_subtype_coe)
  have iv : ∀ i, ∀ γ ∈ LeviLatticeSubgroup E N I, ∀ m : AdelicLeviType E N I, IndexedDerivativeTerm h2 I G w (rs t w) ψ b i (γ * m).1 = IndexedDerivativeTerm h2 I G w (rs t w) ψ b i m.1 := fun i γ hγ m => by
    have hγ' : γ.1 ∈ RationalLeviTwoPowerGroup E (N := N) I := hγ
    exact Hi_gam h1 h2 hI G w _ ψ b i hγ' m.1
  obtain ⟨Dm, hDm⟩ := (hGc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hG.continuous_fderiv (by simp))
  have hKb : ∀ j, ∃ c' : ℝ, 0 ≤ c' ∧ ∀ m ∈ C, m ∈ AdelicLevi₂ E (N := N) I → ‖Kf I w (rs t w) (fA ψ (LeviHermitianBasisMatrix I j)) m‖ ≤ c' := fun j =>
    Kf_bd hr hI h1 hN (bsf j) (isSmoothAlongLevi_continuous (hs j)) cC
  choose cK cK0 hcK using hKb
  have iHi : ∀ i, Integrable (fun m : AdelicLeviType E N I => (α m : ℂ) * IndexedDerivativeTerm h2 I G w (rs t w) ψ b i m.1) μ := fun i => by
    refine int_inv hα' cm.measurableSet cm.measure_lt_top.ne (mHi i) (iv i) (b := ∑ j, Dm * b * cK j) (fun m hm => ?_) fun m h => ?_
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have a1 : |fderiv ℝ G (halfPolygonVector h2 m.1) (Pi.single i 1)| ≤ Dm := by
        have := (fderiv ℝ G (halfPolygonVector h2 m.1)).le_opNorm (Pi.single i 1)
        have e : ‖(Pi.single i 1 : Fin (N / 2) → ℝ)‖ = 1 := by simp [Pi.norm_single]
        rw [e, mul_one] at this
        exact this.trans (hDm _)
      have a2 : |standardFlagPolygonIndicator h2 I m.1| ≤ 1 := by
        rcases standardIndicator_eq_zero_or_one₂ h2 I m.1 with e | e <;> simp [e]
      have Dm0 : 0 ≤ Dm := (abs_nonneg _).trans a1
      have a3 : |Hij h2 I G w (LeviHermitianBasisMatrix I j) b i m.1| ≤ Dm * b := by
        unfold Hij
        rw [abs_mul, abs_mul]
        calc _ ≤ (Dm * 1) * b := mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) Dm0) (abs_Bq_le b0 i _) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      exact mul_le_mul a3 (hcK j _ hm m.2) (norm_nonneg _) (by positivity)
    · obtain ⟨a, a2, a3⟩ := Hi_sup hI hF m.2 h
      have q : halfPolygonVector h2 m.1 ∈ tsupport G := support_fderiv_subset ℝ (fun e => a2 (by simp [e]))
      exact hsat m a (hA _ q) a3
  subst hbdef
  have dec : ∀ m : AdelicLeviType E N I, ((α m * (G (halfPolygonVector h2 m.1) * standardFlagPolygonIndicator h2 I m.1) : ℝ) : ℂ) * leviTwistedKernel I t.fn m.1 =
      (∑ j, (α m : ℂ) * Dfl h2 I G w (rs t w) (LeviHermitianBasisLie I j) (4 * c * N) (fA ψ (LeviHermitianBasisMatrix I j)) m.1) -
        ∑ i, (α m : ℂ) * IndexedDerivativeTerm h2 I G w (rs t w) ψ (4 * c * N) i m.1 := fun m => by
    have k1 : leviTwistedKernel I t.fn m.1 = Kf I w (rs t w) (t.fi w) m.1 := by
      unfold Kf
      congr 1
      funext y
      exact sp2 y
    have k2 := kernel_of_divergence hr hI h1 hN hF (tf := t.fi w) (fun y hy => hdiv y hy) m.2
    have k3 := Dfl_sum (I := I) h2 G w (rs t w) ψ (4 * c * N) m.1
    rw [← Finset.mul_sum, ← Finset.mul_sum, k3, k1, k2]
    unfold gg
    push_cast
    ring
  have ia : Integrable (fun m : AdelicLeviType E N I => ∑ j, (α m : ℂ) * Dfl h2 I G w (rs t w) (LeviHermitianBasisLie I j) (4 * c * N) (fA ψ (LeviHermitianBasisMatrix I j)) m.1) μ :=
    integrable_finsetSum _ fun j _ => (fi j).1
  have ib : Integrable (fun m : AdelicLeviType E N I => ∑ i, (α m : ℂ) * IndexedDerivativeTerm h2 I G w (rs t w) ψ (4 * c * N) i m.1) μ :=
    integrable_finsetSum _ fun i _ => iHi i
  have step : ∀ i : Fin (N / 2), ∫ m : AdelicLeviType E N I, (α m : ℂ) * IndexedDerivativeTerm h2 I G w (rs t w) ψ (4 * c * N) i m.1 ∂μ =
      if (i : ℕ) + 1 ∈ I then 0 else
      LevelIntegral I μ (αQ (i + 1)) (fun m => fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) * standardFlagPolygonIndicator h2 (I ∪ {(i : ℕ) + 1, N - (i + 1)}) m)
        (t.upd w fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1)) := fun i => by
    by_cases hi : (i : ℕ) + 1 ∈ I
    · rw [if_pos hi]
      have z : ∀ m : AdelicLeviType E N I, IndexedDerivativeTerm h2 I G w (rs t w) ψ (4 * c * N) i m.1 = 0 := fun m =>
        Hi_zero hg hr hI h1 hd hf H2 hF hcl leviLinearFormVanishes_holds leviCompactPreservesHermitian_holds hi (hβ _) m.2
      simp [z]
    rw [if_neg hi]
    obtain ⟨I', hI'd⟩ : ∃ I', I' = I ∪ {(i : ℕ) + 1, N - ((i : ℕ) + 1)} := ⟨_, rfl⟩
    have hi2 := i.2
    have hj' : ∀ j ∈ I', 1 ≤ j ∧ j < N := fun j hj => by
      rw [hI'd] at hj
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | rfl | rfl
      · exact hI.1 j h
      · omega
      · omega
    have hsub : ({(i : ℕ) + 1, N - ((i : ℕ) + 1)} : Finset ℕ) ⊆ I' := by rw [hI'd]; exact Finset.subset_union_right
    have hIs : I ⊆ I' := by rw [hI'd]; exact Finset.subset_union_left
    have hαQ' := hαQ ((i : ℕ) + 1)
    rw [← hI'd] at hαQ'
    have hβ' := hβ ((i : ℕ) + 1)
    rw [← hI'd] at hβ'
    let βf : AdelicLeviType E N I → ℝ := fun m => αQ ((i : ℕ) + 1) m * standardFlagPolygonIndicator h2 I' m.1
    have mβ : Measurable βf := hαQ'.1.mul ((measurable_standardIndicator h1 h2 fun j h => (hj' j h).2.le).comp measurable_subtype_coe)
    have nn : ∀ m, 0 ≤ βf m := fun m => mul_nonneg (hαQ'.2.1 m) (by rcases standardIndicator_eq_zero_or_one₂ h2 I' m.1 with e | e <;> simp [e])
    have hsum : ∀ m : AdelicLeviType E N I, IndexedDerivativeTerm h2 I G w (rs t w) ψ (4 * c * N) i m.1 ≠ 0 → HasSum (fun γ : LeviLatticeSubgroup E N I => βf (γ.1 * m)) 1 := fun m h => by
      obtain ⟨a, a2, a3⟩ := Hi_sup hI hF m.2 h
      have q : halfPolygonVector h2 m.1 ∈ tsupport G := support_fderiv_subset ℝ (fun e => a2 (by simp [e]))
      refine LevelDataPolygons.flag_sum h1 h2 hIs hj' hαQ' m (standardIndicator_eq_one_iff.1 a3) fun j hj => ?_
      obtain ⟨g1, g2⟩ := gaps_pos hg hr hI h1 hd hf H2 m.2 a a2
      rw [hI'd] at hj
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h' | rfl | rfl
      · have s := H1 m.1 m.2 q a3 j h'
        have bg := sup_big hr hI h1 hd hf hg.R0 m.2 a (hI.1 j h').1 (hI.1 j h').2 s
        have t' := hg.hT
        nlinarith
      · exact g1
      · exact g2
    have u := integral_weight_mul_eq hα' mβ nn (mHi i) (iv i) hsum (iHi i)
    rw [← u.2]
    unfold LevelIntegral
    rw [← hI'd]
    refine integral_congr_ae (.of_forall fun m => ?_)
    have k1 : leviTwistedKernel I (t.upd w fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1) m.1) =
        Kf I w (rs t w) (fun y => lq ((i : ℕ) + 1) (ψ y)) (β ((i : ℕ) + 1) m.1) := by
      unfold Kf
      congr 1
      funext y
      exact sp1 _ y
    show ((βf m : ℝ) : ℂ) * _ = _
    beta_reduce
    rw [k1]
    rcases standardIndicator_eq_zero_or_one₂ h2 I' m.1 with s0 | s1
    · simp [βf, s0]
    by_cases d : fderiv ℝ G (halfPolygonVector h2 m.1) (Pi.single i 1) = 0
    · simp [IndexedDerivativeTerm, Hij, d]
    have st : standardFlagPolygonIndicator h2 I m.1 = 1 := standardIndicator_eq_one_iff.2 fun j hj => standardIndicator_eq_one_iff.1 s1 j (hIs hj)
    have kl := ker_lq hg hr hI h1 hd hf hN H2 hF hcl leviCompactPreservesHermitian_holds hsub hβ' m.2 d s1
    rw [← kl]
    simp only [IndexedDerivativeTerm, Hij, st, βf, s1, mul_one, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  show ∫ m : AdelicLeviType E N I, ((α m * (G (halfPolygonVector h2 m.1) * standardFlagPolygonIndicator h2 I m.1) : ℝ) : ℂ) * leviTwistedKernel I t.fn m.1 ∂μ = _
  rw [integral_congr_ae (.of_forall dec), integral_sub ia ib, integral_finsetSum _ fun j _ => (fi j).1,
    integral_finsetSum _ fun i _ => iHi i]
  simp only [(fi _).2, Finset.sum_const_zero, zero_sub, step]
end C
end TwistedTraceFormula
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace OrbitDerivatives
open UnitaryBaseChange RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem der_orb (Z : (SymmetricComplexGL N).g) (c d : ℝ) (ψ : GC N → ℂ) (g : GC N) (σ : ℝ) :
    deriv (fun σ : ℝ => ψ (g * (SymmetricComplexGL N).ex Z (c * σ + d))) σ =
      c • UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z ψ (g * (SymmetricComplexGL N).ex Z (c * σ + d)) := by
  have h2 : ∀ τ : ℝ, deriv (fun τ : ℝ => ψ (g * (SymmetricComplexGL N).ex Z τ)) τ = UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z ψ (g * (SymmetricComplexGL N).ex Z τ) := fun τ => by
    have h := deriv_comp_const_add (f := fun τ : ℝ => ψ (g * (SymmetricComplexGL N).ex Z τ)) τ 0
    rw [add_zero] at h
    rw [← h, UnitaryBaseChange.rightLieDerivative₂]
    congr 1
    funext t
    have e : (SymmetricComplexGL N).ex Z (τ + t) = (SymmetricComplexGL N).ex Z τ * (SymmetricComplexGL N).ex Z t := (SymmetricComplexGL N).toLG.ex_add Z τ t
    rw [e, mul_assoc]
  have h1 := deriv_comp_mul_left c (fun τ : ℝ => ψ (g * (SymmetricComplexGL N).ex Z (τ + d))) σ
  have h3 := deriv_comp_add_const (f := fun τ : ℝ => ψ (g * (SymmetricComplexGL N).ex Z τ)) d (c * σ)
  show deriv ((fun τ : ℝ => ψ (g * (SymmetricComplexGL N).ex Z (τ + d))) <| c * ·) σ = _
  rw [h1, h3, h2]
theorem iteratedDeriv_along_exp (Z : (SymmetricComplexGL N).g) (c d : ℝ) (φ : GC N → ℂ) (g : GC N) (k : ℕ) :
    iteratedDeriv k (fun σ : ℝ => φ (g * (SymmetricComplexGL N).ex Z (c * σ + d))) =
      fun σ => c ^ k • iteratedRightDeriv (List.replicate k Z) φ (g * (SymmetricComplexGL N).ex Z (c * σ + d)) := by
  induction k with
  | zero => funext σ; simp [iteratedRightDeriv]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext σ
    have e := deriv_const_smul_field (𝕜 := ℝ) (c ^ k) (fun σ : ℝ => iteratedRightDeriv (List.replicate k Z) φ (g * (SymmetricComplexGL N).ex Z (c * σ + d))) (x := σ)
    refine e.trans ?_
    rw [der_orb, List.replicate_succ, smul_smul, pow_succ]
    rfl
theorem exp_sq {Y : Matrix (Fin N) (Fin N) ℂ} (h : Y * Y = 0) (t : ℝ) : NormedSpace.exp (t • Y) = 1 + t • Y := by
  have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Y)
  have z : ∀ n ∉ Finset.range 2, ((n.factorial : ℝ)⁻¹ • (t • Y) ^ n) = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hn; omega⟩
    have : (t • Y) ^ (m + 2) = 0 := by
      rw [pow_add, pow_two, smul_mul_smul_comm, h, smul_zero, mul_zero]
    rw [this, smul_zero]
  have := s.unique (hasSum_sum_of_ne_finset_zero z)
  refine this.trans ?_
  simp [Finset.sum_range_succ]
theorem ex_sq {Z : (SymmetricComplexGL N).g} (h : Z.1 * Z.1 = 0) (t : ℝ) : ((SymmetricComplexGL N).ex Z t).val = 1 + t • Z.1 := by
  rw [ComplexConstantTerm.ex_val, exp_sq h]
theorem sV_add_smul_single (x : RelativeUnipotentIndex N I I' → ℂ) (p : RelativeUnipotentIndex N I I') (s : ℂ) :
    sV I I' (x + s • Pi.single p 1) = sV I I' x + s • Matrix.single p.1.1 p.1.2 (1 : ℂ) := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  ext i j
  by_cases q : bk I i = bk I j ∧ bk I' i < bk I' j
  · by_cases e : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := e
      simp [sV, q.1, q.2]
    · have : (⟨(i, j), q⟩ : RelativeUnipotentIndex N I I') ≠ ⟨(a, b), hp⟩ := fun h => e (by simpa [Prod.ext_iff] using congrArg Subtype.val h)
      have e' : ¬ (a = i ∧ b = j) := fun h => e ⟨h.1.symm, h.2.symm⟩
      simp [sV, q.1, q.2, this, e']
  · have e' : ¬ (a = i ∧ b = j) := fun h => q (by obtain ⟨rfl, rfl⟩ := h; exact hp)
    simp only [sV, of_apply, dif_neg q, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, if_neg e']
    simp
def MulScaledSingle (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) (u : ℂ) : Matrix (Fin N) (Fin N) ℂ := M * (u • Matrix.single a b (1 : ℂ))
theorem mulScaledSingle_apply (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) (u : ℂ) (i j : Fin N) :
    MulScaledSingle M a b u i j = if j = b then M i a * u else 0 := by
  simp only [MulScaledSingle, Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases e : j = b
  · simp [e]
  · simp [e, Ne.symm e]
theorem Yl_mul_self_eq_zero {M : Matrix (Fin N) (Fin N) ℂ} {a b : Fin N} {u : ℂ} (h : M b a = 0) : MulScaledSingle M a b u * MulScaledSingle M a b u = 0 := by
  ext i j
  simp only [Matrix.mul_apply, mulScaledSingle_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e : k = b
  · subst e; simp [h]
  · simp [e]
end OrbitDerivatives
end C
end TwistedTraceFormula
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace OrbitDerivatives
open UnitaryBaseChange RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem mat_bd {P Q : Matrix (Fin N) (Fin N) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hP : ∀ a b, ‖P a b‖ ≤ s)
    (hQ : ∀ a b, ‖Q a b‖ ≤ t) (a b : Fin N) : ‖(P * Q) a b‖ ≤ N * (s * t) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun c => ‖P a c * Q c b‖) (s * t) (fun c _ => by
    rw [norm_mul]; exact mul_le_mul (hP _ _) (hQ _ _) (norm_nonneg _) hs)
  simpa using this
theorem ball_y {y : GC N} {R : ℝ} (hy : inM I' y.val) (x : RelativeUnipotentIndex N I I' → ℂ) (h : memExpEntryBall R (y * unipotentOfCoordinates I I' x)) :
    (∀ a b, ‖y.val a b‖ ≤ Real.exp R) ∧ ∀ a b, ‖(y⁻¹ : GC N).val a b‖ ≤ Real.exp R := by
  constructor
  · intro a b
    by_cases e : bk I' a = bk I' b
    · have := mul_blk (I := I) (y := y.val) hy (unipotentOfCoordinates_mem x) e
      rw [← this]
      exact (h a b).1
    · rw [hy a b e, norm_zero]; positivity
  · intro a b
    by_cases e : bk I' a = bk I' b
    · have := blk_mul (I := I) (y := (y⁻¹ : GC N).val) (FundamentalDomainFolding.blockDiagonal_inv₂ hy) (inv_mem (unipotentOfCoordinates_mem x)) e
      rw [← this]
      have h2 := (h a b).2
      rwa [_root_.mul_inv_rev] at h2
    · rw [FundamentalDomainFolding.blockDiagonal_inv₂ hy a b e, norm_zero]; positivity
theorem ball_n {y : GC N} {R : ℝ} (hy : inM I' y.val) (x : RelativeUnipotentIndex N I I' → ℂ) (h : memExpEntryBall R (y * unipotentOfCoordinates I I' x)) :
    (∀ a b, ‖(unipotentOfCoordinates I I' x).val a b‖ ≤ N * (Real.exp R * Real.exp R)) ∧
      ∀ a b, ‖((unipotentOfCoordinates I I' x)⁻¹ : GC N).val a b‖ ≤ N * (Real.exp R * Real.exp R) := by
  obtain ⟨h1, h2⟩ := ball_y hy x h
  constructor
  · intro a b
    have e : (unipotentOfCoordinates I I' x).val = (y⁻¹ : GC N).val * (y * unipotentOfCoordinates I I' x).val := by
      rw [← Units.val_mul, inv_mul_cancel_left]
    rw [e]
    exact mat_bd (Real.exp_pos R).le h2 (fun a b => (h a b).1) a b
  · intro a b
    have e : ((unipotentOfCoordinates I I' x)⁻¹ : GC N).val = ((y * unipotentOfCoordinates I I' x)⁻¹ : GC N).val * y.val := by
      rw [← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    rw [e]
    exact mat_bd (Real.exp_pos R).le (fun a b => (h a b).2) h1 a b
theorem nb {R : ℝ} (hR : 1 ≤ R) : (N : ℝ) * (Real.exp R * Real.exp R) ≤ Real.exp ((N + 2) * R) := by
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N : ℝ) ≤ Real.exp (N * R) := by
    have := Real.add_one_le_exp ((N : ℝ) * R)
    nlinarith
  calc (N : ℝ) * (Real.exp R * Real.exp R) ≤ Real.exp (N * R) * (Real.exp R * Real.exp R) := by gcongr
    _ = Real.exp ((N + 2) * R) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
theorem inLevi_mul_unipotentOfCoordinates (hI : I ⊆ I') {y : GC N} (hy : inM I' y.val) (x : RelativeUnipotentIndex N I I' → ℂ) : inM I (y * unipotentOfCoordinates I I' x).val := by
  rw [Units.val_mul]
  exact LevelDataPolygons.inLevi_mul (LevelDataPolygons.inLevi_mono hI hy) (blkM_of_mem_NS (unipotentOfCoordinates_mem x))
theorem line_bd (hI : I ⊆ I') {r : ℕ} {R B : ℝ} {φ : GC N → ℂ} {y : GC N} (hR : 1 ≤ R) (hb : HasBoundedLeviDerivs I r φ B)
    (hs : ∀ z : GC N, inM I (z : Matrix (Fin N) (Fin N) ℂ) → φ z ≠ 0 → memExpEntryBall R z) (hy : inM I' y.val)
    (x : RelativeUnipotentIndex N I I' → ℂ) (p : RelativeUnipotentIndex N I I') (u : ℂ) (hu : ‖u‖ = 1) (σ₁ : ℝ)
    (h1 : φ (y * unipotentOfCoordinates I I' (x + ((σ₁ : ℂ) * u) • Pi.single p 1)) ≠ 0) (σ : ℝ) :
    ‖iteratedDeriv r (fun σ : ℝ => φ (y * unipotentOfCoordinates I I' (x + ((σ : ℂ) * u) • Pi.single p 1))) σ‖ ≤
      Real.exp ((N + 2) * R) ^ r * B := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  set p : RelativeUnipotentIndex N I I' := ⟨(a, b), hp⟩ with hpd
  set x₁ := x + ((σ₁ : ℂ) * u) • Pi.single p (1 : ℂ) with hx₁
  set c := Real.exp ((N + 2) * R) with hc
  have c0 : 0 < c := Real.exp_pos _
  have hz := hs _ (inLevi_mul_unipotentOfCoordinates hI hy x₁) h1
  have hi := (ball_n hy x₁ hz).2
  set n := unipotentOfCoordinates I I' x₁ with hn
  set M := (n⁻¹ : GC N).val with hM
  have hab : a ≠ b := fun e => by subst e; exact lt_irrefl _ hp.2
  have hMs : sA I I' (M - 1) := inv_mem (unipotentOfCoordinates_mem x₁)
  have hM0 : M b a = 0 := by
    by_contra q
    have := (hMs b a (by simpa [Matrix.sub_apply, Matrix.one_apply_ne hab.symm] using q)).2
    have h2 : bk I' a < bk I' b := hp.2
    omega
  have hMI : inM I M := blkM_of_mem_NS (inv_mem (unipotentOfCoordinates_mem x₁))
  have hY2 := Yl_mul_self_eq_zero (u := u) hM0
  let Z : (SymmetricComplexGL N).g := ⟨c⁻¹ • MulScaledSingle M a b u, Submodule.mem_top⟩
  have hZ1 : Z.1 = c⁻¹ • MulScaledSingle M a b u := rfl
  have hZ2 : Z.1 * Z.1 = 0 := by rw [hZ1, smul_mul_smul_comm, hY2, smul_zero]
  have hZe : ∀ i j, ‖Z.1 i j‖ ≤ 1 := fun i j => by
    rw [hZ1, Matrix.smul_apply, mulScaledSingle_apply, norm_smul, norm_inv, Real.norm_of_nonneg c0.le]
    split_ifs
    · rw [norm_mul, hu, mul_one, inv_mul_le_iff₀ c0, mul_one]
      exact (hi i a).trans (nb hR)
    · simp
  have hZM : inM I Z.1 := fun i j e => by
    rw [hZ1, Matrix.smul_apply, mulScaledSingle_apply]
    split_ifs with q
    · subst q
      rw [hMI i a (fun e' => e (e'.trans hp.1)), zero_mul, smul_zero]
    · simp
  have key : ∀ σ : ℝ, unipotentOfCoordinates I I' (x + ((σ : ℂ) * u) • Pi.single p 1) = n * (SymmetricComplexGL N).ex Z (c * σ + -(c * σ₁)) := fun σ => by
    apply Units.ext
    have nM : n.val * M = 1 := by rw [hM, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have nv : n.val = 1 + (sV I I' x + ((σ₁ : ℂ) * u) • Matrix.single a b (1 : ℂ)) := by
      rw [hn, unipotentOfCoordinates_val, hx₁, sV_add_smul_single]
    have t : (c * σ + -(c * σ₁)) • Z.1 = (σ - σ₁) • MulScaledSingle M a b u := by
      rw [hZ1, smul_smul]; congr 1; field_simp; ring
    rw [Units.val_mul, ex_sq hZ2, t, mul_add, mul_one, mul_smul_comm, MulScaledSingle, ← mul_assoc, nM, one_mul, unipotentOfCoordinates_val, sV_add_smul_single, nv]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have e : (fun σ : ℝ => φ (y * unipotentOfCoordinates I I' (x + ((σ : ℂ) * u) • Pi.single p 1))) =
      fun σ => φ ((y * n) * (SymmetricComplexGL N).ex Z (c * σ + -(c * σ₁))) := by
    funext σ
    rw [key, mul_assoc]
  rw [e, iteratedDeriv_along_exp, norm_smul, norm_pow, Real.norm_of_nonneg c0.le]
  refine mul_le_mul_of_nonneg_left (hb _ (by simp) (fun W hW => ?_) _ ?_) (by positivity)
  · rw [List.eq_of_mem_replicate hW]; exact ⟨hZM, hZe⟩
  · rw [Units.val_mul]
    exact LevelDataPolygons.inLevi_mul (inLevi_mul_unipotentOfCoordinates hI hy x₁) (LevelDataPolygons.inLevi_exp hZM _)
theorem contDiff_along_unipotent_line (hI : I ⊆ I') {φ : GC N → ℂ} {y : GC N} (hsm : IsSmoothAlongLevi I φ) (hy : inM I' y.val)
    (x : RelativeUnipotentIndex N I I' → ℂ) (p : RelativeUnipotentIndex N I I') (u : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun σ : ℝ => φ (y * unipotentOfCoordinates I I' (x + ((σ : ℂ) * u) • Pi.single p 1))) := by
  refine contDiff_iff_contDiffAt.2 fun σ₀ => ?_
  obtain ⟨F, hF, ev⟩ := hsm _ (inLevi_mul_unipotentOfCoordinates hI hy (x + ((σ₀ : ℂ) * u) • Pi.single p 1))
  have cγ : Continuous fun σ : ℝ => y * unipotentOfCoordinates I I' (x + ((σ : ℂ) * u) • Pi.single p 1) := by
    refine continuous_const.mul (continuous_unipotentOfCoordinates.comp ?_)
    exact continuous_const.add (((Complex.continuous_ofReal.mul continuous_const)).smul continuous_const)
  have ev' := cγ.continuousAt.eventually ev
  set P : Matrix (Fin N) (Fin N) ℂ := y.val * (1 + sV I I' x) with hP
  set Q : Matrix (Fin N) (Fin N) ℂ := y.val * (u • Matrix.single p.1.1 p.1.2 (1 : ℂ)) with hQ
  have val : ∀ σ : ℝ, (y * unipotentOfCoordinates I I' (x + ((σ : ℂ) * u) • Pi.single p 1)).val = P + σ • Q := fun σ => by
    rw [Units.val_mul, unipotentOfCoordinates_val, sV_add_smul_single, hP, hQ, ← mul_smul_comm, ← mul_add]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have cd : ContDiff ℝ (⊤ : ℕ∞) fun σ : ℝ => F (P + σ • Q) :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  refine cd.contDiffAt.congr_of_eventuallyEq (ev'.mono fun σ h => ?_)
  have := h (inLevi_mul_unipotentOfCoordinates hI hy _)
  show φ _ = F (P + σ • Q)
  rw [this, val]
end OrbitDerivatives
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem complexLocalFunctionBound_holds : ComplexLocalFunctionBound N I I' := fun hI => ⟨N + 2, fun r R B φ y hR hB hsm hb hs hy => by
  have c0 := Real.exp_pos (((N : ℝ) + 2) * R)
  have hcont : Continuous fun x : RelativeUnipotentIndex N I I' → ℂ => φ (y * unipotentOfCoordinates I I' x) := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨F, hF, ev⟩ := hsm _ (OrbitDerivatives.inLevi_mul_unipotentOfCoordinates hI hy x)
    have cγ : Continuous fun x : RelativeUnipotentIndex N I I' → ℂ => y * unipotentOfCoordinates I I' x := continuous_const.mul continuous_unipotentOfCoordinates
    have ev' := cγ.continuousAt.eventually ev
    have cF : Continuous fun x : RelativeUnipotentIndex N I I' → ℂ => F (y * unipotentOfCoordinates I I' x).val :=
      hF.continuous.comp (Units.continuous_val.comp cγ)
    exact cF.continuousAt.congr (ev'.mono fun x' h => (h (OrbitDerivatives.inLevi_mul_unipotentOfCoordinates hI hy x')).symm)
  refine ⟨hcont, fun x => ?_, fun x h => ?_, fun x p u hu => ⟨OrbitDerivatives.contDiff_along_unipotent_line hI hsm hy x p u, fun σ => ?_⟩⟩
  · exact hb [] (by simp) (by simp) _ (OrbitDerivatives.inLevi_mul_unipotentOfCoordinates hI hy x)
  · have hz := hs _ (OrbitDerivatives.inLevi_mul_unipotentOfCoordinates hI hy x) h
    have hn := (OrbitDerivatives.ball_n hy x hz).1
    refine (pi_norm_le_iff_of_nonneg c0.le).2 fun q => ?_
    have hab : q.1.1 ≠ q.1.2 := fun e => by
      have := q.2.2
      rw [e] at this
      exact lt_irrefl _ this
    have e : (unipotentOfCoordinates I I' x).val q.1.1 q.1.2 = x q := by
      rw [unipotentOfCoordinates_val, Matrix.add_apply, Matrix.one_apply_ne hab, zero_add]
      exact congrFun (unipotentCoords_coordMatrix x) q
    rw [← e]
    exact (hn _ _).trans (OrbitDerivatives.nb hR)
  · by_cases hv : ∃ σ₁ : ℝ, φ (y * unipotentOfCoordinates I I' (x + ((σ₁ : ℂ) * u) • Pi.single p 1)) ≠ 0
    · obtain ⟨σ₁, h1⟩ := hv
      exact OrbitDerivatives.line_bd hI hR hb hs hy x p u hu σ₁ h1 σ
    · push Not at hv
      have e : (fun σ : ℝ => φ (y * unipotentOfCoordinates I I' (x + ((σ : ℂ) * u) • Pi.single p 1))) = fun _ => 0 := funext hv
      rw [e, iteratedDeriv_fun_const_zero, norm_zero]
      positivity⟩
end AdelicUnipotentCoordinates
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
theorem poissonEstimate_of_unimodularModulus (unipotentUnimodularModulus_holds : UnipotentUnimodularModulus) : PoissonEstimate₂ := fun h1 h2 _ E _ _ _ N _ _ I I' i J st hJ _ ν hν =>
  AdelicUnipotentCoordinates.poisson_estimate_of_levelData E N I I' i J (AdelicUnipotentCoordinates.fid E _) AdelicUnipotentCoordinates.complexLocalFunctionBound_holds (AdelicUnipotentCoordinates.fin E N I I') AdelicUnipotentCoordinates.hgt AdelicUnipotentCoordinates.haar AdelicUnipotentCoordinates.rat AdelicUnipotentCoordinates.ids AdelicUnipotentCoordinates.mod unipotentUnimodularModulus_holds h1 h2 st hJ ν hν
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
namespace BlockIndexCounting
open Ct
variable {N : ℕ}
theorem blockIndex_mono₂ (I : Finset ℕ) {a b : Fin N} (h : a ≤ b) : bk I a ≤ bk I b := by
  unfold bk
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans (Fin.le_def.1 h)⟩
theorem low_card (S : Finset (Fin N)) (h : ∀ a b, a ≤ b → b ∈ S → a ∈ S) (a : Fin N) : (a : ℕ) < S.card ↔ a ∈ S := by
  constructor
  · intro ha
    by_contra hn
    have h1 : S ⊆ Finset.Iio a := fun b hb => Finset.mem_Iio.2 (by
      by_contra hc
      exact hn (h a b (not_lt.1 hc) hb))
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iio] at h2
    omega
  · intro ha
    have h1 : Finset.Iic a ⊆ S := fun b hb => h b a (Finset.mem_Iic.1 hb) ha
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iic] at h2
    omega
theorem lt_sJ_iff_bk_lt (I : Finset ℕ) (c : ℕ) (a : Fin N) : (a : ℕ) < sJ N I c ↔ bk I a < c := by
  have h := low_card (Finset.univ.filter fun a : Fin N => bk I a < c) (fun a b hab hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (blockIndex_mono₂ I hab).trans_lt hb) a
  simpa [sJ] using h
theorem blockStart_le (I : Finset ℕ) (c : ℕ) : sJ N I c ≤ N := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun a : Fin N => bk I a < c)
  simpa [sJ] using h
theorem blockStart_eq_zero_or_mem (I : Finset ℕ) (c : ℕ) : sJ N I c = 0 ∨ sJ N I c ∈ insert N I := by
  by_cases h0 : sJ N I c = 0
  · exact Or.inl h0
  by_cases hN : sJ N I c = N
  · exact Or.inr (by rw [hN]; exact Finset.mem_insert_self _ _)
  refine Or.inr (Finset.mem_insert_of_mem ?_)
  by_contra hn
  have hl := blockStart_le (N := N) I c
  have ha := lt_sJ_iff_bk_lt I c (⟨sJ N I c, by omega⟩ : Fin N)
  have hb := lt_sJ_iff_bk_lt I c (⟨sJ N I c - 1, by omega⟩ : Fin N)
  have e : bk I (⟨sJ N I c, by omega⟩ : Fin N) = bk I (⟨sJ N I c - 1, by omega⟩ : Fin N) := by
    unfold bk
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    have : i ≠ sJ N I c := fun e => hn (e ▸ hi)
    simp only
    omega
  simp only [lt_self_iff_false, false_iff] at ha
  have hb' := hb.1 (by simp only; omega)
  rw [← e] at hb'
  exact ha hb'
theorem bk_insert_dim (I : Finset ℕ) (a : Fin N) : bk (insert N I) a = bk I a := by
  unfold bk
  rw [Finset.filter_insert, if_neg (not_le.2 a.2)]
theorem cutB_insert_dim {R : Type} [CommRing R] (I : Finset ℕ) (p : ℕ) (x : Matrix (Fin N) (Fin N) R) :
    singleBlockCut (insert N I) p x = singleBlockCut I p x := by
  ext a b
  simp only [singleBlockCut, bk_insert_dim, Matrix.of_apply]
theorem det_empty {R : Type} [CommRing R] (I : Finset ℕ) (g : Matrix (Fin N) (Fin N) R) {p : ℕ} (h : ∀ a : Fin N, bk I a ≠ p) :
    (singleBlockCut I p g).det = 1 := by
  have : singleBlockCut I p g = 1 := by
    ext a b
    simp [singleBlockCut, h a, Matrix.one_apply]
  rw [this, det_one]
theorem prod_le {R : Type} [CommRing R] (I : Finset ℕ) (g : Matrix (Fin N) (Fin N) R) {c K : ℕ} (hc : c ≤ K)
    (h : ∀ a : Fin N, bk I a < c ↔ bk I a < K) :
    ∏ p ∈ Finset.range c, (singleBlockCut I p g).det = ∏ p ∈ Finset.range K, (singleBlockCut I p g).det := by
  refine Finset.prod_subset (fun x hx => Finset.mem_range.2 ((Finset.mem_range.1 hx).trans_le hc)) fun p hp hq => ?_
  refine det_empty I g fun a ha => hq (Finset.mem_range.2 ?_)
  rw [← ha]
  exact (h a).2 (ha ▸ Finset.mem_range.1 hp)
theorem prod_blk {R : Type} [CommRing R] (I : Finset ℕ) (g : Matrix (Fin N) (Fin N) R) {c K : ℕ}
    (h : ∀ a : Fin N, bk I a < c ↔ bk I a < K) :
    ∏ p ∈ Finset.range c, (singleBlockCut I p g).det = ∏ p ∈ Finset.range K, (singleBlockCut I p g).det := by
  rcases le_total c K with hc | hc
  · exact prod_le I g hc h
  · exact (prod_le I g hc fun a => (h a).symm).symm
variable {E : Type} [Field E] [NumberField E]
theorem blockDiagonal_adelicMatrix {I : Finset ℕ} {m : AdelicGeneralLinear E N} (h : HoldsAtAllPlaces (fun x => isBlockDiagonalFor I x) m) : isBlockDiagonalFor I (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m) := by
  intro a b hab
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_
  · rw [map_zero]; exact h.1 w a b hab
  · rw [map_zero]; exact h.2.1 w a b hab
  · exact h.2.2 a b hab
theorem standardBlockDegree_of_mem_levi (I' : Finset ℕ) (hS : ∀ i ∈ I', i < N) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') (c : ℕ) :
    ∃ s : AutomorphicRepresentationsGL.IdeleGroup₃ E, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele s = ∏ p ∈ Finset.range c, (singleBlockCut I' p (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m)).det ∧
      StandardBlockDegree I' c m = Real.log (AutomorphicRepresentationsGL.abI s) := by
  have h' := FundamentalDomainFolding.mem_adelicLevi.1 hm
  have hJ : HoldsAtAllPlaces (fun x => isBlockDiagonalFor (insert N I') x) m :=
    ⟨fun w a b h => h'.1 w a b (by rwa [bk_insert_dim, bk_insert_dim] at h), fun w a b h => h'.2.1 w a b (by rwa [bk_insert_dim, bk_insert_dim] at h),
      fun a b h => h'.2.2 a b (by rwa [bk_insert_dim, bk_insert_dim] at h)⟩
  have hle : ∀ j ∈ insert N I', j ≤ N := fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | h
    · exact le_rfl
    · exact (hS j h).le
  rcases blockStart_eq_zero_or_mem (N := N) I' c with h0 | hj
  · refine ⟨1, ?_, ?_⟩
    · rw [map_one, prod_blk (K := 0) I' _ (fun a => ?_), Finset.prod_range_zero]
      have := lt_sJ_iff_bk_lt I' c a
      rw [h0] at this
      simpa using this.symm
    · have : standardFlagSubspace E N 0 = ⊥ := by simp [standardFlagSubspace]
      rw [StandardBlockDegree, h0, this, SubmodularDegree.deg_bot, AutomorphicRepresentationsGL.ideleNorm_one₂, Real.log_one]
  · obtain ⟨s, hs, hd⟩ := standardSubspaceDegree_holds E N (insert N I') hle m (FundamentalDomainFolding.mem_adelicLevi.2 hJ) _ hj
    refine ⟨s, ?_, hd⟩
    rw [hs, upperLeftBlockProduct_holds _ N _ _ (blockDiagonal_adelicMatrix hJ) _ hj]
    simp only [cutB_insert_dim]
    refine (prod_blk I' _ fun a => ?_).symm
    rw [← bk_insert_dim I' a, ← cut_iff hj a, bk_insert_dim, lt_sJ_iff_bk_lt]
end BlockIndexCounting
namespace Ct
open BlockIndexCounting
theorem modulusEqInvIdeleNormDet_holds : ModulusEqInvIdeleNormDet := by
  intro E _ _ N I I' hS hII hN m hm t ht
  have hEc := fun c => standardBlockDegree_of_mem_levi I' (fun i hi => (hS.1 i hi).2) hm c
  have hp : ∀ p, ∃ τ : AutomorphicRepresentationsGL.IdeleGroup₃ E, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele τ = (singleBlockCut I' p (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m)).det ∧ BlockLogNormDet I' p m = Real.log (AutomorphicRepresentationsGL.abI τ) := by
    intro p
    obtain ⟨s, hs1, hs2⟩ := hEc p
    obtain ⟨s', hs1', hs2'⟩ := hEc (p + 1)
    refine ⟨s' * s⁻¹, ?_, ?_⟩
    · rw [map_mul, hs1', Finset.prod_range_succ, ← hs1, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
    · rw [BlockLogNormDet, hs2, hs2', AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne', AutomorphicRepresentationsGL.ideleNorm_inv, Real.log_inv]
      ring
  choose τ h1 h2 using hp
  let g : GL (Fin N) _ := ⟨LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m⁻¹, by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩
  have hd : (TM I I' (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m⁻¹) (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m)).det * ∏ r ∈ nestedBlockPairs N I I', (singleBlockCut I' r.1 (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m)).det ^ nB N I' r.2 =
      ∏ r ∈ nestedBlockPairs N I I', (singleBlockCut I' r.2 (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ m)).det ^ nB N I' r.1 := unipotentConjDet_holds _ N I I' hII g (blockDiagonal_adelicMatrix (FundamentalDomainFolding.mem_adelicLevi.1 hm))
  have e : t * ∏ r ∈ nestedBlockPairs N I I', τ r.1 ^ nB N I' r.2 = ∏ r ∈ nestedBlockPairs N I I', τ r.2 ^ nB N I' r.1 := by
    apply LocalHarmonicAnalysis.FlathNumberField.injective_vI
    simp only [map_mul, map_prod, map_pow, h1, ht]
    exact hd
  let ab : AutomorphicRepresentationsGL.IdeleGroup₃ E →* ℝ := ⟨⟨AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.ideleNorm_one₂⟩, AutomorphicRepresentationsGL.ideleNorm_mul₃⟩
  have e2 := congrArg ab e
  simp only [map_mul, map_prod, map_pow] at e2
  have e3 : AutomorphicRepresentationsGL.abI t * ∏ r ∈ nestedBlockPairs N I I', AutomorphicRepresentationsGL.abI (τ r.1) ^ nB N I' r.2 = ∏ r ∈ nestedBlockPairs N I I', AutomorphicRepresentationsGL.abI (τ r.2) ^ nB N I' r.1 := e2
  have hq : ∀ r : ℕ × ℕ, Real.exp ((nB N I' r.2 : ℝ) * Real.log (AutomorphicRepresentationsGL.abI (τ r.1)) - (nB N I' r.1 : ℝ) * Real.log (AutomorphicRepresentationsGL.abI (τ r.2))) =
      AutomorphicRepresentationsGL.abI (τ r.1) ^ nB N I' r.2 / AutomorphicRepresentationsGL.abI (τ r.2) ^ nB N I' r.1 := by
    intro r
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ _), Real.exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ _)]
  have hA : (∏ r ∈ nestedBlockPairs N I I', AutomorphicRepresentationsGL.abI (τ r.1) ^ nB N I' r.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne'
  have ht0 := (AutomorphicRepresentationsGL.ideleNorm_pos₂ t).ne'
  rw [dF]
  simp only [h2]
  rw [Real.exp_sum]
  simp only [hq]
  rw [Finset.prod_div_distrib, ← e3]
  field_simp
end Ct
end C
end TwistedTraceFormula
end
end
section
namespace TwistedTraceFormula
namespace C
theorem iwasawaIntegrationFormula_holds : IwasawaIntegrationFormula := Ct.iwasawaIntegrationFormula_holds
theorem unipotentUnimodularModulus_holds : UnipotentUnimodularModulus := Ct.unipotentUnimodularModulus_of_degree Ct.modulusEqInvIdeleNormDet_holds Ct.dbound
end C
end TwistedTraceFormula
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.FlagDegreeComparison
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms TwistedTraceFormula.C.AntidiagonalForm TwistedTraceFormula.C.WeightedUnfolding
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def Sh {F : Type} [Field F] (t s : ℕ) (A : Matrix (Fin N) (Fin N) F) : Prop :=
  (∀ a c : Fin N, c ≤ a → (A - 1) a c = 0) ∧ ∀ a c : Fin N, t ≤ (a : ℕ) → (c : ℕ) < s → (A - 1) a c = 0

theorem exists_P {F : Type} [Field F] (φ : K →+* F) {k t s : ℕ} (ht : t ≤ k) (hN : t ≤ N)
    (b : Fin k → Fin N → K) (hb : ∀ j : Fin k, (j : ℕ) < t → ∀ a : Fin N, b j a = if (a : ℕ) = j then 1 else 0)
    (hs : ∀ (j : Fin k) (a : Fin N), s ≤ (a : ℕ) → b j a = 0)
    {A : Matrix (Fin N) (Fin N) F} (hA : Sh t s A) :
    ∃ P : Matrix (Fin k) (Fin k) F, P.det = 1 ∧ A * (columnMatrix₄ b).map φ = (columnMatrix₄ b).map φ * P := by
  classical
  set B := (columnMatrix₄ b).map φ with hB
  set Y := (A - 1) * B with hY
  have hBe : ∀ a j, B a j = φ (b j a) := fun a j => rfl
  have h1 : ∀ (j : Fin k) (a : Fin N), t ≤ (a : ℕ) → Y a j = 0 := fun j a ha => by
    rw [hY, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : (c : ℕ) < s
    · rw [hA.2 a c ha hc, zero_mul]
    · rw [hBe, hs j c (by omega), map_zero, mul_zero]
  have h2 : ∀ j : Fin k, (j : ℕ) < t → ∀ a : Fin N, (j : ℕ) ≤ (a : ℕ) → Y a j = 0 := fun j hj a ha => by
    rw [hY, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : (c : ℕ) = j
    · rw [hA.1 a c (by rw [Fin.le_def]; omega), zero_mul]
    · rw [hBe, hb j hj c, if_neg hc, map_zero, mul_zero]
  let Q : Matrix (Fin k) (Fin k) F := Matrix.of fun j' j => if h : (j' : ℕ) < t then Y ⟨j', by omega⟩ j else 0
  refine ⟨1 + Q, ?_, ?_⟩
  · have tri : (1 + Q).BlockTriangular id := by
      intro a c hc
      have hc' : (c : ℕ) < a := hc
      have n : a ≠ c := fun e => by subst e; exact lt_irrefl _ hc'
      simp only [Matrix.add_apply, Matrix.one_apply_ne n, zero_add, Q, Matrix.of_apply]
      split_ifs with h
      · by_cases hct : (c : ℕ) < t
        · exact h2 c hct _ hc'.le
        · omega
      · rfl
    rw [Matrix.det_of_isUpperTriangular tri]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Q, Matrix.of_apply]
    split_ifs with h
    · rw [h2 j h _ le_rfl, add_zero]
    · simp
  · have e : A * B = B + Y := by rw [hY, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e, Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext a j
    rw [Matrix.mul_apply]
    by_cases ha : t ≤ (a : ℕ)
    · rw [h1 j a ha]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : (c : ℕ) < t
      · rw [hBe, hb c hc a, if_neg (by omega), map_zero, zero_mul]
      · simp [Q, hc]
    · have hat : (a : ℕ) < t := by omega
      rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin k)]
      · simp only [Q, Matrix.of_apply, hBe]
        rw [hb ⟨a, by omega⟩ hat a, if_pos rfl, map_one, one_mul, dif_pos hat]
      · intro c _ hc
        by_cases hct : (c : ℕ) < t
        · rw [hBe, hb c hct a, if_neg (fun e => hc (Fin.ext e.symm)), map_zero, zero_mul]
        · simp [Q, hct]
      · simp

theorem basisDegree_mul_of_det_eq_one (n x : AutomorphicRepresentationsGL.GA K (Fin N)) {k : ℕ} (b : Matrix (Fin N) (Fin k) K)
    (hr : ∀ w, ∃ P : Matrix (Fin k) (Fin k) ℝ, P.det = 1 ∧ ((n.1.1 w)⁻¹).val * b.map (AutomorphicRepresentationsGL.reE w) = b.map (AutomorphicRepresentationsGL.reE w) * P)
    (hc : ∀ w, ∃ P : Matrix (Fin k) (Fin k) ℂ, P.det = 1 ∧ ((n.1.2 w)⁻¹).val * b.map (AutomorphicRepresentationsGL.coE w) = b.map (AutomorphicRepresentationsGL.coE w) * P)
    (hf : ∀ v : Pl K, ∃ P : Matrix (Fin k) (Fin k) (Fv K v), P.det = 1 ∧
      ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) n.2)⁻¹).val * b.map (toV v) = b.map (toV v) * P) :
    degB (n * x) b = degB x b := by
  have eR : ∀ w, nuR w ((n * x).1.1 w) b = nuR w (x.1.1 w) b := fun w => by
    obtain ⟨P, d, e⟩ := hr w
    rw [nuR_eq_gramDet, nuR_eq_gramDet, show (n * x).1.1 w = n.1.1 w * x.1.1 w from rfl, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_assoc, e, ← Matrix.mul_assoc, gramDet_mul_right, d]
    simp
  have eC : ∀ w, nuC w ((n * x).1.2 w) b = nuC w (x.1.2 w) b := fun w => by
    obtain ⟨P, d, e⟩ := hc w
    rw [nuC_eq_gramDet, nuC_eq_gramDet, show (n * x).1.2 w = n.1.2 w * x.1.2 w from rfl, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_assoc, e, ← Matrix.mul_assoc, gramDet_mul_right, d]
    simp
  have eF : ∀ v : Pl K, nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (n * x).2) b = nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) b := fun v => by
    obtain ⟨P, d, e⟩ := hf v
    rw [show (n * x).2 = n.2 * x.2 from rfl, map_mul, nuF_eq_maxMinorNorm, nuF_eq_maxMinorNorm, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_assoc, e, ← Matrix.mul_assoc, maxMinorNorm_mul_right, d]
    simp
  unfold degB
  simp only [eR, eC, eF]

theorem exists_b {t : ℕ} (hN : t ≤ N) {U : Submodule K (Fin N → K)} (hU : standardFlagSubspace K N t ≤ U) :
    ∃ (k : ℕ) (b : Fin k → Fin N → K), LinearIndependent K b ∧ Submodule.span K (Set.range b) = U ∧ t ≤ k ∧
      ∀ j : Fin k, (j : ℕ) < t → ∀ a : Fin N, b j a = if (a : ℕ) = j then 1 else 0 := by
  classical
  let e : Fin t → Fin N → K := fun j => Pi.single (Fin.castLE hN j) 1
  have he : LinearIndependent K e := by
    have := (Pi.basisFun K (Fin N)).linearIndependent.comp (Fin.castLE hN) (Fin.castLE_injective hN)
    convert this using 1
    funext j
    simp [e]
  have hs : Submodule.span K (Set.range e) = standardFlagSubspace K N t := by
    unfold standardFlagSubspace
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.castLE hN j, j.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (standardFlagSubspace K N t)
  set C := C₀ ⊓ U with hC
  have hsup : standardFlagSubspace K N t ⊔ C = U := by
    rw [hC, ← sup_inf_assoc_of_le _ hU, hC₀.sup_eq_top, top_inf_eq]
  have hdis : Disjoint (standardFlagSubspace K N t) C := hC₀.disjoint.mono_right inf_le_left
  let c : Fin (finrank K C) → Fin N → K := fun j => (Module.finBasis K C j : C)
  have hc : LinearIndependent K c := (Module.finBasis K C).linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  have hcs : Submodule.span K (Set.range c) = C := by
    have := congrArg (Submodule.map C.subtype) (Module.finBasis K C).span_eq
    rw [Submodule.map_span, ← Set.range_comp] at this
    have h' : Submodule.span K (Set.range (Subtype.val ∘ (Module.finBasis K C))) = C := by simpa using this
    exact h'
  have hli := (he.sum_type hc (by rw [hs, hcs]; exact hdis)).comp _ (finSumFinEquiv (m := t) (n := finrank K C)).symm.injective
  refine ⟨t + finrank K C, _, hli, ?_, by omega, fun j hj a => ?_⟩
  · rw [(finSumFinEquiv (m := t) (n := finrank K C)).symm.surjective.range_comp, Set.Sum.elim_range,
      Submodule.span_union, hs, hcs, hsup]
  · have : finSumFinEquiv.symm j = Sum.inl (⟨j, hj⟩ : Fin t) := by
      rw [Equiv.symm_apply_eq]; ext; simp
    simp only [Function.comp, this, Sum.elim_inl, e, Pi.single_apply]
    congr 1
    simp [Fin.ext_iff]
end TwistedTraceFormula.C.FlagDegreeComparison
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.FlagDegreeComparison
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms TwistedTraceFormula.C.AntidiagonalForm TwistedTraceFormula.C.WeightedUnfolding TwistedTraceFormula.C.FundamentalDomainFolding
variable {N : ℕ}

def Ent {R : Type} [Ring R] (i : ℕ) (A : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ a c : Fin N, (A - 1) a c ≠ 0 → (a : ℕ) < c ∧ (((a : ℕ) < i ∧ i ≤ (c : ℕ)) ∨ ((a : ℕ) < N - i ∧ N - i ≤ (c : ℕ)))

theorem ent_of {R : Type} [Ring R] {I I' : Finset ℕ} {i : ℕ} (hst : Step N I I' i) {A : Matrix (Fin N) (Fin N) R}
    (hn : isBlockUnipotentFor I' A) (hm : isBlockDiagonalFor I A) : Ent i A := by
  intro a c h
  have ne : a ≠ c := fun e => by
    subst e
    apply h
    rw [Matrix.sub_apply, hn.2 a a rfl, if_pos rfl, Matrix.one_apply_eq, sub_self]
  have hAc : A a c ≠ 0 := fun z => h (by rw [Matrix.sub_apply, z, Matrix.one_apply_ne ne, sub_self])
  have e1 : bk I a = bk I c := by_contra fun e => hAc (hm a c e)
  have e2 : ¬ bk I' c < bk I' a := fun e => hAc (hn.1 a c e)
  have e3 : bk I' a ≠ bk I' c := fun e => hAc (by rw [hn.2 a c e, if_neg ne])
  have lt : a < c := by
    by_contra hlt
    have := blockIndex_le_of_le (I := I') c a (not_lt.1 hlt)
    omega
  have ex : ∃ j ∈ I', (a : ℕ) < j ∧ j ≤ (c : ℕ) := by
    by_contra hc
    push Not at hc
    exact e3 ((bk_eq_iff_of_le lt.le).2 fun j hj h1 h2 => absurd h2 (not_le.2 (hc j hj h1)))
  obtain ⟨j, hj, h1, h2⟩ := ex
  have hjI : j ∉ I := fun hj' => (bk_eq_iff_of_le lt.le).1 e1 j hj' h1 h2
  rw [hst.eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
  refine ⟨lt, ?_⟩
  rcases hj with hj | rfl | rfl
  · exact absurd hj hjI
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

theorem ent_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) {i : ℕ} {A : Matrix (Fin N) (Fin N) R} (h : Ent i A) :
    Ent i (A.map f) := fun a c hne => h a c fun z => hne (by
  have : (A.map f - 1) a c = f ((A - 1) a c) := by
    simp [Matrix.sub_apply, Matrix.one_apply, apply_ite f]
  rw [this, z, map_zero])

theorem sh_of {F : Type} [Field F] {i t s : ℕ} {A : Matrix (Fin N) (Fin N) F} (h : Ent i A)
    (hts : ∀ a c : ℕ, t ≤ a → c < s → a < c → (a < i ∧ i ≤ c ∨ a < N - i ∧ N - i ≤ c) → False) : Sh t s A := by
  refine ⟨fun a c hca => by_contra fun z => ?_, fun a c ha hc => by_contra fun z => ?_⟩
  · have := (h a c z).1
    rw [Fin.le_def] at hca
    omega
  · exact hts a c ha hc (h a c z).1 (h a c z).2

variable {E : Type} [Field E] [NumberField E]

theorem ent_all {I I' : Finset ℕ} {i : ℕ} (hst : Step N I I' i) {n : AdelicGeneralLinear E N} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) :
    (∀ w, Ent i ((n.1.1 w)⁻¹).val) ∧ (∀ w, Ent i ((n.1.2 w)⁻¹).val) ∧
      ∀ v : Pl E, Ent i ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) n.2)⁻¹).val := by
  have hi := inv_mem hn
  have a := mem_adelicUnipotentRadical₂.1 hi.1
  have b := mem_adelicLevi.1 hi.2
  refine ⟨fun w => ent_of hst (a.1 w) (b.1 w), fun w => ent_of hst (a.2.1 w) (b.2.1 w), fun v => ?_⟩
  rw [← map_inv]
  exact ent_map (AutomorphicRepresentationsGL.ev v) (ent_of hst a.2.2 b.2.2)

theorem deg_mul (h1 : DegreeInvariance) (n x : AdelicGeneralLinear E N) {U : Submodule E (Fin N → E)} {t s : ℕ} (hN : t ≤ N)
    (hU : standardFlagSubspace E N t ≤ U) (hU' : ∀ v ∈ U, ∀ a : Fin N, s ≤ (a : ℕ) → v a = 0)
    (hR : ∀ w, Sh t s ((n.1.1 w)⁻¹).val) (hC : ∀ w, Sh t s ((n.1.2 w)⁻¹).val)
    (hF : ∀ v : Pl E, Sh t s ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) n.2)⁻¹).val) : deg (n * x) U = deg x U := by
  obtain ⟨k, b, li, sp, tk, hb⟩ := exists_b hN hU
  rw [← (h1 E N (n * x)).1 U k b li sp, ← (h1 E N x).1 U k b li sp]
  have hs : ∀ (j : Fin k) (a : Fin N), s ≤ (a : ℕ) → b j a = 0 := fun j a h =>
    hU' _ (sp ▸ Submodule.subset_span ⟨j, rfl⟩) a h
  exact basisDegree_mul_of_det_eq_one n x _ (fun w => exists_P _ tk hN b hb hs (hR w)) (fun w => exists_P _ tk hN b hb hs (hC w))
    (fun v => exists_P _ tk hN b hb hs (hF v))

theorem std_mono {a b : ℕ} (h : a ≤ b) : standardFlagSubspace E N a ≤ standardFlagSubspace E N b := fun v hv =>
  mem_std'.2 fun c hc => mem_std'.1 hv c (h.trans hc)

theorem deg_N (h1 : DegreeInvariance) {I I' : Finset ℕ} {i : ℕ} (hst : Step N I I' i) {n : AdelicGeneralLinear E N}
    (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (x : AdelicGeneralLinear E N) {U : Submodule E (Fin N → E)}
    (hU : Cmp (standardFlagSubspace E N i) (standardFlagSubspace E N (N - i)) U) : deg (n * x) U = deg x U := by
  obtain ⟨eR, eC, eF⟩ := ent_all hst hn
  have i2 := hst.i2
  rcases hU with h | ⟨h, h'⟩ | h
  · have hts : ∀ a c : ℕ, 0 ≤ a → c < i → a < c → (a < i ∧ i ≤ c ∨ a < N - i ∧ N - i ≤ c) → False := by
      intro a c _ _ _ _; omega
    refine deg_mul h1 n x (t := 0) (s := i) (by omega) ?_ (fun v hv a ha => mem_std'.1 (h hv) a ha)
      (fun w => sh_of (eR w) hts) (fun w => sh_of (eC w) hts) (fun v => sh_of (eF v) hts)
    intro v hv
    have : v = 0 := funext fun a => mem_std'.1 hv a (Nat.zero_le _)
    rw [this]; exact U.zero_mem
  · have hts : ∀ a c : ℕ, i ≤ a → c < N - i → a < c → (a < i ∧ i ≤ c ∨ a < N - i ∧ N - i ≤ c) → False := by
      intro a c _ _ _ _; omega
    exact deg_mul h1 n x (t := i) (s := N - i) (by omega) h (fun v hv a ha => mem_std'.1 (h' hv) a ha)
      (fun w => sh_of (eR w) hts) (fun w => sh_of (eC w) hts) (fun v => sh_of (eF v) hts)
  · have hts : ∀ a c : ℕ, N - i ≤ a → c < N → a < c → (a < i ∧ i ≤ c ∨ a < N - i ∧ N - i ≤ c) → False := by
      intro a c _ _ _ _; omega
    exact deg_mul h1 n x (t := N - i) (s := N) (by omega) h (fun v hv a ha => absurd a.2 (by omega))
      (fun w => sh_of (eR w) hts) (fun w => sh_of (eC w) hts) (fun v => sh_of (eF v) hts)

theorem standardIndicator_eq_one_iff_deg_eq (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (m : AdelicGeneralLinear E N) :
    standardFlagPolygonIndicator h2 I m = 1 ↔ ∀ j ∈ I, deg m (standardFlagSubspace E N j) = (adelicDegreeFunction h2 m).p j := by
  unfold standardFlagPolygonIndicator
  split_ifs with h
  · simpa using h
  · simpa using h

theorem cmp_std {i j : ℕ} (hi : 2 * i ≤ N) : Cmp (standardFlagSubspace E N i) (standardFlagSubspace E N (N - i)) (standardFlagSubspace E N j) := by
  by_cases a : j ≤ i
  · exact Or.inl (std_mono a)
  by_cases b : j ≤ N - i
  · exact Or.inr (Or.inl ⟨std_mono (by omega), std_mono b⟩)
  · exact Or.inr (Or.inr (std_mono (by omega)))

theorem mem_I' {I I' : Finset ℕ} {i : ℕ} (hst : Step N I I' i) : i ∈ I' ∧ N - i ∈ I' := by
  rw [hst.eq]; simp

theorem I'_lt {I I' : Finset ℕ} {i : ℕ} (hst : Step N I I' i) {j : ℕ} (hj : j ∈ I') : j ≤ N := by
  have a := hst.sym.1
  have b := hst.i2
  rw [hst.eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with hj | rfl | rfl
  · exact (a j hj).2.le
  · omega
  · omega

theorem transfer (h2 : DegreeSupermodularNorthcott) {I I' : Finset ℕ} {i : ℕ} (hst : Step N I I' i) (x y : AdelicGeneralLinear E N)
    (ag : ∀ U, Cmp (standardFlagSubspace E N i) (standardFlagSubspace E N (N - i)) U → deg y U = deg x U) (hs : standardFlagPolygonIndicator h2 I' x = 1) :
    standardFlagPolygonIndicator h2 I' y = 1 ∧ ∀ k ≤ N, (adelicDegreeFunction h2 y).p k = (adelicDegreeFunction h2 x).p k := by
  have hs' := (standardIndicator_eq_one_iff_deg_eq h2 I' x).1 hs
  have i2 := hst.i2
  have hW : standardFlagSubspace E N i ≤ standardFlagSubspace E N (N - i) := std_mono (by omega)
  have e : ∀ k ≤ N, (adelicDegreeFunction h2 y).p k = (adelicDegreeFunction h2 x).p k := fun k hk =>
    p_eq_of_agree (adelicDegreeFunction h2 x) (adelicDegreeFunction h2 y) hW ag
      (by rw [Cl.rk_std (by omega)]; exact hs' i (mem_I' hst).1)
      (by rw [Cl.rk_std (by omega)]; exact hs' _ (mem_I' hst).2) (by simpa using hk)
  refine ⟨(standardIndicator_eq_one_iff_deg_eq h2 I' y).2 fun j hj => ?_, e⟩
  rw [ag _ (cmp_std i2), e j (I'_lt hst hj)]
  exact hs' j hj

theorem both (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {I I' : Finset ℕ} {i : ℕ} (hst : Step N I I' i) {n : AdelicGeneralLinear E N}
    (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (m : AdelicGeneralLinear E N) (hs : standardFlagPolygonIndicator h2 I' (n * m) = 1 ∨ standardFlagPolygonIndicator h2 I' m = 1) :
    standardFlagPolygonIndicator h2 I' (n * m) = standardFlagPolygonIndicator h2 I' m ∧ (∀ j, j ≤ N → pol h2 (n * m) j = pol h2 m j) ∧
      ∀ j, 1 ≤ j → j < N → (adelicDegreeFunction h2 (n * m)).gap j = (adelicDegreeFunction h2 m).gap j := by
  have ag := fun U (hU : Cmp (standardFlagSubspace E N i) (standardFlagSubspace E N (N - i)) U) => deg_N h1 hst hn m hU
  have r : (standardFlagPolygonIndicator h2 I' (n * m) = 1 ∧ standardFlagPolygonIndicator h2 I' m = 1) ∧ ∀ k ≤ N, (adelicDegreeFunction h2 (n * m)).p k = (adelicDegreeFunction h2 m).p k := by
    rcases hs with hs | hs
    · obtain ⟨a, b⟩ := transfer h2 hst (n * m) m (fun U hU => (ag U hU).symm) hs
      exact ⟨⟨hs, a⟩, fun k hk => (b k hk).symm⟩
    · obtain ⟨a, b⟩ := transfer h2 hst m (n * m) ag hs
      exact ⟨⟨a, hs⟩, b⟩
  obtain ⟨⟨a, b⟩, p⟩ := r
  refine ⟨by rw [a, b], fun j hj => ?_, fun j hj hj' => ?_⟩
  · unfold pol
    rw [p j hj, ag ⊤ (Or.inr (Or.inr le_top))]
  · unfold DegF.gap
    rw [p j hj'.le, p (j - 1) (by omega), p (j + 1) (by omega)]

theorem degreeFunction_ext {K V : Type} [Field K] [AddCommGroup V] [Module K V] {D D' : DegF K V} (h : D.deg = D'.deg) : D = D' := by
  obtain ⟨d, _, _, _⟩ := D
  obtain ⟨d', _, _, _⟩ := D'
  cases h
  rfl

theorem degreeFunction_mul_of_mem_maximalCompact (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : adelicDegreeFunction h2 (x * k) = adelicDegreeFunction h2 x :=
  degreeFunction_ext (funext fun W => (h1 E N x).2.2.1 k hk W)

section cm
variable [IsCMField E]

theorem near_of' (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (x u : AdelicGeneralLinear E N) (γ : GL (Fin N) E) (k : ℤ) (z : AdelicGeneralLinear E N) (R : ℝ)
    (hz : u * z = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * (sc2 E k * x)) (l1 : lip z ≤ R) (l2 : lip z⁻¹ ≤ R) :
    Near (adelicDegreeFunction h2 x) (shF (adelicDegreeFunction h2 u) (k * AntidiagonalForm.dK E)) R (glE γ) := by
  have hA : ∀ W : Submodule E (Fin N → E), deg (u * z) (W.map (glE γ).toLinearMap) =
      deg x W + finrank E W * (k * AntidiagonalForm.dK E) := fun W => by
    rw [hz, ← deg_sc]
    exact (h1 E N (sc2 E k * x)).2.1 γ W
  intro W
  constructor
  · have a := (h1 E N (u * z)).2.2.2.1 z⁻¹ (W.map (glE γ).toLinearMap)
    rw [mul_inv_cancel_right, hA, LinearEquiv.finrank_map_eq] at a
    rw [shiftDegree_deg, LinearEquiv.finrank_map_eq]
    have hr : (0 : ℝ) ≤ finrank E W := Nat.cast_nonneg _
    show deg x W - _ ≤ deg u _ - _
    nlinarith [mul_le_mul_of_nonneg_left l2 hr]
  · have a := (h1 E N u).2.2.2.1 z W
    have e : (W.map (glE γ).symm.toLinearMap).map (glE γ).toLinearMap = W := by
      rw [← Submodule.map_comp]; ext v; simp
    have b := hA (W.map (glE γ).symm.toLinearMap)
    rw [e, LinearEquiv.finrank_map_eq] at b
    rw [shiftDegree_deg]
    have hr : (0 : ℝ) ≤ finrank E W := Nat.cast_nonneg _
    show deg u W - _ - _ ≤ deg x _
    nlinarith [mul_le_mul_of_nonneg_left l1 hr]

theorem gap_ball (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hdu : DegreeDuality) (m : AdelicGeneralLinear E N) (δ : GL (Fin N) E) (k : ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hB : BiinvariantBall R ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * m)) (j : ℕ) (hj : 1 ≤ j) (hj' : j < N) :
    (adelicDegreeFunction h2 m).gap j - 4 * R * j ≤ (adelicDegreeFunction h2 m).gap (N - j) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, l1, l2⟩ := hB
  have hz : (thJ m * k₁⁻¹) * (k₁ * ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * m) * k₂) =
      AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * (sc2 E k * (m * k₂)) := by
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  have hn := near_of' h1 h2 (m * k₂) (thJ m * k₁⁻¹) δ k _ R hz l1 l2
  rw [degreeFunction_mul_of_mem_maximalCompact h1 h2 m hk₂, degreeFunction_mul_of_mem_maximalCompact h1 h2 (thJ m) (inv_mem hk₁)] at hn
  have hd : Dual (adelicDegreeFunction h2 m) (adelicDegreeFunction h2 (thJ m)) antidiagonalPerp :=
    ⟨antidiagonalPerp_antidiagonalPerp, fun W W' => antidiagonalPerp_antitone, finrank_antidiagonalPerp_add_finrank, fun W => hdu E N m W⟩
  have r := flag_abs _ _ antidiagonalPerp _ _ R hR hd hn
  simp only [Module.finrank_fin_fun] at r
  exact r.2.1 j hj hj'
end cm
end TwistedTraceFormula.C.FlagDegreeComparison

namespace TwistedTraceFormula.C
open FlagDegreeComparison

theorem hnq : GapsAgreeUnderUnipotent := by
  intro h1 h2 E _ _ N I I' i hst n hn m hm hyp
  refine FlagDegreeComparison.both h1 h2 hst hn m ?_
  rcases hyp with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem sep : GapSeparation := by
  intro h1 h2 hdu E _ _ _ N I I' i hst
  refine ⟨2 * N, fun n hn m hm δ k R T hR hδ hB hs hC hT => ?_⟩
  obtain ⟨a, -, c⟩ := FlagDegreeComparison.both h1 h2 hst hn m (Or.inl hs)
  have i1 := hst.i1
  have i2 := hst.i2
  have hR0 : (0 : ℝ) ≤ R := by linarith
  rw [c i i1 (by omega), c (N - i) (by omega) (by omega)] at hT
  have g1 := FlagDegreeComparison.gap_ball h1 h2 hdu m δ k hR0 hB i i1 (by omega)
  have g2 := FlagDegreeComparison.gap_ball h1 h2 hdu m δ k hR0 hB (N - i) (by omega) (by omega)
  rw [show N - (N - i) = i by omega] at g2
  have c1 : ((N - i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N i
  have c2 : (i : ℝ) ≤ N := by exact_mod_cast (by omega : i ≤ N)
  have d1 := mul_le_mul_of_nonneg_left c1 hR0
  have d2 := mul_le_mul_of_nonneg_left c2 hR0
  refine ⟨by rw [← a]; exact hs, ?_, ?_⟩ <;> nlinarith
end TwistedTraceFormula.C
end
end
section
open NumberField Matrix Module Set
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open LocalHarmonicAnalysis.FlathNumberField Ch Cl
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht ht_mul)
open UnitaryLift (stU)
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem grp {G : Type} [Group G] (A S S0 b t D D0 m : G) (hA : ∀ x, A * x = x * A) (hS : ∀ x, S * x = x * S)
    (hS0 : ∀ x, S0 * x = x * S0) :
    (A * b * t) * ((t⁻¹ * D * S * m) * (t⁻¹ * D0 * S0 * m)⁻¹) * (A * b * t)⁻¹ = b * D * D0⁻¹ * b⁻¹ * (S * S0⁻¹) := by
  have hi : ∀ x, S0⁻¹ * x = x * S0⁻¹ := fun x => by
    have e : x * S0 = S0 * x := (hS0 x).symm
    calc S0⁻¹ * x = S0⁻¹ * x * S0 * S0⁻¹ := by group
      _ = S0⁻¹ * (x * S0) * S0⁻¹ := by group
      _ = S0⁻¹ * (S0 * x) * S0⁻¹ := by rw [e]
      _ = x * S0⁻¹ := by group
  have hZ : ∀ x, (S * S0⁻¹) * x = x * (S * S0⁻¹) := fun x => by
    rw [mul_assoc, hi, ← mul_assoc, hS, mul_assoc]
  calc _ = A * (b * D * ((S * S0⁻¹) * (D0⁻¹ * b⁻¹))) * A⁻¹ := by group
    _ = (b * D * ((S * S0⁻¹) * (D0⁻¹ * b⁻¹))) * A * A⁻¹ := by rw [hA]
    _ = b * D * ((D0⁻¹ * b⁻¹) * (S * S0⁻¹)) := by rw [mul_inv_cancel_right, hZ]
    _ = _ := by group

variable [IsCMField E]
theorem W_eq (γ : GL (Fin N) E) (e : ℤ) (m y : AdelicGeneralLinear E N) (δ δ0 : GL (Fin N) E) (k k0 : ℤ)
    (hy : sc2 E e * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * m) = y) :
    thJ y * (((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * m) * ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ0 * sc2 E k0 * m)⁻¹) * (thJ y)⁻¹ =
      AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (stU γ * δ * δ0⁻¹ * (stU γ)⁻¹) * sc2 E (k - k0) := by
  have e1 : thJ y = sc2 E (-e) * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (stU γ) * thJ m := by
    rw [← hy, FundamentalDomainFolding.adelicInvolution_mul, FundamentalDomainFolding.adelicInvolution_mul, FundamentalDomainFolding.adelicInvolution_twoPowScalar, FundamentalDomainFolding.adelicInvolution_rational, mul_assoc]
  have e2 : sc2 E (N := N) (k - k0) = sc2 E k * (sc2 E k0)⁻¹ := by
    have := FundamentalDomainFolding.twoPowScalar_add (E := E) (N := N) (k - k0) k0
    rw [sub_add_cancel] at this
    rw [this, mul_inv_cancel_right]
  rw [e1, grp _ _ _ _ _ _ _ _ (FundamentalDomainFolding.twoPowScalar_mul_comm _) (FundamentalDomainFolding.twoPowScalar_mul_comm _) (FundamentalDomainFolding.twoPowScalar_mul_comm _), e2, map_mul, map_mul, map_mul, map_inv, map_inv]

omit [IsCMField E] in
theorem hm {x y : AdelicGeneralLinear E N} {X Y : ℝ} (hx : ht (jG x) ≤ X) (hy : ht (jG y) ≤ Y) : ht (jG (x * y)) ≤ X * Y := by
  rw [map_mul]
  exact (ht_mul _ _).trans (mul_le_mul hx hy (zero_le_one.trans (one_le_ht _)) (zero_le_one.trans ((one_le_ht _).trans hx)))

def Fr (N : ℕ) (R : ℝ) : ℝ := (1 + (N : ℝ) ^ 2 * Real.exp R) * Real.exp R

theorem ht_ball (h : 1 ≤ N) {z : AdelicGeneralLinear E N} {R : ℝ} (hl : lip z⁻¹ ≤ R) : ht (jG z) ≤ Fr N R := by
  refine (ht_lip h z).trans ?_
  have e := Real.exp_le_exp.2 hl
  have p := Real.exp_pos (lip z⁻¹)
  unfold Fr
  gcongr

theorem ball_ht (h1 : DegreeInvariance) (hN : 1 ≤ N) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (R : ℝ) (u : AdelicGeneralLinear E N), BiinvariantBall R u →
    ht (jG u) ≤ B * Fr N R ∧ ht (jG u⁻¹) ≤ B * Fr N R ∧ |deg u ⊤| ≤ N * R := by
  obtain ⟨c, c1, hc⟩ := exists_height_bound_on_maximalCompact E N
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨c * c, one_le_mul_of_one_le_of_one_le c1 c1, fun R u ⟨k1, hk1, k2, hk2, l1, l2⟩ => ?_⟩
  set v := k1 * u * k2 with hv
  have a1 : ht (jG v) ≤ Fr N R := ht_ball hN l2
  have a2 : ht (jG v⁻¹) ≤ Fr N R := ht_ball hN (by rwa [inv_inv])
  have e1 : u = k1⁻¹ * v * k2⁻¹ := by rw [hv]; group
  have e2 : u⁻¹ = k2 * v⁻¹ * k1 := by rw [hv]; group
  have d : deg v ⊤ = deg u ⊤ := by
    rw [hv, D_mul h1, D_mul h1, D_K h1 hk1, D_K h1 hk2]; ring
  have d1 := D_lip h1 v
  have d2 := D_lip h1 v⁻¹
  rw [D_inv h1] at d2
  have b1 := mul_le_mul_of_nonneg_left l1 n0
  have b2 := mul_le_mul_of_nonneg_left l2 n0
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    calc _ ≤ c * Fr N R * c := hm (hm (hc _ (inv_mem hk1)) a1) (hc _ (inv_mem hk2))
      _ = _ := by ring
  · rw [e2]
    calc _ ≤ c * Fr N R * c := hm (hm (hc _ hk2) a2) (hc _ hk1)
      _ = _ := by ring
  · rw [← d, abs_le]
    constructor <;> linarith

omit [IsCMField E] in
theorem tsum_le_card {X Y : Type} (P : X → Prop) [DecidablePred P] (f : X → Y) (hf : Function.Injective f) (T : Finset Y)
    (hm : ∀ x, P x → f x ∈ T) : ∑' x, (if P x then (1 : ENNReal) else 0) ≤ T.card := by
  classical
  let g : Y → ENNReal := fun y => if y ∈ T then 1 else 0
  calc ∑' x, (if P x then (1 : ENNReal) else 0) ≤ ∑' x, g (f x) := ENNReal.tsum_le_tsum fun x => by
        by_cases h : P x
        · simp [h, g, hm x h]
        · simp [h]
    _ ≤ ∑' y, g y := ENNReal.tsum_comp_le_tsum_of_injective hf g
    _ = ∑ y ∈ T, g y := tsum_eq_sum fun y hy => by simp [g, hy]
    _ = T.card := by simp +contextual [g]

theorem k_diff (h1 : DegreeInvariance) (m : AdelicGeneralLinear E N) (δ δ0 : GL (Fin N) E) (k k0 : ℤ) :
    deg ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * m) ⊤ - deg ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ0 * sc2 E k0 * m) ⊤ =
      (Fintype.card (AutomorphicRepresentationsGL.RP E) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) * (N * (((k - k0 : ℤ) : ℝ) * Real.log 2)) := by
  simp only [D_mul h1, D_rat h1, D_sc h1]
  push_cast
  ring
end TwistedTraceFormula.C.Cv
end
end
section
open NumberField Matrix Module Set
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open LocalHarmonicAnalysis.FlathNumberField Ch Cl
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht ht_mul)
open UnitaryLift (stU)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

omit [IsCMField E] in
theorem card_realPlaces_add_two_mul_complexPlaces_pos (E : Type) [Field E] [NumberField E] : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.RP E) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  have a0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.RP E) := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.cast_nonneg _
  rcases nonempty_realPlace_or_complexPlace₂ E with w | w
  · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.RP E) := by exact_mod_cast Fintype.card_pos_iff.2 w
    linarith
  · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP E) := by exact_mod_cast Fintype.card_pos_iff.2 w
    linarith

theorem height_torusElement_le (n : Fin N → ℝ) {Tn : ℝ} (hT : 0 ≤ Tn) (hn : ∀ i, |n i| ≤ Tn) :
    ht (jG (thJ (tG (aT n : GL (Fin N) (AdeleRingProduct E))))) ≤ 1 + (N : ℝ) ^ 2 * Real.exp Tn ∧
    ht (jG (thJ (tG (aT n : GL (Fin N) (AdeleRingProduct E))))⁻¹) ≤ 1 + (N : ℝ) ^ 2 * Real.exp Tn := by
  rw [adelicInvolution_torusElement, map_inv, jG_tG_eq_self, aT_inv]
  exact ⟨ht_aT _ (fun i => (neg_le_abs _).trans (hn _)) hT,
    ht_aT _ (fun i => by simpa using (le_abs_self _).trans (hn _)) hT⟩

theorem ht_sc {j : ℤ} {T : ℝ} (hj : |(j : ℝ)| ≤ T) : ht (jG (sc2 E (N := N) j)⁻¹) ≤ 1 + (N : ℝ) ^ 2 * Real.exp T := by
  rw [sc_aT, map_inv, jG_tG_eq_self, aT_inv]
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have T0 : 0 ≤ T := (abs_nonneg _).trans hj
  refine ht_aT _ (fun i => ?_) T0
  have : -((j : ℝ) * Real.log 2) ≤ |(j : ℝ)| := by
    have a := abs_nonneg (j : ℝ)
    have b := neg_abs_le (j : ℝ)
    nlinarith
  simpa using this.trans hj

theorem count_le_of_height (h1 : DegreeInvariance) (hN : 1 ≤ N) (B Bz c1 : ℝ) (hB : ∀ (R : ℝ) (u : AdelicGeneralLinear E N), BiinvariantBall R u →
      ht (jG u) ≤ B * Fr N R ∧ ht (jG u⁻¹) ≤ B * Fr N R ∧ |deg u ⊤| ≤ N * R)
    {Ω : Set (AdelicGeneralLinear E N)} (hBz : ∀ z ∈ Ω, ht (jG (thJ z)) ≤ Bz ∧ ht (jG (thJ z)⁻¹) ≤ Bz)
    (hc1 : c1 = 2 / ((Fintype.card (AutomorphicRepresentationsGL.RP E) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) * Real.log 2))
    (G : Subgroup (GL (Fin N) E)) (R Tn Hh : ℝ) (m z : AdelicGeneralLinear E N) (γ : GL (Fin N) E) (e : ℤ) (n : Fin N → ℝ) (hR : 1 ≤ R) (hT : 0 ≤ Tn)
    (hz : z ∈ Ω) (hn : ∀ i, |n i| ≤ Tn) (hy : sc2 E e * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * m) = tG (aT n : GL (Fin N) (AdeleRingProduct E)) * z)
    (hH : Hh = (((1 + (N : ℝ) ^ 2 * Real.exp Tn) * Bz) * ((B * Fr N R) * (B * Fr N R))) * (Bz * (1 + (N : ℝ) ^ 2 * Real.exp Tn)) *
      (1 + (N : ℝ) ^ 2 * Real.exp (c1 * R)))
    (hfin : {γ : GL (Fin N) E | ht (GeneralLinearGroup.map (φK E) γ) ≤ Hh}.Finite)
    (P : G × ℤ → Prop) [DecidablePred P]
    (hP : ∀ p, P p ↔ BiinvariantBall R ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m)) :
    ∑' p : G × ℤ, (if P p then (1 : ENNReal) else 0) ≤
      (({γ : GL (Fin N) E | ht (GeneralLinearGroup.map (φK E) γ) ≤ Hh}.ncard * (2 * ⌈c1 * R⌉₊ + 1) : ℕ) : ENNReal) := by
  classical
  by_cases hne : ∃ p0, P p0
  swap
  · have : ∀ p, ¬ P p := fun p hp => hne ⟨p, hp⟩
    simp [this]
  obtain ⟨p0, hp0⟩ := hne
  set L : ℕ := ⌈c1 * R⌉₊ with hL
  let f : G × ℤ → GL (Fin N) E × ℤ := fun p => (stU γ * p.1.1 * p0.1.1⁻¹ * (stU γ)⁻¹, p.2 - p0.2)
  let T : Finset (GL (Fin N) E × ℤ) := hfin.toFinset ×ˢ Finset.Icc (-(L : ℤ)) L
  have hinj : Function.Injective f := fun p q hpq => by
    have a := congrArg Prod.fst hpq
    have b := congrArg Prod.snd hpq
    simp only [f, mul_left_inj, mul_right_inj] at a
    simp only [f, sub_left_inj] at b
    exact Prod.ext (Subtype.ext a) b
  have hmem : ∀ p, P p → f p ∈ T := fun p hp => by
    obtain ⟨u1, u2, u3⟩ := hB R _ ((hP p).1 hp)
    obtain ⟨v1, v2, v3⟩ := hB R _ ((hP p0).1 hp0)
    have d := k_diff h1 m p.1.1 p0.1.1 p.2 p0.2
    set j : ℤ := p.2 - p0.2 with hj
    set dK : ℝ := Fintype.card (AutomorphicRepresentationsGL.RP E) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) with hdK
    have dp : 0 < dK := card_realPlaces_add_two_mul_complexPlaces_pos E
    have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have l1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have n0 : (0 : ℝ) < N := by exact_mod_cast hN
    have jb : |(j : ℝ)| ≤ c1 * R := by
      have a1 : |dK * (N * ((j : ℝ) * Real.log 2))| ≤ N * R + N * R := by
        rw [← d]
        exact (abs_sub _ _).trans (add_le_add u3 v3)
      have a2 : dK * (N * ((j : ℝ) * Real.log 2)) = (N * (dK * Real.log 2)) * j := by ring
      rw [a2, abs_mul, abs_of_pos (by positivity)] at a1
      have a3 : (N : ℝ) * ((dK * Real.log 2) * |(j : ℝ)|) ≤ N * (2 * R) := by nlinarith
      have a4 := le_of_mul_le_mul_left a3 n0
      rw [hc1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have jL : |(j : ℝ)| ≤ L := jb.trans (Nat.le_ceil _)
    have hW := W_eq γ e m _ p.1.1 p0.1.1 p.2 p0.2 hy
    obtain ⟨t1, t2⟩ := height_torusElement_le (E := E) n hT hn
    obtain ⟨z1, z2⟩ := hBz z hz
    rw [FundamentalDomainFolding.adelicInvolution_mul, ← hj] at hW
    have hWb := hm (hm (hm t1 z1) (hm u1 v2)) (hm z2 t2)
    rw [← _root_.mul_inv_rev (thJ (tG (aT n : GL (Fin N) (AdeleRingProduct E)))) (thJ z), hW] at hWb
    have hs := ht_sc (E := E) (N := N) jb
    have hr : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (stU γ * p.1.1 * p0.1.1⁻¹ * (stU γ)⁻¹) =
        AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (stU γ * p.1.1 * p0.1.1⁻¹ * (stU γ)⁻¹) * sc2 E j * (sc2 E j)⁻¹ := by group
    have hfinal := hm hWb hs
    rw [← hr, adelicEmbedding_rational_eq_map, ← hH] at hfinal
    refine Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hfinal, Finset.mem_Icc.2 ?_⟩
    have := abs_le.1 jL
    constructor
    · have : (-(L : ℤ) : ℝ) ≤ j := by push_cast; exact this.1
      exact_mod_cast this
    · exact_mod_cast this.2
  refine (tsum_le_card P f hinj T hmem).trans ?_
  have hc : T.card = {γ : GL (Fin N) E | ht (GeneralLinearGroup.map (φK E) γ) ≤ Hh}.ncard * (2 * L + 1) := by
    have a3 : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
    rw [Finset.card_product, ← Set.ncard_eq_toFinset_card _ hfin]
    simp [a3]
  rw [hc]
end TwistedTraceFormula.C.Cv
end
end
section
open NumberField Matrix Module Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open LocalHarmonicAnalysis.FlathNumberField Ch Cl
open UnitaryWhittaker (ht)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem H_le {T Z F K T' F' K' : ℝ} (T0 : 0 ≤ T) (Z0 : 0 ≤ Z) (F0 : 0 ≤ F) (K0 : 0 ≤ K) (h1 : T ≤ T') (h2 : F ≤ F')
    (h3 : K ≤ K') : ((T * Z) * (F * F)) * (Z * T) * K ≤ ((T' * Z) * (F' * F')) * (Z * T') * K' := by
  have T1 := T0.trans h1
  have t1 : T * Z ≤ T' * Z := mul_le_mul_of_nonneg_right h1 Z0
  have t2 : F * F ≤ F' * F' := mul_self_le_mul_self F0 h2
  have t3 : Z * T ≤ Z * T' := mul_le_mul_of_nonneg_left h1 Z0
  exact mul_le_mul (mul_le_mul (mul_le_mul t1 t2 (mul_self_nonneg _) (mul_nonneg T1 Z0)) t3 (mul_nonneg Z0 T0)
    (mul_nonneg (mul_nonneg T1 Z0) (mul_self_nonneg _))) h3 K0
    (mul_nonneg (mul_nonneg (mul_nonneg T1 Z0) (mul_self_nonneg _)) (mul_nonneg Z0 T1))

theorem tsum_indicator_le_exp (h1 : DegreeInvariance) (hN : 1 ≤ N) {Ω : Set (AdelicGeneralLinear E N)} (hΩ : IsCompact Ω) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Subgroup (GL (Fin N) E)) (R Tn : ℝ) (m z : AdelicGeneralLinear E N) (γ : GL (Fin N) E) (e : ℤ) (n : Fin N → ℝ), 1 ≤ R → 0 ≤ Tn →
    z ∈ Ω → (∀ i, |n i| ≤ Tn) → sc2 E e * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * m) = tG (aT n : GL (Fin N) (AdeleRingProduct E)) * z →
    ∀ (P : G × ℤ → Prop) [DecidablePred P], (∀ p, P p ↔ BiinvariantBall R ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m)) →
    ∑' p : G × ℤ, (if P p then (1 : ENNReal) else 0) ≤ ENNReal.ofReal (Real.exp (C * (R + Tn + 1))) := by
  obtain ⟨B, B1, hB⟩ := ball_ht (E := E) h1 hN
  have hΩ' : IsCompact ((thJ '' Ω) ∪ (thJ '' Ω)⁻¹) := (hΩ.image FundamentalDomainFolding.continuous_adelicInvolution).union (hΩ.image FundamentalDomainFolding.continuous_adelicInvolution).inv
  obtain ⟨Bz, Bz1, hBz⟩ := ht_bdd hΩ'
  have hBz' : ∀ z ∈ Ω, ht (jG (thJ z)) ≤ Bz ∧ ht (jG (thJ z)⁻¹) ≤ Bz := fun z hz =>
    ⟨hBz _ (Or.inl ⟨z, hz, rfl⟩), hBz _ (Or.inr (Set.inv_mem_inv.2 ⟨z, hz, rfl⟩))⟩
  obtain ⟨Cc, r, hcnt⟩ := UnitaryWhittaker.AdelicUnitaryHeight.ht_count (E := E) (ι := Fin N)
  have dp := card_realPlaces_add_two_mul_complexPlaces_pos E
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c1 : ℝ := 2 / ((Fintype.card (AutomorphicRepresentationsGL.RP E) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) * Real.log 2) with hc1
  have c10 : 0 ≤ c1 := by positivity
  have nn : (1 : ℝ) ≤ 1 + (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
  set a : ℝ := Real.log (1 + (N : ℝ) ^ 2) with ha
  have a0 : 0 ≤ a := Real.log_nonneg nn
  have key : ∀ x : ℝ, 0 ≤ x → 1 + (N : ℝ) ^ 2 * Real.exp x ≤ Real.exp (a + x) := fun x hx => by
    rw [Real.exp_add, ha, Real.exp_log (by linarith)]
    have := Real.one_le_exp hx
    nlinarith
  have lz : 0 ≤ Real.log Bz := Real.log_nonneg Bz1
  have lb : 0 ≤ Real.log B := Real.log_nonneg B1
  set c0 : ℝ := 5 * a + 2 * Real.log Bz + 2 * Real.log B with hc0
  have c00 : 0 ≤ c0 := by positivity
  set ρ : ℝ := |r| with hρ
  have ρ0 : 0 ≤ ρ := abs_nonneg _
  refine ⟨|Cc| + ρ * (c0 + 2 + (4 + c1)) + 2 + 2 * c1, by positivity, fun G R Tn m z γ e n hR hT hz hn hy P _ hP => ?_⟩
  have R0 : 0 ≤ R := by linarith
  set Ty : ℝ := 1 + (N : ℝ) ^ 2 * Real.exp Tn with hTy
  set Tk : ℝ := 1 + (N : ℝ) ^ 2 * Real.exp (c1 * R) with hTk
  set Fb : ℝ := B * Fr N R with hFb
  set Hh : ℝ := ((Ty * Bz) * (Fb * Fb)) * (Bz * Ty) * Tk with hH
  have Ty1 : 1 ≤ Ty := le_add_of_nonneg_right (by positivity)
  have Tk1 : 1 ≤ Tk := le_add_of_nonneg_right (by positivity)
  have Fr1 : 1 ≤ Fr N R := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (Real.one_le_exp R0)
  have Fb1 : 1 ≤ Fb := one_le_mul_of_one_le_of_one_le B1 Fr1
  have H1 : 1 ≤ Hh := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le Ty1 Bz1) (one_le_mul_of_one_le_of_one_le Fb1 Fb1)) (one_le_mul_of_one_le_of_one_le Bz1 Ty1)) Tk1
  set X : ℝ := c0 + 2 * Tn + (4 + c1) * R with hX
  have HX : Hh ≤ Real.exp X := by
    have b1 := key Tn hT
    have b2 := key (c1 * R) (by positivity)
    have b3 : Fb ≤ Real.exp (Real.log B + (a + R) + R) := by
      have e : Real.exp (Real.log B + (a + R) + R) = B * (Real.exp (a + R) * Real.exp R) := by
        rw [add_assoc, Real.exp_add, Real.exp_add (a + R), Real.exp_log (by linarith)]
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (key R R0) (Real.exp_pos _).le) (by linarith)
    have b4 : Bz = Real.exp (Real.log Bz) := (Real.exp_log (by linarith)).symm
    calc Hh ≤ ((Real.exp (a + Tn) * Real.exp (Real.log Bz)) * (Real.exp (Real.log B + (a + R) + R) * Real.exp (Real.log B + (a + R) + R))) *
          (Real.exp (Real.log Bz) * Real.exp (a + Tn)) * Real.exp (a + c1 * R) := by
          rw [← b4]
          exact H_le (by linarith) (by linarith) (by linarith) (by linarith) b1 b3 b2
      _ = Real.exp X := by
          simp only [← Real.exp_add]
          congr 1
          rw [hX, hc0]
          ring
  obtain ⟨hfin, hcard⟩ := hcnt Hh H1
  have hA := count_le_of_height h1 hN B Bz c1 hB hBz' hc1 G R Tn Hh m z γ e n hR hT hz hn hy rfl hfin P hP
  refine hA.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  set L : ℕ := ⌈c1 * R⌉₊ with hL
  have hLr : (L : ℝ) ≤ c1 * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  have p1 : Hh ^ r ≤ Real.exp (X * ρ) := by
    rw [Real.exp_mul]
    exact (Real.rpow_le_rpow_of_exponent_le H1 (le_abs_self r)).trans (Real.rpow_le_rpow (by linarith) HX ρ0)
  have p2 : Cc ≤ Real.exp |Cc| := (le_abs_self _).trans ((by linarith : |Cc| ≤ |Cc| + 1).trans (Real.add_one_le_exp _))
  have p3 : 2 * (L : ℝ) + 1 ≤ Real.exp (2 + 2 * c1 * R) := by
    have := Real.add_one_le_exp (2 + 2 * c1 * R)
    linarith
  have p4 : (0 : ℝ) ≤ Hh ^ r := Real.rpow_nonneg (by linarith) _
  set Z : ℝ := R + Tn + 1 with hZ
  have Z1 : 1 ≤ Z := by linarith
  have t1 : |Cc| ≤ |Cc| * Z := le_mul_of_one_le_right (abs_nonneg _) Z1
  have t3 : 2 * c1 * R ≤ 2 * c1 * Z := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t4 : X ≤ (c0 + 2 + (4 + c1)) * Z := by
    have q1 : c0 ≤ c0 * Z := le_mul_of_one_le_right c00 Z1
    have q2 : (4 + c1) * R ≤ (4 + c1) * Z := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have q3 : Tn ≤ Z := by linarith
    have e2 : (c0 + 2 + (4 + c1)) * Z = c0 * Z + 2 * Z + (4 + c1) * Z := by ring
    rw [e2, hX]
    linarith
  have t5 := mul_le_mul_of_nonneg_right t4 ρ0
  have fin : |Cc| + X * ρ + (2 + 2 * c1 * R) ≤ (|Cc| + ρ * (c0 + 2 + (4 + c1)) + 2 + 2 * c1) * Z := by
    have e3 : (|Cc| + ρ * (c0 + 2 + (4 + c1)) + 2 + 2 * c1) * Z = |Cc| * Z + (c0 + 2 + (4 + c1)) * Z * ρ + 2 * Z + 2 * c1 * Z := by ring
    rw [e3]
    linarith
  calc ({γ : GL (Fin N) E | ht (GeneralLinearGroup.map (φK E) γ) ≤ Hh}.ncard : ℝ) * (2 * (L : ℝ) + 1)
      ≤ (Cc * Hh ^ r) * (2 * (L : ℝ) + 1) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (Real.exp |Cc| * Real.exp (X * ρ)) * Real.exp (2 + 2 * c1 * R) :=
        mul_le_mul (mul_le_mul p2 p1 p4 (Real.exp_pos _).le) p3 (by positivity) (by positivity)
    _ = Real.exp (|Cc| + X * ρ + (2 + 2 * c1 * R)) := by simp only [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 fin
end TwistedTraceFormula.C.Cv
end
end
section
open NumberField Matrix Module MeasureTheory Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C
namespace Cv
open LocalHarmonicAnalysis.FlathNumberField Ch Cl
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem isClosed_adelicLevi_blocks (I : Finset ℕ) : IsClosed (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  have e : (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) = ⋂ (a : Fin N) (b : Fin N) (_ : bk I a ≠ bk I b), {x | (jG x).val a b = 0} := by
    ext x
    simp only [mem_iInter, SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hx a b h => normOneProj_blk hx a b h, fun h => FundamentalDomainFolding.mem_adelicLevi.2 ⟨fun w a b q => ?_, fun w a b q => ?_, fun a b q => ?_⟩⟩
    · exact congrFun (congrArg (fun y : AdeleRingProduct E => y.1.1) (h a b q)) w
    · exact congrFun (congrArg (fun y : AdeleRingProduct E => y.1.2) (h a b q)) w
    · exact congrArg (fun y : AdeleRingProduct E => y.2) (h a b q)
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact (Units.continuous_val.comp isClosedEmbedding_jG.continuous).matrix_elem a b

theorem torusElement_mem_adelicLevi (I : Finset ℕ) (t : Fin N → ℝ) : tG (aT t : GL (Fin N) (AdeleRingProduct E)) ∈ AdelicLevi₂ E (N := N) I := by
  have hb : isBlockDiagonalFor I (aT t : GL (Fin N) (AdeleRingProduct E)).val := fun a b h => by
    rw [aT_val]
    exact diagonal_apply_ne _ fun q => h (by rw [q])
  refine FundamentalDomainFolding.mem_adelicLevi.2 ⟨fun w => FundamentalDomainFolding.blockDiagonal_map₃ (eR w) hb, fun w => FundamentalDomainFolding.blockDiagonal_map₃ (eC w) hb, ?_⟩
  exact FundamentalDomainFolding.blockDiagonal_map₃ (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) hb

theorem fin_exp {C1 A M R S Nn : ℝ} (hC1 : 0 ≤ C1) (hA : 0 ≤ A) (hM : 0 ≤ M) (hNn : 0 ≤ Nn) (hR : 1 ≤ R) (hS : 1 ≤ S) :
    C1 * (R + A * (S + 1) + 1) + Nn * (2 * (A * (S + 1)) + 2) + M ≤ (C1 * (2 + 2 * A) + Nn * (4 * A + 2) + M) * (R + S) := by
  set Z := R + S with hZ
  have Z1 : 1 ≤ Z := by linarith
  have a1 : R + A * (S + 1) + 1 ≤ (2 + 2 * A) * Z := by nlinarith [mul_nonneg hA (by linarith : (0 : ℝ) ≤ R - 1)]
  have a2 : 2 * (A * (S + 1)) + 2 ≤ (4 * A + 2) * Z := by nlinarith [mul_nonneg hA (by linarith : (0 : ℝ) ≤ R - 1)]
  have a3 : M ≤ M * Z := le_mul_of_one_le_right hM Z1
  have b1 := mul_le_mul_of_nonneg_left a1 hC1
  have b2 := mul_le_mul_of_nonneg_left a2 hNn
  nlinarith
end Cv

open Cv Cl LocalHarmonicAnalysis.FlathNumberField Classical in
theorem levi_weight_property_of_one_le : DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I' : Finset ℕ) (μ' : Measure (AdelicLeviType E N I')) (α' : AdelicLeviType E N I' → ℝ), 1 ≤ N → IsThetaStableBreakSet N I' →
    μ'.IsHaarMeasure → FdW ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E I')) α' → ∃ C : ℝ, ∀ R S : ℝ, 1 ≤ R → 1 ≤ S →
    ∫⁻ m : AdelicLeviType E N I', ENNReal.ofReal (α' m) * (if ∀ j, j ≤ N → pol h2 (m : AdelicGeneralLinear E N) j ≤ S then
        ∑' p : ↥(RationalLevi E (N := N) I') × ℤ, (if BiinvariantBall R ((thJ (m : AdelicGeneralLinear E N))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (m : AdelicGeneralLinear E N)) then 1 else 0) else 0) ∂μ'
      ≤ ENNReal.ofReal (Real.exp (C * (R + S))) := by
  intro h1 h2 _ _ E _ _ _ N _ _ I' μ' α' hN hI hμ hα
  have := hμ
  have cl : Topology.IsClosedEmbedding (Subtype.val : AdelicLeviType E N I' → AdelicGeneralLinear E N) := (isClosed_adelicLevi_blocks I').isClosedEmbedding_subtypeVal
  have hle : RationalLeviTwoPowerGroup E (N := N) I' ≤ AdelicLevi₂ E (N := N) I' := (Subgroup.closure_le _).2 (Set.union_subset
    (by rintro _ ⟨γ, hγ, rfl⟩; exact FundamentalDomainFolding.rational_mem_adelicLevi hγ) (by rintro _ ⟨k, rfl⟩; exact FundamentalDomainFolding.twoPowScalar_mem k))
  let eΓ := Subgroup.subgroupOfEquivOfLe hle
  have : Countable (RationalLeviTwoPowerGroup E (N := N) I') := closure_count
    (((Set.to_countable _).image _).union (Set.countable_range _))
  have : Countable ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E (N := N) I')) := eΓ.toEquiv.injective.countable
  obtain ⟨Ω, A, hΩ, hA0, hcov⟩ := exists_compact_covering_adelicLevi h1 h2 E N I'
  obtain ⟨M, hM0, hM⟩ := vol μ' ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E (N := N) I')) hα.1 hα.2.1 hα.2.2 (cl.isCompact_preimage hΩ)
  obtain ⟨C1, hC10, hC1⟩ := tsum_indicator_le_exp (E := E) h1 hN hΩ
  refine ⟨C1 * (2 + 2 * A) + N * (4 * A + 2) + M, fun R S hR hS => ?_⟩
  have S0 : 0 ≤ S := by linarith
  set Tn : ℝ := A * (S + 1) with hTn
  have T0 : 0 ≤ Tn := by positivity
  set L : ℕ := ⌈Tn⌉₊ with hL
  let box : Finset (Fin N → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L
  let mk : (Fin N → ℤ) → AdelicLeviType E N I' := fun n => ⟨tG (aT (fun i => (n i : ℝ)) : GL (Fin N) (AdeleRingProduct E)), torusElement_mem_adelicLevi I' _⟩
  let s : Finset (AdelicLeviType E N I') := box.image mk
  have key : ∀ x : AdelicLeviType E N I', (∀ j, j ≤ N → pol h2 (x : AdelicGeneralLinear E N) j ≤ S) → ∃ (γ : GL (Fin N) E) (e : ℤ) (n : Fin N → ℤ),
      isBlockDiagonalFor I' γ.val ∧ (∀ i, |(n i : ℝ)| ≤ Tn) ∧ ∃ z ∈ Ω,
        sc2 E e * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * (x : AdelicGeneralLinear E N)) = tG (aT (fun i => (n i : ℝ)) : GL (Fin N) (AdeleRingProduct E)) * z := fun x hx =>
    hcov S x S0 x.2 fun k k1 k2 => hx k k2.le
  let f : AdelicLeviType E N I' → ℝ≥0∞ := fun m => if ∀ j, j ≤ N → pol h2 (m : AdelicGeneralLinear E N) j ≤ S then
    ∑' p : ↥(RationalLevi E (N := N) I') × ℤ, (if BiinvariantBall R ((thJ (m : AdelicGeneralLinear E N))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (m : AdelicGeneralLinear E N)) then 1 else 0) else 0
  have hfB : ∀ x, f x ≤ ENNReal.ofReal (Real.exp (C1 * (R + Tn + 1))) := fun x => by
    by_cases hx : ∀ j, j ≤ N → pol h2 (x : AdelicGeneralLinear E N) j ≤ S
    · obtain ⟨γ, e, n, hγ, hn, z, hz, eq⟩ := key x hx
      simp only [f, if_pos hx]
      exact hC1 (RationalLevi E (N := N) I') R Tn x z γ e (fun i => (n i : ℝ)) hR T0 hz hn eq _ fun p => Iff.rfl
    · simp [f, if_neg hx]
  have hfc : ∀ x, f x ≠ 0 → ∃ γ ∈ (RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E (N := N) I'), ∃ y ∈ s,
      ∃ c ∈ (Subtype.val ⁻¹' Ω : Set (AdelicLeviType E N I')), γ * x = y * c := fun x hf => by
    have hx : ∀ j, j ≤ N → pol h2 (x : AdelicGeneralLinear E N) j ≤ S := by
      by_contra h
      exact hf (by simp only [f, if_neg h])
    obtain ⟨γ, e, n, hγ, hn, z, hz, eq⟩ := key x hx
    have hγE : γ ∈ RationalLevi E (N := N) I' := FundamentalDomainFolding.mem_rationalLevi.2 hγ
    have hγM : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ ∈ AdelicLevi₂ E (N := N) I' := FundamentalDomainFolding.rational_mem_adelicLevi hγE
    have hzM : z ∈ AdelicLevi₂ E (N := N) I' := by
      have e1 : z = (tG (aT (fun i => (n i : ℝ)) : GL (Fin N) (AdeleRingProduct E)))⁻¹ * (sc2 E e * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * (x : AdelicGeneralLinear E N))) := by
        rw [eq]; group
      rw [e1]
      exact mul_mem (inv_mem (torusElement_mem_adelicLevi I' _)) (mul_mem (FundamentalDomainFolding.twoPowScalar_mem e) (mul_mem hγM x.2))
    refine ⟨⟨sc2 E e * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ, mul_mem (FundamentalDomainFolding.twoPowScalar_mem e) hγM⟩, Subgroup.mem_subgroupOf.2 ?_, mk n, ?_, ⟨z, hzM⟩, hz, Subtype.ext ?_⟩
    · exact mul_mem (Subgroup.subset_closure (Or.inr ⟨e, rfl⟩)) (Subgroup.subset_closure (Or.inl ⟨γ, hγE, rfl⟩))
    · refine Finset.mem_image.2 ⟨n, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, rfl⟩
      have b : |(n i : ℝ)| ≤ L := (hn i).trans (Nat.le_ceil _)
      have b' : |n i| ≤ (L : ℤ) := by exact_mod_cast b
      exact abs_le.1 b'
    · show sc2 E e * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * (x : AdelicGeneralLinear E N) = _
      rw [mul_assoc, eq]
      rfl
  refine (hM s f _ hfB hfc).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (s.card : ℝ) ≤ Real.exp (N * (2 * Tn + 2)) := by
    have a1 : s.card ≤ box.card := Finset.card_image_le
    have a2 : box.card = (2 * L + 1) ^ N := by
      have a3 : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
      simp [box, Fintype.card_piFinset, Int.card_Icc, a3]
    rw [a2] at a1
    have hLr : (L : ℝ) ≤ Tn + 1 := (Nat.ceil_lt_add_one T0).le
    have b1 : ((2 * L + 1 : ℕ) : ℝ) ≤ Real.exp (2 * Tn + 2) := by
      have := Real.add_one_le_exp (2 * Tn + 2)
      push_cast
      linarith
    calc (s.card : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) ^ N := by exact_mod_cast a1
      _ ≤ Real.exp (2 * Tn + 2) ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) b1 N
      _ = _ := (Real.exp_nat_mul _ _).symm
  have hMe : M ≤ Real.exp M := by have := Real.add_one_le_exp M; linarith
  calc Real.exp (C1 * (R + Tn + 1)) * ((s.card : ℝ) * M)
      ≤ Real.exp (C1 * (R + Tn + 1)) * (Real.exp (N * (2 * Tn + 2)) * Real.exp M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcard hMe hM0 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (C1 * (R + Tn + 1) + N * (2 * Tn + 2) + M) := by simp only [← Real.exp_add, add_assoc]
    _ ≤ _ := Real.exp_le_exp.2 (fin_exp hC10 hA0 hM0 (Nat.cast_nonneg _) hR hS)
end TwistedTraceFormula.C
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
theorem pol_le {h2 : DegreeSupermodularNorthcott} (hN : 1 ≤ N) {G : (Fin (N / 2) → ℝ) → ℝ} {L T : ℝ} (hT : 0 < T) (hGL : ∀ v, G v ≠ 0 → ∀ j, v j ≤ L * T)
    (m : AdelicGeneralLinear E N) (hm : G (halfPolygonVector h2 m) ≠ 0) (j : ℕ) (hj : j ≤ N) : pol h2 m j ≤ |L| * T := by
  have hS : 0 ≤ |L| * T := by positivity
  have hL : L * T ≤ |L| * T := mul_le_mul_of_nonneg_right (le_abs_self L) hT.le
  have nn := fun k (hk : k ≤ N) => Cl.pol_nonneg h2 m (k := k) hk
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [LevelDataPolygons.pol_zero]; exact hS
  rcases hj.eq_or_lt with rfl | h1
  · rw [LevelDataPolygons.pol_top h2 m (by omega)]; exact hS
  by_cases hh : j ≤ N / 2
  · have := hGL _ hm ⟨j - 1, by omega⟩
    unfold halfPolygonVector at this
    simp only [show j - 1 + 1 = j by omega] at this
    have := nn (N - j) (by omega)
    linarith
  · have := hGL _ hm ⟨N - j - 1, by omega⟩
    unfold halfPolygonVector at this
    simp only [show N - j - 1 + 1 = N - j by omega, show N - (N - j) = j by omega] at this
    have := nn (N - j) (by omega)
    linarith
theorem num_bd {C₀ Cm Bk Cp Cd Cc L cR R T rk : ℝ} (hC : 0 < C₀) (hCm : 0 ≤ Cm) (hBk : 0 ≤ Bk) (hcR : 0 ≤ cR) (hR0 : 0 ≤ R) (hRT : R ≤ T) (hT : 0 < T)
    (hrk : |Cp| * (|L| + 1) + |Cd| * |L| + |Cc| * (cR + |L|) + 1 ≤ rk / 4) :
    C₀ * (Cm * Real.exp (Cp * (|L| * T + R)) * Bk * Real.exp (-rk * (T / 4)) * Real.exp (Cd * (|L| * T + 1)) * Real.exp (Cc * (cR * R + (|L| * T + 1)))) ≤
      C₀ * Cm * Real.exp (|Cd| + |Cc|) * Real.exp (0 * R) * Bk * Real.exp (-T) := by
  have hL : 0 ≤ |L| := abs_nonneg L
  have a1 : Cp * (|L| * T + R) ≤ |Cp| * ((|L| + 1) * T) := by
    have : |L| * T + R ≤ (|L| + 1) * T := by nlinarith
    have h0 : 0 ≤ |L| * T + R := by positivity
    calc Cp * (|L| * T + R) ≤ |Cp| * (|L| * T + R) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have a2 : Cd * (|L| * T + 1) ≤ |Cd| * (|L| * T + 1) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have a3 : Cc * (cR * R + (|L| * T + 1)) ≤ |Cc| * ((cR + |L|) * T + 1) := by
    have : cR * R + (|L| * T + 1) ≤ (cR + |L|) * T + 1 := by nlinarith
    have h0 : 0 ≤ cR * R + (|L| * T + 1) := by positivity
    calc _ ≤ |Cc| * (cR * R + (|L| * T + 1)) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have key : Cp * (|L| * T + R) + -rk * (T / 4) + Cd * (|L| * T + 1) + Cc * (cR * R + (|L| * T + 1)) ≤ (|Cd| + |Cc|) + -T := by
    have : (|Cp| * (|L| + 1) + |Cd| * |L| + |Cc| * (cR + |L|) + 1) * T ≤ rk / 4 * T := mul_le_mul_of_nonneg_right hrk hT.le
    nlinarith
  have hexp := Real.exp_le_exp.2 key
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add] at hexp
  have e0 : Real.exp (0 * R) = 1 := by simp
  rw [e0]
  have hCC : 0 ≤ C₀ * Cm * Bk := by positivity
  have := mul_le_mul_of_nonneg_left hexp hCC
  calc _ = C₀ * Cm * Bk * (Real.exp (Cp * (|L| * T + R)) * Real.exp (-rk * (T / 4)) * Real.exp (Cd * (|L| * T + 1)) * Real.exp (Cc * (cR * R + (|L| * T + 1)))) := by ring
    _ ≤ C₀ * Cm * Bk * (Real.exp (|Cd| + |Cc|) * Real.exp (-T)) := this
    _ = _ := by ring
theorem cL_one (hN : 1 ≤ N) : 1 ≤ cL N E := by
  unfold cL
  have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.cast_nonneg _
  have : 0 ≤ (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) * (2 * (Real.log N + 1)) := by positivity
  linarith
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
open WeightedUnfolding FundamentalDomainFolding UnitaryLift
set_option maxHeartbeats 1000000 in
theorem leviUnfolding_holds : LeviUnfolding := by
  intro h1 h2 hdu hfl hcpt E _ _ _ N _ _ I I' i J hsym hni i1 i2 hI' hJo hJc μ μ' ν αQ α' hμ hμ' hν hαQ hα' L
  have st : Step N I I' i := ⟨hsym, hni, i1, i2, hI'⟩
  have hN : 1 ≤ N := by omega
  obtain ⟨hνR, d, hd, Cd, hdb⟩ := unipotentUnimodularModulus_holds E N I I' i st ν hν
  obtain ⟨C₀, hC₀, hW⟩ := iwasawaIntegrationFormula_holds E N I I' i st μ μ' ν αQ α' d hμ hμ' hν hd hαQ hα'
  obtain ⟨c₁, κ, Cp, T1p, r₀, hc₁, hκ, hPr⟩ := poissonEstimate_of_unimodularModulus unipotentUnimodularModulus_holds h1 h2 hdu E N I I' i J st hJo hJc ν hν
  obtain ⟨Cs, hsep⟩ := sep h1 h2 hdu E N I I' i st
  obtain ⟨Cc, hcn⟩ := levi_weight_property_of_one_le h1 h2 hdu hcpt E N I' μ' α' hN (sym' st) hμ' hα'
  have hcR := cL_one (E := E) hN
  obtain ⟨cR, hcRd⟩ : ∃ c, c = cL N E := ⟨_, rfl⟩
  rw [← hcRd] at hcR
  obtain ⟨r₁, hr₁⟩ := exists_nat_ge ((|Cp| * (|L| + 1) + |Cd| * |L| + |Cc| * (cR + |L|) + 1) * 4 / κ)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = max r₀ r₁ := ⟨_, rfl⟩
  have hrk : |Cp| * (|L| + 1) + |Cd| * |L| + |Cc| * (cR + |L|) + 1 ≤ (r : ℝ) * κ / 4 := by
    have : (r₁ : ℝ) ≤ r := by rw [hr]; exact_mod_cast le_max_right _ _
    have h3 := hr₁.trans this
    rw [div_le_iff₀ hκ] at h3
    linarith
  obtain ⟨Cr, hCr⟩ := hPr r (by rw [hr]; exact le_max_left _ _)
  refine ⟨r, (c₁ : ℂ) * C₀, 0, C₀ * max Cr 0 * Real.exp (|Cd| + |Cc|), 16 * cR * N + 4 * |Cs| * cR + 4 * |T1p| + 1, ?_⟩
  intro R B t G T β hR hB hT ht hG1 hGc hGm hGL hβ hIw hgap
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ 16 * cR * N + 4 * |Cs| * cR + 4 * |T1p| + 1 := by
    have : 0 ≤ 16 * cR * N + 4 * |Cs| * cR + 4 * |T1p| := by positivity
    linarith
  have hRT : R ≤ T := by nlinarith
  have hTp : 0 < T := by linarith
  have hR1 : 1 ≤ cR * R := by nlinarith
  have e0 : (16 * cR * N + 4 * |Cs| * cR + 4 * |T1p| + 1) * R = 16 * (cR * R) * N + 4 * (|Cs| * (cR * R)) + 4 * (|T1p| * R) + R := by ring
  have p1 : 0 ≤ 16 * (cR * R) * N := by positivity
  have p2 : 0 ≤ |Cs| * (cR * R) := by positivity
  have p3 : 0 ≤ |T1p| * R := by positivity
  rw [e0] at hT
  have hb1 : 16 * (cR * R) * N < T := by linarith
  have hb2 : |Cs| * (cR * R) ≤ T / 4 := by linarith
  have hb3 : T1p * R ≤ T / 4 := by
    have : T1p * R ≤ |T1p| * R := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  have hCsR : Cs * (cR * R) ≤ |Cs| * (cR * R) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  subst hcRd
  have hS0 : 0 ≤ |L| * T := by positivity
  have hGS : ∀ m : AdelicGeneralLinear E N, G (halfPolygonVector h2 m) ≠ 0 → ∀ j, j ≤ N → pol h2 m j ≤ |L| * T := fun m hm j hj => pol_le hN hTp hGL m hm j hj
  obtain ⟨e₀, he₀d⟩ : ∃ e, e = max Cr 0 * Real.exp (Cp * (|L| * T + R)) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-(r : ℝ) * κ * (T / 4)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) := by positivity
  have he₀ : 0 ≤ e₀ := by rw [he₀d]; positivity
  have hPC : PoissonEstimate h2 I I' i ν t c₁ (T / 4) (|L| * T) e₀ := fun n hn m hm δ hδ k s g1 g2 hp =>
    (hCr R B (T / 4) (|L| * T) t n m δ k hR hB hb3 ht hn hm hδ s g1 g2 hp).trans (by
      rw [he₀d]
      have := le_max_left Cr 0
      gcongr)
  haveI := hνR
  have hpw0 := fun {n m : AdelicGeneralLinear E N} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hm : m ∈ AdelicLevi₂ E (N := N) I') =>
    pw h1 h2 hdu hfl lev onlyParabolicContributes_holds hnq hN st (Cs := Cs) hsep hd ht hR hG1 hgap hGS hb1 (by linarith) (g₀ := T / 4) (by linarith) (by linarith) he₀ hPC hR1 hn hm
  have hsym' := sym' st
  obtain ⟨F, hF⟩ : ∃ F : AdelicGeneralLinear E N → ℂ, ∀ x, F x = Phi h2 G I I' ν t d (lvT I' x) := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : AdelicGeneralLinear E N → ℝ≥0∞, ∀ x, W x = ENNReal.ofReal e₀ * wF h2 I' (|L| * T) (cL N E * R) (lvT I' x) := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : AdelicLeviType E N I → ℂ, ∀ m, D m = (gq h2 G I' m.1 : ℂ) * leviTwistedKernel I t.fn (β m.1) := ⟨_, fun _ => rfl⟩
  have hβM : ∀ m : AdelicLeviType E N I, β m.1 ∈ AdelicLevi₂ E (N := N) I := fun m => by
    obtain ⟨k, hk, e, _⟩ := hIw m.1 m.2
    rw [e]; exact (AdelicLevi₂ E (N := N) I).mul_mem m.2 ((AdelicLevi₂ E (N := N) I).inv_mem hk.2)
  have hU : LintegralUnfolding μ μ' αQ (fun y => α' y * (d y)⁻¹) (fun m : AdelicLeviType E N I => β m.1) (fun y : AdelicLeviType E N I' => y.1) (RlP E I I') C₀ := by
    intro Fn hFm hFi
    have := hW β hβ hIw Fn hFm (fun n hn x hx => (hFi x _ ⟨hx, Or.inl ⟨n, hn, rfl⟩⟩).symm)
      (fun γ hγ x hx => (hFi x _ ⟨hx, Or.inr (Or.inl ⟨γ, hγ, rfl⟩)⟩).symm) (fun k hk x hx => (hFi x _ ⟨hx, Or.inr (Or.inr ⟨k, hk, rfl⟩)⟩).symm)
    rw [this]
    congr 1
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul (hα'.2.1 y)]
  have hpw : ∀ m, ‖D m - c₁ * F (β m.1)‖ₑ ≤ W (β m.1) := fun m => by
    obtain ⟨k, hk, e, hq⟩ := hIw m.1 m.2
    obtain ⟨n, hn, m₀, hm₀, hx⟩ := (lev E N I I' i st).1 (β m.1) ⟨hq, hβM m⟩
    have hg : gq h2 G I' m.1 = gq h2 G I' (β m.1) := by
      have : m.1 = β m.1 * k := by rw [e]; group
      conv_lhs => rw [this]
      exact gq_mul_of_mem_KA h1 h2 G _ hk.1
    have hl : lvT I' (β m.1) = m₀ := by
      rw [hx, totalLeviPart_mul (N_le_Q hn.1) (M_le_Q hm₀), totalLeviPart_of_mem_unipotentRadical hn.1, one_mul, totalLeviPart_of_mem_adelicLevi hm₀]
    rw [hDd, hF, hWd, hl, hg]
    have := hpw0 hn hm₀
    rw [← hx] at this
    simp only [Phi, kP_mem_of_mem_MA hm₀]
    exact this
  have hfi : ∀ x y, RlP E I I' x y → F x = F y := fun x y h => by
    rw [hF, hF]
    exact lift_inv (fun γ hγ m hm => Phi_Gam h1 st hd hγ hm) (fun k hk m hm => Phi_K h1 st ht hd hk hm) x y h
  have hWi : ∀ x y, RlP E I I' x y → W x = W y := fun x y h => by
    rw [hWd, hWd]
    congr 1
    exact lift_inv (fun γ hγ m hm => wF_Gam h1 h2 hsym' hγ m) (fun k hk m hm => wF_K h1 h2 hsym' hk.1 m) x y h
  have hgq : Measurable (gq (E := E) (N := N) h2 G I') := (hGm.comp (measurable_polygonVector h1 h2)).mul (measurable_standardIndicator h1 h2 (le_N hsym'))
  have hΦ : Measurable (Phi h2 G I I' ν t d) :=
    ((Complex.measurable_ofReal.comp hgq).mul (Complex.measurable_ofReal.comp hd.meas)).mul (measurable_parabolicKernel h1 hN st ht hJo ν)
  have hFm : Measurable F := by
    have : F = fun x => Phi h2 G I I' ν t d (lvT I' x) := funext hF
    rw [this]; exact hΦ.comp measurable_totalLeviPart
  have hWm : Measurable W := by
    have : W = fun x => ENNReal.ofReal e₀ * wF h2 I' (|L| * T) (cL N E * R) (lvT I' x) := funext hWd
    rw [this]; exact measurable_const.mul ((meas_wF h1 h2 hsym' _ _).comp measurable_totalLeviPart)
  have hDm : Measurable D := by
    have : D = fun m : AdelicLeviType E N I => (gq h2 G I' m.1 : ℂ) * leviTwistedKernel I (WeightedUnfolding.hT I t) (β m.1) := by
      ext1 m; rw [hDd, ker_hT st.sym (hβM m)]
    rw [this]
    exact (Complex.measurable_ofReal.comp (hgq.comp measurable_subtype_coe)).mul
      ((meas_ker h1 hN ht hJo).comp (hβ.comp measurable_subtype_coe))
  have hI0 := I0_bd (μ' := μ') (α' := α') (h2 := h2) (R₁ := cL N E * R) hS0 (hcn (cL N E * R) (|L| * T + 1) hR1 (by linarith))
  obtain ⟨M, hM0, hM⟩ := cTh_bd st hB ht ν
  have hlv : ∀ y : AdelicLeviType E N I', lvT I' y.1 = y.1 := fun y => totalLeviPart_of_mem_adelicLevi y.2
  have hfin : ∫⁻ y : AdelicLeviType E N I', ENNReal.ofReal (α' y * (d y)⁻¹) * ‖F y.1‖ₑ ∂μ' ≠ ⊤ := by
    have h5 : ∫⁻ y : AdelicLeviType E N I', ENNReal.ofReal (α' y * (d y)⁻¹) * ‖F y.1‖ₑ ∂μ' ≤
        ENNReal.ofReal M * ∫⁻ y : AdelicLeviType E N I', ENNReal.ofReal (α' y) * wF h2 I' (|L| * T) (cL N E * R) y.1 ∂μ' := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [hF, hlv, ENNReal.ofReal_mul (hα'.2.1 y), mul_assoc, mul_left_comm (ENNReal.ofReal M)]
      exact mul_le_mul_right (Phi_bd hN st hd.pos ht hR hG1 hGS hM y.2) _
    refine ne_top_of_le_ne_top ?_ h5
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI0)
  obtain ⟨V, hVd⟩ : ∃ V, V = e₀ * Real.exp (Cd * (|L| * T + 1)) * Real.exp (Cc * (cL N E * R + (|L| * T + 1))) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hVd]; positivity
  have hε : ∫⁻ y : AdelicLeviType E N I', ENNReal.ofReal (α' y * (d y)⁻¹) * W y.1 ∂μ' ≤ ENNReal.ofReal V := by
    have h5 : ∫⁻ y : AdelicLeviType E N I', ENNReal.ofReal (α' y * (d y)⁻¹) * W y.1 ∂μ' ≤
        ENNReal.ofReal (e₀ * Real.exp (Cd * (|L| * T + 1))) * ∫⁻ y : AdelicLeviType E N I', ENNReal.ofReal (α' y) * wF h2 I' (|L| * T) (cL N E * R) y.1 ∂μ' := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [hWd, hlv]
      classical
      by_cases hA : StandardAttainsBoundedPolygon h2 I' (|L| * T) y.1
      · have hd1 := (hdb h2 y.1 y.2 hA.1 (|L| * T) hS0 hA.2).2
        have a2 := hα'.2.1 y
        have : ENNReal.ofReal (α' y * (d y)⁻¹) * ENNReal.ofReal e₀ ≤ ENNReal.ofReal (e₀ * Real.exp (Cd * (|L| * T + 1))) * ENNReal.ofReal (α' y) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg a2 (inv_nonneg.2 (hd.pos _).le)), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hd1 (mul_nonneg a2 he₀)
          nlinarith
        calc _ = ENNReal.ofReal (α' y * (d y)⁻¹) * ENNReal.ofReal e₀ * wF h2 I' (|L| * T) (cL N E * R) y.1 := by rw [mul_assoc]
          _ ≤ _ * wF h2 I' (|L| * T) (cL N E * R) y.1 := mul_le_mul_left this _
          _ = _ := by rw [mul_assoc]
      · have : wF h2 I' (|L| * T) (cL N E * R) y.1 = 0 := by unfold wF; rw [if_neg hA]
        simp [this]
    refine h5.trans ((mul_le_mul_right hI0 _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity), hVd]
  have hfinal := int_bound hU hC₀ (measurable_id.comp hαQ.1) hαQ.2.1 (hα'.1.mul ((hd.meas.comp measurable_subtype_coe).inv))
    (fun y => mul_nonneg (hα'.2.1 y) (inv_nonneg.2 (hd.pos _).le)) (hβ.comp measurable_subtype_coe) measurable_subtype_coe hFm hfi hfin hDm (c₁ : ℂ)
    hWm hWi hpw hε ENNReal.ofReal_ne_top
  have e1 : LevelIntegral I μ αQ (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I' m) t.fn β = ∫ m, (αQ m : ℂ) * D m ∂μ := by
    unfold LevelIntegral
    refine integral_congr_ae (ae_of_all _ fun m => ?_)
    simp only []
    rw [hDd]
    unfold gq
    push_cast
    ring
  have e2 : LevelIntegral I' μ' α' (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I' m) (cTh I I' ν t.fn) id = ∫ y : AdelicLeviType E N I', ((α' y * (d y)⁻¹ : ℝ) : ℂ) * F y.1 ∂μ' := by
    unfold LevelIntegral
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [id]
    have hd0 : ((d y.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hd.pos _).ne'
    rw [hF, hlv]
    unfold Phi gq
    rw [kP_mem_of_mem_MA y.2]
    push_cast
    field_simp
  rw [e1, e2, mul_assoc]
  have hz : ‖(∫ m, (αQ m : ℂ) * D m ∂μ) - (c₁ : ℂ) * ((C₀ : ℂ) * ∫ y : AdelicLeviType E N I', ((α' y * (d y)⁻¹ : ℝ) : ℂ) * F y.1 ∂μ')‖ ≤ C₀ * V := by
    rw [← ENNReal.ofReal_mul hC₀.le, ← ofReal_norm] at hfinal
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal
  refine hz.trans ?_
  have he : Real.exp (-(r : ℝ) * κ * (T / 4)) = Real.exp (-((r : ℝ) * κ) * (T / 4)) := by
    congr 1; ring
  rw [hVd, he₀d, he]
  exact num_bd hC₀ (le_max_right _ _) hB0 (by linarith [cL_one (E := E) hN]) (by linarith) hRT hTp hrk
end C
end TwistedTraceFormula
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
theorem truncatedIntegralHomotopyEstimate' : TruncatedIntegralHomotopyEstimateCompact := truncatedIntegralHomotopy_of_unfolding leviIntegrationByPartsTsupport_holds leviUnfolding_holds cts iwm
theorem truncatedIntegralAsymptConstant' : TruncatedIntegralAsymptConstOneRate := truncatedIntegralAsymptConst_of_unfolding leviIntegrationByPartsTsupport_holds leviUnfolding_holds cts iwm
end C
end TwistedTraceFormula
end
end
