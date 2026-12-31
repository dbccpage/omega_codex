import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegralStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.QuasiCharacterUnitAverage
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero MeasureTheory
open ArtinAllFieldsProofs.Z (mean nrm shell)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
open ArtinAllFieldsLemmas.TateLocalFunctionalEquation
open scoped Classical
namespace ArtinAllFieldsLemmas.GLOneTateZetaIntegral

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

def ent (k : RamanujanSelberg.KO w 1) : (w.adicCompletion K) := (k.1 : Matrix (Fin 1) (Fin 1) (w.adicCompletion K)) 0 0

theorem ent_mul (a b : RamanujanSelberg.KO w 1) : ent (a * b) = ent a * ent b := by
  simp [ent, Matrix.mul_apply]

theorem ent_shell (k : RamanujanSelberg.KO w 1) : ent k ∈ shell w 0 := by
  obtain ⟨g, hg⟩ := k.2
  obtain ⟨g', hg'⟩ := (k⁻¹).2
  have a : Valued.v (ent k) ≤ 1 := by rw [ent, ← hg]; exact (g.val 0 0).2
  have b : Valued.v (ent k⁻¹) ≤ 1 := by rw [ent, ← hg']; exact (g'.val 0 0).2
  have h : Valued.v (ent k) * Valued.v (ent k⁻¹) = 1 := by
    rw [← map_mul, ← ent_mul, mul_inv_cancel]; simp [ent]
  rw [mem_shell, neg_zero, exp_zero]
  exact le_antisymm a (by
    by_contra hlt
    exact (mul_lt_one_of_lt_of_le (lt_of_not_ge hlt) b).ne h)

theorem exists_ent {a : (w.adicCompletion K)} (ha : a ∈ shell w 0) : ∃ k : RamanujanSelberg.KO w 1, ent k = a := by
  rw [mem_shell, neg_zero, exp_zero] at ha
  let u : (w.adicCompletionIntegers K)ˣ := ⟨⟨a, ha.le⟩, ⟨a⁻¹, show Valued.v a⁻¹ ≤ 1 by rw [map_inv₀, ha, inv_one]⟩,
    Subtype.ext (mul_inv_cancel₀ fun (h : a = 0) => by rw [h, map_zero] at ha; exact zero_ne_one ha),
    Subtype.ext (inv_mul_cancel₀ fun (h : a = 0) => by rw [h, map_zero] at ha; exact zero_ne_one ha)⟩
  refine ⟨⟨_, Units.map (Matrix.scalar (Fin 1)).toMonoidHom u, rfl⟩, ?_⟩
  show ((Matrix.scalar (Fin 1) (u : w.adicCompletionIntegers K)).map fun x => (x : (w.adicCompletion K))) 0 0 = a
  simp [u]

theorem continuous_ent : Continuous (ent (w := w)) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0

instance compactSpace_maximalCompact_one : CompactSpace (RamanujanSelberg.KO w 1) := by
  have : CompactSpace (Matrix (Fin 1) (Fin 1) (w.adicCompletionIntegers K)) :=
    inferInstanceAs (CompactSpace (Fin 1 → Fin 1 → w.adicCompletionIntegers K))
  have : CompactSpace (GL (Fin 1) (w.adicCompletionIntegers K)) := Units.isClosedEmbedding_embedProduct.compactSpace
  refine isCompact_iff_compactSpace.1 ?_
  rw [RamanujanSelberg.KO, MonoidHom.coe_range]
  refine isCompact_range (Continuous.units_map _ ?_)
  exact continuous_id.matrix_map continuous_subtype_val

local instance (priority := high) localMatrixMeasurableSpace : MeasurableSpace (RamanujanSelberg.KO w 1) := borel _
local instance borelSpace_maximalCompact_one : BorelSpace (RamanujanSelberg.KO w 1) := ⟨rfl⟩

variable (μ : Measure (RamanujanSelberg.KO w 1)) [μ.IsHaarMeasure]

theorem average {F : (w.adicCompletion K) → ℂ} (hF : IsSchwartzWithLevels F) :
    mean w ((shell w 0).indicator 1) ≠ 0 ∧
    (∫ k, F (ent k) ∂μ) * mean w ((shell w 0).indicator 1) = (μ.real Set.univ : ℂ) * mean w ((shell w 0).indicator F) := by
  obtain ⟨n, T, hT, mem, h1, hF'⟩ := exists_count F hF
  have c0 : idx w n * mean w ((shell w 0).indicator 1) ≠ 0 := by
    rw [h1]; exact Nat.cast_ne_zero.2 hT.card_pos.ne'
  refine ⟨right_ne_zero_of_mul c0, mul_left_cancel₀ (idx_ne (w := w) n) ?_⟩
  have ig : ∀ q ∈ T, Integrable (fun k => F (ent k * q.out)) μ := fun q _ =>
    (hF.isSchwartz_of_isSchwartzWithLevels.1.continuous.comp (continuous_ent.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have key : ∫ k, ∑ q ∈ T, F (ent k * q.out) ∂μ = (μ.real Set.univ : ℂ) * (idx w n * mean w ((shell w 0).indicator F)) := by
    rw [integral_congr_ae (Eventually.of_forall fun k => (hF' (ent k) (ent_shell k)).symm), integral_const,
      Complex.real_smul]
  rw [integral_finsetSum _ ig, Finset.sum_congr rfl (g := fun _ => ∫ k, F (ent k) ∂μ) fun q hq => ?_,
    Finset.sum_const, nsmul_eq_mul, ← h1] at key
  · linear_combination key
  · obtain ⟨k', hk'⟩ := exists_ent (mem q hq)
    rw [← integral_mul_left_eq_self (fun k => F (ent k)) k']
    exact integral_congr_ae (Eventually.of_forall fun k => by
      show F _ = F _
      rw [ent_mul, hk', mul_comm])

theorem norm_shell {n : ℤ} {x : (w.adicCompletion K)} (hx : x ∈ shell w n) : ‖x‖ = (nrm K w : ℝ) ^ (-n) := by
  rw [FinitePlace.norm_def, mem_shell.1 hx, WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd]
  simp [nrm]

theorem q_pos : (0 : ℝ) < (nrm K w : ℝ) :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem main (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ (W W' : (LocalCorrespondence.lf w).G 1 → ℂ) (C : ℂ) (c : (w.adicCompletion K)ˣ →* ℂˣ), Continuous c →
      (∀ g, W g * W' g = C * (c (Matrix.GeneralLinearGroup.det g) : ℂ)) →
      ∀ φ : (Fin 1 → (LocalCorrespondence.lf w).K) → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
        ∀ s : ℂ, LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ s = C * d * ArtinAllFieldsProofs.Z.zeta w (fun x => φ (fun _ => x)) (quasiCharacterFun c) s := by
  have : @Measure.IsHaarMeasure (RamanujanSelberg.KO w 1) _ _ (borel _) (D.dk 1) := D.haarK 1
  have tot : ((D.dk 1).real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top (D.dk 1) _)).ne'
  have v0 : mean w ((shell w 0).indicator 1) ≠ 0 := (average (D.dk 1) (sc_shell 0)).1
  refine ⟨(D.dk 1).real Set.univ / mean w ((shell w 0).indicator 1), div_ne_zero tot v0,
    fun W W' C c hc hW φ hφ hφ' s => ?_⟩
  set f : (w.adicCompletion K) → ℂ := fun x => φ fun _ => x with hf
  have sf : ArtinAllFieldsProofs.Z.IsLocalSchwartz w f :=
    ⟨hφ.comp_continuous (continuous_pi fun _ => continuous_id), hφ'.comp_homeomorph (Homeomorph.funUnique (Fin 1) (w.adicCompletion K)).symm⟩
  rw [LocalCorrespondence.RankinSelbergIntegralEqualRank, LocalCorrespondence.iwasawaIntegral₂, ArtinAllFieldsProofs.Z.zeta, ← tsum_mul_left, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun n => ?_
  set ϖ : (w.adicCompletion K) := (D.ϖ : (w.adicCompletion K)) ^ n with hϖ
  have vϖ : Valued.v ϖ = exp (-n) := by
    rw [hϖ, map_zpow₀, D.unif, ← exp_zsmul]; simp
  set P := (shell w n).indicator fun x => f x * quasiCharacterFun c x
  have sP : IsSchwartzWithLevels P := sc_part hc sf n
  set F : (w.adicCompletion K) → ℂ := fun u => P (ϖ * u)
  have sF : IsSchwartzWithLevels F := sP.comp_mul fun h => exp_ne_zero (vϖ.symm.trans (by rw [h, map_zero]))
  have eF : (shell w 0).indicator F = F := Set.indicator_eq_self.2 fun u hu => by
    have h := mem_shell.1 (Set.mem_of_indicator_ne_zero hu)
    rw [map_mul, vϖ] at h
    rw [mem_shell, neg_zero, exp_zero]
    exact mul_left_cancel₀ exp_ne_zero (h.trans (mul_one _).symm)
  have hm : mean w F = (nrm K w : ℂ) ^ n * mean w P := by
    rw [show mean w F = _ from mean_mul vϖ sP, vol_eq, neg_neg]
  have av := (average (D.dk 1) sF).2
  rw [eF, hm] at av
  set r : ℂ := C * (nrm K w : ℂ) ^ (-(n : ℂ) * s)
  refine Eq.trans (b := r * ∫ k, F (ent k) ∂D.dk 1) ?_ ?_
  · simp only [Equiv.funUnique_symm_apply, uniqueElim_const]
    rw [Finset.prod_eq_one (fun i _ => by simp), one_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have hx : ϖ * ent k ∈ shell w n := by
      rw [mem_shell, map_mul, vϖ, mem_shell.1 (ent_shell k), neg_zero, exp_zero, mul_one]
    have x0 := shell_ne hx
    have dm : (Matrix.diagonal (fun i : Fin 1 => ((D.ϖ ^ n : (w.adicCompletion K)ˣ) : (w.adicCompletion K))) * k.1.val) 0 0 = ϖ * ent k := by
      simp [Matrix.mul_apply, ϖ, ent]
    have dd : (Matrix.diagonal (fun i : Fin 1 => ((D.ϖ ^ n : (w.adicCompletion K)ˣ) : (w.adicCompletion K))) * k.1.val).det = ϖ * ent k :=
      (Matrix.det_fin_one _).trans dm
    unfold LocalCorrespondence.ev
    have dne : (Matrix.diagonal (fun i : Fin 1 => ((D.ϖ ^ n : (w.adicCompletion K)ˣ) : (w.adicCompletion K))) * k.1.val).det ≠ 0 := by rw [dd]; exact x0
    refine (dif_pos dne).trans ?_
    set g : (LocalCorrespondence.lf w).G 1 := Matrix.GeneralLinearGroup.mkOfDetNeZero _ dne
    have gd : Matrix.GeneralLinearGroup.det g = Units.mk0 (ϖ * ent k) x0 := Units.ext dd
    have gl : g.val (Fin.last 0) = fun _ => ϖ * ent k := funext fun i => by
      rw [Subsingleton.elim i 0]; exact dm
    show W g * W' g * φ (g.val (Fin.last 0)) * (‖g.val.det‖ : ℂ) ^ s = r * F (ent k)
    rw [hW, gd, gl, show g.val.det = ϖ * ent k from dd, norm_shell hx]
    simp only [F, P, Set.indicator_of_mem hx, quasiCharacterFun, dif_neg x0, f, r]
    rw [Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_intCast, ← Complex.cpow_mul]
    · push_cast; ring
    all_goals
      simp [Complex.mul_im, Complex.log_im, Complex.natCast_arg, Real.pi_pos, Real.pi_pos.le]
  · have q0 : (nrm K w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => (q_pos (w := w)).ne' (by simp [h])
    rw [show -(n : ℂ) * (s - 1) = -(n : ℂ) * s + (n : ℂ) by ring, Complex.cpow_add _ _ q0, Complex.cpow_intCast]
    simp only [r, neg_mul]
    field_simp
    linear_combination C * (nrm K w : ℂ) ^ (-((n : ℂ) * s)) * av

end ArtinAllFieldsLemmas.GLOneTateZetaIntegral

theorem ArtinAllFieldsProofs.Z.G.tateZeta_holds : ArtinAllFieldsProofs.Z.G.TateZeta := by
  unfold ArtinAllFieldsProofs.Z.G.TateZeta
  intro K _ _ w D
  obtain ⟨d, hd, h⟩ := ArtinAllFieldsLemmas.GLOneTateZetaIntegral.main D
  exact ⟨d, hd, fun W W' C c hc hW φ hφ hφ' => Eventually.of_forall (h W W' C c hc hW φ hφ hφ')⟩
