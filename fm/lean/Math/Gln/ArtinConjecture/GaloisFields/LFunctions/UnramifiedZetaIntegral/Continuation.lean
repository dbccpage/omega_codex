import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedZetaIntegral.PowerSeries
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
open NumberField Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.z6sph
open RankinSelbergTheory.SphericalWhittaker SymplecticTransfer

theorem inverse_LFactor_eq_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [WeilDeligneDictionary.pLE WeilDeligneDictionary.flat x M n V Φ s hΦ, WeilDeligneDictionary.pLE WeilDeligneDictionary.flat x M n U Φ s hΦ, ((WeilDeligneDictionary.pIso x M n).1 V U).1 h]

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (w : RamanujanSelberg.Pl K)

theorem det_pos (i : HermiteFormIndex N w) : 0 < ‖(hr i).val.det‖ := by
  rw [norm_det_hermiteForm]; have := residueCard_pos₃ w; positivity

theorem ser_cls (e : ℝ) (h : GL (Fin N) (w.adicCompletion K) → ℂ) (hh : ∀ k ∈ RamanujanSelberg.KO w N, ∀ g, h (g * k) = h g)
    (s : ℂ) (i : HermiteFormIndex N w) : ArtinGalois.HeckeEigenStandardLevel.ser w (RamanujanSelberg.KO w N) (ArtinGalois.HeckeEigenStandardLevel.intg w) e h s (cls w i) =
      h (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ ((e : ℂ) + s) := by
  obtain ⟨k, hk, hout⟩ := out_eq w (hr i)
  have hi : ∀ a b, ‖(hr i * k).val a b‖ ≤ 1 := by
    rw [Units.val_mul]; exact (her_hr i).int.mul (mem_integralGLSubgroup.1 hk).1
  have hdet : ‖(hr i * k).val.det‖ = ‖(hr i).val.det‖ := by
    rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, mul_one]
  have hD := det_pos w i
  unfold ArtinGalois.HeckeEigenStandardLevel.ser ArtinGalois.HeckeEigenStandardLevel.trm cls
  rw [hout, ArtinGalois.HeckeEigenStandardLevel.intg, if_pos hi, hdet, hh k ((SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL k).2 hk),
    Complex.ofReal_cpow hD.le, Complex.cpow_add _ _ (by exact_mod_cast hD.ne')]
  ring

theorem ser_zero (e : ℝ) (h : GL (Fin N) (w.adicCompletion K) → ℂ) (s : ℂ) (q : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N)
    (hq : q ∉ Set.range (cls w (n := N))) : ArtinGalois.HeckeEigenStandardLevel.ser w (RamanujanSelberg.KO w N) (ArtinGalois.HeckeEigenStandardLevel.intg w) e h s q = 0 := by
  unfold ArtinGalois.HeckeEigenStandardLevel.ser ArtinGalois.HeckeEigenStandardLevel.trm
  by_cases hi : ∀ a b, ‖q.out.val a b‖ ≤ 1
  · exfalso
    obtain ⟨i, hi'⟩ := exists_hermiteForm (v := w) (g := q.out) hi
    refine hq ⟨i, ?_⟩
    rw [cls, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
    exact (SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).2 hi'
  · rw [ArtinGalois.HeckeEigenStandardLevel.intg, if_neg hi]; simp

theorem cont (c : HermiteFormIndex N w → ℂ) (H : Polynomial ℂ) (e r : ℝ)
    (hc : ∀ i, ‖c i‖ ≤ ‖((qv w : ℂ) ^ (-(e : ℂ))) ^ dgr i‖)
    (hsum : Summable fun i : HermiteFormIndex N w => (qv w ^ (-r)) ^ dgr i) (M : ℝ)
    (hid : ∀ s : ℂ, M < s.re → r - e ≤ s.re →
      (∑' i, c i * ((qv w : ℂ) ^ (-s)) ^ dgr i) * H.eval ((qv w : ℂ) ^ (-s)) = 1)
    (s : ℂ) (hs : r < e + s.re) :
    HasSum (fun i => c i * ((qv w : ℂ) ^ (-s)) ^ dgr i) (H.eval ((qv w : ℂ) ^ (-s)))⁻¹ := by
  have q0 := residueCard_pos₃ w
  have q1 := one_lt_residueCard₇ w
  set R := qv w ^ (e - r) with hR
  have R0 : 0 < R := by positivity
  have summ : ∀ z : ℂ, ‖z‖ ≤ R → Summable fun i => ‖c i * z ^ dgr i‖ := fun z hz =>
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => by
      refine le_trans ?_ (coef_bd (e := e) (dgr i) hz)
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)) hsum
  set cf : ℕ → ℂ := fun d => ∑ i ∈ HermiteIndicesOfDegree w N d, c i with hcf
  have hps : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → Summable fun d => cf d * z ^ d := fun z _ hz =>
    (fib c z (summ z hz.le)).summable
  set M' := max M (r - e) with hM'
  have ρ0 : 0 < qv w ^ (-M') := by positivity
  have hid' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (∑' d, cf d * z ^ d) * H.eval z = Polynomial.eval z 1 := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (0 : ℂ) ρ0) {0}] with z hz
    have z0 : z ≠ 0 := hz.2
    have zl : ‖z‖ < qv w ^ (-M') := by simpa using hz.1
    obtain ⟨s', e1, e2⟩ := exists_s q1 z0
    have hre : M' < s'.re := by rw [e2]; exact re_gt q1 (norm_pos_iff.2 z0) zl
    have zR : ‖z‖ ≤ R := zl.le.trans (Real.rpow_le_rpow_of_exponent_le q1.le (by
      have := le_max_right M (r - e); rw [← hM'] at this; linarith))
    rw [(fib c z (summ z zR)).tsum_eq, Polynomial.eval_one, ← e1]
    exact hid s' (lt_of_le_of_lt (le_max_left _ _) hre) (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hre))
  set z := (qv w : ℂ) ^ (-s) with hz
  have hzn : ‖z‖ = qv w ^ (-s.re) := by rw [hz, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re]
  have zR : ‖z‖ < R := by rw [hzn, hR]; exact Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)
  have key := ArtinGaloisProofs.a5_x3.ps_ident cf R R0 H 1 hps hid' z zR
  rw [Polynomial.eval_one] at key
  have S := (summ z zR.le).of_norm
  rw [← eq_inv_of_mul_eq_one_left key, (fib c z (summ z zR.le)).tsum_eq]
  exact S.hasSum

end ArtinGaloisProofs.z6sph
