import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.ShiftStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.FunctionalEquation
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
open ArtinAllFieldsProofs.Z (nrm mean shell far nearNeg)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
namespace ArtinAllFieldsLemmas.GammaFactorShift
open ArtinAllFieldsLemmas.TateLocalFunctionalEquation

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

theorem eq_one_of_near {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 / 2) : z = 1 := by
  by_contra hz
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hk : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖z - 1‖ ≤ ‖z ^ 2 ^ j - 1‖ := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : z ^ 2 ^ (j + 1) - 1 = (z ^ 2 ^ j - 1) * ((z ^ 2 ^ j - 1) + 2) := by rw [pow_succ 2 j, pow_mul]; ring
      have b : (3 / 2 : ℝ) ≤ ‖(z ^ 2 ^ j - 1) + 2‖ := by
        have t := norm_sub_le ((z ^ 2 ^ j - 1) + 2) (z ^ 2 ^ j - 1)
        rw [add_sub_cancel_left] at t
        norm_num at t
        linarith [h (2 ^ j)]
      rw [e, norm_mul, pow_succ, mul_right_comm]
      exact mul_le_mul ih b (by norm_num) (norm_nonneg _)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((1 / 2) / ‖z - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ hp] at hj
  linarith [hk j, h (2 ^ j)]

theorem locConst {c : (w.adicCompletion K)ˣ →* ℂˣ} (hc : Continuous c) : IsLocallyConstant c := by
  have hf : Continuous fun u => (c u : ℂ) := Units.continuous_val.comp hc
  have hn : (fun u => (c u : ℂ)) ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 (1 : (w.adicCompletion K)ˣ) :=
    hf.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (1 : ℂ) (ε := 1 / 2) (by norm_num))
  rw [Units.isEmbedding_val₀.nhds_eq_comap, mem_comap] at hn
  obtain ⟨U, hU, hUs⟩ := hn
  have hU' : (fun y => 1 + y) ⁻¹' U ∈ 𝓝 (0 : w.adicCompletion K) :=
    (continuous_const_add 1).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨m, hm⟩ := exists_B_subset hU'
  have ho : IsOpen (c.ker : Set (w.adicCompletion K)ˣ) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
      (((isOpen_B (max m 0)).preimage (Units.continuous_val.sub continuous_const)).mem_nhds
        (show ((1 : (w.adicCompletion K)ˣ) : w.adicCompletion K) - 1 ∈ B w (max m 0) by simp)) fun u hu => ?_)
    refine Units.ext (eq_one_of_near fun k => ?_)
    have hk : ∀ k : ℕ, ((u ^ k : (w.adicCompletion K)ˣ) : w.adicCompletion K) - 1 ∈ B w (max m 0) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hu' : (u : w.adicCompletion K) - 1 ∈ B w (max m 0) := hu
        have e : ((u ^ (k + 1) : (w.adicCompletion K)ˣ) : w.adicCompletion K) - 1
            = (((u ^ k : (w.adicCompletion K)ˣ) : w.adicCompletion K) - 1) * ((u : w.adicCompletion K) - 1)
              + (((u ^ k : (w.adicCompletion K)ˣ) : w.adicCompletion K) - 1) + ((u : w.adicCompletion K) - 1) := by
          rw [pow_succ, Units.val_mul]; ring
        rw [e]
        exact add_mem (add_mem (B_mono (by omega) (B_mul ih hu')) ih) hu'
    have hU'' : u ^ k ∈ Units.val ⁻¹' U := by
      have := hm (B_mono (le_max_left m 0) (hk k))
      simpa using this
    have := hUs hU''
    simpa [dist_eq_norm] using this
  refine IsLocallyConstant.iff_exists_open _ |>.2 fun g => ⟨(fun u => g⁻¹ * u) ⁻¹' c.ker,
    ho.preimage (continuous_const_mul _), by simp, fun u hu => ?_⟩
  have : g⁻¹ * u ∈ c.ker := hu
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

theorem norm_exp {x : w.adicCompletion K} {n : ℤ} (h : Valued.v x = exp (-n)) : ‖x‖ = (nrm K w : ℝ) ^ (-n) := by
  rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
  simp [nrm]
  rw [← zpow_neg]
  rfl

variable {c c' : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ} {r : ℝ}

def Shift (c c' : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ) (r : ℝ) : Prop :=
  ∀ u, (c' u : ℂ) = c u * (‖(u : w.adicCompletion K)‖ : ℂ) ^ (-r : ℂ)

theorem Shift.inv (h : Shift c c' r) : Shift c⁻¹ c'⁻¹ (-r) := fun u => by
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h u]
  rw [mul_inv, ← Complex.cpow_neg, Complex.ofReal_neg]

theorem zeta_shift (hc : IsLocallyConstant c) (h : Shift c c' r) {φ : w.adicCompletion K → ℂ} (hφ : IsSchwartzWithLevels φ) (s : ℂ) :
    ArtinAllFieldsProofs.Z.zeta w φ (quasiCharacterFun c') (s + r) = ArtinAllFieldsProofs.Z.zeta w φ (quasiCharacterFun c) s := by
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  refine tsum_congr fun n => ?_
  have e : ((shell w n).indicator fun x => φ x * quasiCharacterFun c' x) = (nrm K w : ℂ) ^ ((n : ℂ) * r) • sh c φ n := by
    funext x
    rw [Pi.smul_apply, sh, Set.indicator_apply, Set.indicator_apply, smul_eq_mul]
    split_ifs with hx
    · have x0 : x ≠ 0 := fun e => exp_ne_zero ((mem_shell.1 hx).symm.trans (by rw [e, map_zero]))
      have q : ((‖x‖ : ℝ) : ℂ) ^ (-r : ℂ) = (nrm K w : ℂ) ^ ((n : ℂ) * r) := by
        rw [norm_exp (mem_shell.1 hx), ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (by positivity)]
        push_cast; ring_nf
      rw [quasiCharacterFun, quasiCharacterFun, dif_neg x0, dif_neg x0, h, Units.val_mk0, q]
      ring
    · rw [mul_zero]
  rw [e, mean_smul _ (sc_sh hM1 hM hφ n), ← mul_assoc, ← Complex.cpow_add _ _ q_ne]
  rw [sh]
  congr 2
  ring

theorem tendsto_far (r : ℝ) : Tendsto (fun s : ℂ => s - r) far far := by
  refine tendsto_comap_iff.2 ((tendsto_atTop_add_const_right atTop (-r) tendsto_id).comp tendsto_comap |>.congr fun s => ?_)
  simp [sub_eq_add_neg]

theorem tendsto_near (r : ℝ) : Tendsto (fun s : ℂ => s - r) nearNeg nearNeg := by
  refine tendsto_comap_iff.2 ((tendsto_atBot_add_const_right atBot (-r) tendsto_id).comp tendsto_comap |>.congr fun s => ?_)
  simp [sub_eq_add_neg]

def sub (a : ℂ) (R : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) (R.num.comp (Polynomial.C a * Polynomial.X)) *
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) (R.denom.comp (Polynomial.C a * Polynomial.X)))⁻¹

theorem ev_alg (P : Polynomial ℂ) (s : ℂ) : ev w (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) s = P.eval (X w s) := by
  simp [ev, RatFunc.eval]

theorem ev_subst {l : Filter ℂ} (hl : Avoid w l) (R : RatFunc ℂ) (r : ℝ) :
    ∀ᶠ s in l, ev w (sub ((nrm K w : ℂ) ^ (r : ℂ)) R) s = ev w R (s - r) := by
  unfold sub
  filter_upwards [ev_mul hl (algebraMap (Polynomial ℂ) (RatFunc ℂ) (R.num.comp (Polynomial.C ((nrm K w : ℂ) ^ (r : ℂ)) * Polynomial.X)))
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (R.denom.comp (Polynomial.C ((nrm K w : ℂ) ^ (r : ℂ)) * Polynomial.X)))⁻¹,
    ev_inv hl (algebraMap (Polynomial ℂ) (RatFunc ℂ) (R.denom.comp (Polynomial.C ((nrm K w : ℂ) ^ (r : ℂ)) * Polynomial.X)))] with s a b
  have e : X w (s - r) = (nrm K w : ℂ) ^ (r : ℂ) * X w s := by
    rw [X, X, ← Complex.cpow_add _ _ q_ne]; congr 1; ring
  rw [a, b, ev_alg, ev_alg, ev, RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, e]
  simp [div_eq_mul_inv]

theorem isGamma_shift (hc : IsLocallyConstant c) (h : Shift c c' r) {R : RatFunc ℂ} (hR : ArtinAllFieldsProofs.Z.IsGamma w (quasiCharacterFun c) R) :
    ArtinAllFieldsProofs.Z.IsGamma w (quasiCharacterFun c') (sub ((nrm K w : ℂ) ^ (r : ℂ)) R) := by
  intro φ hφ
  obtain ⟨A, B', hA, hB, rfl⟩ := hR φ hφ
  have hci : IsLocallyConstant (c⁻¹ : (w.adicCompletion K)ˣ →* ℂˣ) := hc.comp (·⁻¹)
  have fi : ∀ d : (w.adicCompletion K)ˣ →* ℂˣ, (fun x => (quasiCharacterFun d x)⁻¹) = quasiCharacterFun d⁻¹ := fun d => funext fun x => quasiCharacterFun_inv d x
  refine ⟨sub ((nrm K w : ℂ) ^ (r : ℂ)) A, _, ?_, ?_, rfl⟩
  · filter_upwards [(tendsto_far r).eventually hA, ev_subst (avoid_far (w := w)) A r] with s a b
    refine Eq.trans ?_ b.symm
    rw [← show s - (r : ℂ) + r = s by ring, zeta_shift hc h (IsSchwartzWithLevels.isSchwartzWithLevels_of_schwartz hφ)]
    simpa [ev, X] using a
  · filter_upwards [(tendsto_near r).eventually hB, ev_mul (avoid_near (w := w)) (sub ((nrm K w : ℂ) ^ (r : ℂ)) R) (sub ((nrm K w : ℂ) ^ (r : ℂ)) A),
      ev_subst (avoid_near (w := w)) A r, ev_subst (avoid_near (w := w)) R r,
      (tendsto_near r).eventually (ev_mul (avoid_near (w := w)) R A)] with s a m b b' m'
    refine Eq.trans ?_ (m.trans (by rw [b, b', ← m'])).symm
    rw [fi] at a ⊢
    rw [show (1 : ℂ) - s = (1 - (s - r)) + ((-r : ℝ) : ℂ) by push_cast; ring,
      zeta_shift hci h.inv (sc_fourier (IsSchwartzWithLevels.isSchwartzWithLevels_of_schwartz hφ))]
    exact a

theorem gamma_shift (hc : IsLocallyConstant c) (hc' : IsLocallyConstant c') (h : Shift c c' r) :
    ∀ᶠ s in far, ArtinAllFieldsProofs.Z.gamma w (quasiCharacterFun c') (s + r) = ArtinAllFieldsProofs.Z.gamma w (quasiCharacterFun c) s := by
  obtain ⟨R, -, hR⟩ := (ArtinAllFieldsProofs.Z.X.headTateFE_holds K w c hc).1
  have hR' := isGamma_shift hc h hR
  have e₁ : Classical.epsilon (ArtinAllFieldsProofs.Z.IsGamma w (quasiCharacterFun c)) = R :=
    (ArtinAllFieldsProofs.Z.X.headTateFE_holds K w c hc).2 _ _ (Classical.epsilon_spec ⟨R, hR⟩) hR
  have e₂ : Classical.epsilon (ArtinAllFieldsProofs.Z.IsGamma w (quasiCharacterFun c')) = sub ((nrm K w : ℂ) ^ (r : ℂ)) R :=
    (ArtinAllFieldsProofs.Z.X.headTateFE_holds K w c' hc').2 _ _ (Classical.epsilon_spec ⟨_, hR'⟩) hR'
  have t : Tendsto (fun s : ℂ => s + r) far far := by simpa using tendsto_far (-r)
  filter_upwards [t.eventually (ev_subst (avoid_far (w := w)) R r)] with s hs
  rw [ArtinAllFieldsProofs.Z.gamma, ArtinAllFieldsProofs.Z.gamma, e₁, e₂]
  simpa [ev, X] using hs

end ArtinAllFieldsLemmas.GammaFactorShift

open ArtinAllFieldsLemmas.GammaFactorShift in
theorem ArtinAllFieldsProofs.Z.G.gammaShift_holds : ArtinAllFieldsProofs.Z.G.GammaShift := by
  unfold ArtinAllFieldsProofs.Z.G.GammaShift
  intro K _ _ η r w
  refine gamma_shift (locConst (η.loc_cont w)) (locConst (AutomorphicRepresentationsGL.Hecke.loc_cont _ w)) fun u => ?_
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]
  show (η.χ _ : ℂ) * (AutomorphicRepresentationsGL.abI _ : ℂ) ^ (-r : ℂ) = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
