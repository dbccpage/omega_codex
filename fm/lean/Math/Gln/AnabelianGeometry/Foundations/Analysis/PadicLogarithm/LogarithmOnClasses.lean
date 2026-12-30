import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.OneUnitProducts
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem exists_logarithm_on_classes_bounded_torsion_ker (hN1 : N1) (l : ℕ) (K : Type) [NormedCommRing K] (C : Ce K) (hQ : C.IsScaledPrimeInvertible l) :
    ∃ L, C.Lo l L ∧ ∀ ρ < (1 : ℝ), ∃ (c : ℕ) (M : ℝ), ∀ g ∈ C.G ρ, ‖L g‖ ≤ M ∧ (L g = 0 → l ^ c • g = 0) := by
  obtain ⟨hp, ⟨i, hiA, hiB, hli⟩, hl⟩ := hQ
  have : IsUltrametricDist K := C.um.1
  have : CompleteSpace K := C.um.2.1
  have h1 : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hI : IsUnit (l : K) := IsUnit.of_mul_eq_one _ hli
  have hinv : Ring.inverse (l : K) = i := by
    calc Ring.inverse (l : K) = Ring.inverse (l : K) * ((l : K) * i) := by rw [hli, mul_one]
      _ = (Ring.inverse (l : K) * (l : K)) * i := by ring
      _ = i := by rw [Ring.inverse_mul_cancel _ hI, one_mul]
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0:ℝ) < l := by linarith
  obtain ⟨_, hN1b, hN1c⟩ := hN1 K C
  have hloh : ∀ u v : K, U1 u → U1 v → C.cl u = C.cl v → C.h (lo l u) = C.h (lo l v) := by
    intro u v hu hv hc
    obtain ⟨x, hxA, y, hyB, hx, hy, e⟩ := ((hN1b u v (oneUnit_isUnit_of_complete u hu) (oneUnit_isUnit_of_complete v hv)).2).1 hc
    have hxl : lo l x ∈ C.A := padicLogarithm_mem_closed_subring hp hl h1 hI C.A (subring_A_isClosed C) (hinv ▸ hiA) x hx hxA
    have hyl : lo l y ∈ C.B := padicLogarithm_mem_closed_subring hp hl h1 hI C.B C.um.2.2.2 (hinv ▸ hiB) y hy hyB
    rw [e, padicLogarithm_mul hp hl h1 hI (v * x) y (oneUnit_mul v x hv hx) hy, padicLogarithm_mul hp hl h1 hI v x hv hx,
      map_add, map_add, projH_apply_of_mem_A C _ hxl, projH_apply_of_mem_B C _ hyl, add_zero, add_zero]
  let L : C.Q → K := fun g => if hg : ∃ u, U1 u ∧ C.cl u = g then C.h (lo l hg.choose) else 0
  have hLo : C.Lo l L := by
    intro u hu
    have hex : ∃ w, U1 w ∧ C.cl w = C.cl u := ⟨u, hu, rfl⟩
    show (if hg : ∃ w, U1 w ∧ C.cl w = C.cl u then C.h (lo l hg.choose) else 0) = _
    rw [dif_pos hex]
    exact hloh _ _ hex.choose_spec.1 hu hex.choose_spec.2
  refine ⟨L, hLo, fun ρ hρ => ?_⟩
  set ρ' := max ρ 0 with hρ'd
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hGle : C.G ρ ≤ C.G ρ' := AddSubgroup.closure_mono (Set.image_mono (fun u hu => ⟨hu.1, hu.2.trans (le_max_left _ _)⟩))
  have hT : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ρ' ^ (k + 1)) atTop (nhds 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_self_mul_const_pow_of_lt_one hρ'0 hρ'1)
    simpa using this
  obtain ⟨M0, hM0⟩ := hT.bddAbove_range
  have hil : 1 / (l : ℝ) < 1 := by rw [div_lt_one hl0]; exact hl1
  set q0 := max (1 / (l : ℝ)) ρ' with hq0d
  have hq01 : q0 < 1 := max_lt hil hρ'1
  have hq00 : 0 ≤ q0 := le_trans hρ'0 (le_max_right _ _)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ((l : ℝ) ^ 2)⁻¹ by positivity) hq01
  have hdec : ∀ y : K, ‖y - 1‖ ≤ ρ' → ∀ n, ‖y ^ l ^ n - 1‖ ≤ q0 ^ n * ρ' := by
    intro y hy n
    have hs := norm_pow_prime_pow_succ_sub_one_le hp hl h1 y (hy.trans hρ'1.le)
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      refine (hs n).1.trans (max_le ?_ ?_)
      · calc ‖y ^ l ^ n - 1‖ / l = ‖y ^ l ^ n - 1‖ * (1 / l) := by ring
          _ ≤ (q0 ^ n * ρ') * q0 := mul_le_mul ih (le_max_left _ _) (by positivity) (by positivity)
          _ = q0 ^ (n + 1) * ρ' := by ring
      · calc ‖y ^ l ^ n - 1‖ ^ 2 = ‖y ^ l ^ n - 1‖ * ‖y ^ l ^ n - 1‖ := by ring
          _ ≤ (q0 ^ n * ρ') * q0 := mul_le_mul ih (((hs n).2.trans hy).trans (le_max_right _ _)) (norm_nonneg _) (by positivity)
          _ = q0 ^ (n + 1) * ρ' := by ring
  have hpowU : ∀ u : K, U1 u → ∀ m : ℕ, U1 (u ^ m) := by
    intro u hu m
    induction m with
    | zero => simp [U1]
    | succ m ih => rw [pow_succ]; exact oneUnit_mul _ _ ih hu
  have hlopow : ∀ u : K, U1 u → ∀ m : ℕ, lo l (u ^ m) = m • lo l u := by
    intro u hu m
    induction m with
    | zero => simp [padicLogarithm_one]
    | succ m ih => rw [pow_succ, padicLogarithm_mul hp hl h1 hI _ _ (hpowU u hu m) hu, ih, succ_nsmul]
  have hcl1 : C.cl 1 = 0 := by
    have h2 := (hN1b 1 1 isUnit_one isUnit_one).1
    rw [mul_one] at h2
    have h3 : C.cl 1 + C.cl 1 = C.cl 1 + 0 := by rw [add_zero]; exact h2.symm
    exact add_left_cancel h3
  have hclpow : ∀ u : K, IsUnit u → ∀ m : ℕ, C.cl (u ^ m) = m • C.cl u := by
    intro u hu m
    induction m with
    | zero => simp [hcl1]
    | succ m ih => rw [pow_succ, (hN1b _ _ (hu.pow m) hu).1, ih, succ_nsmul]
  refine ⟨c, max M0 0, fun g hg => ?_⟩
  obtain ⟨z, hzh, hz1, hzρ, rfl⟩ := ((hN1c ρ' hρ'0).1 g).1 (hGle hg)
  have hu : U1 (1 + z) := by unfold U1; simpa using hz1
  rw [hLo _ hu]
  refine ⟨?_, fun h0 => ?_⟩
  · refine (norm_projH_le_of_ultrametric C _).trans ?_
    have hs := hasSum_padicLogarithm_alternating hp hl h1 hI (1 + z) hu
    simp only [add_sub_cancel_left] at hs
    rw [← hs.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_max_right _ _) (fun k => ?_)
    have e : (-1 : K) ^ k = ((((-1 : ℤ) ^ k : ℤ)) : K) := by push_cast; ring
    rw [e]
    refine (norm_intCast_mul_le _ _).trans ((norm_logarithm_term_le hp hl h1 hI k z).trans ?_)
    refine le_trans ?_ (le_max_of_le_left (hM0 ⟨k, rfl⟩))
    show _ ≤ ((k : ℝ) + 1) * ρ' ^ (k + 1)
    gcongr
  · set w := (1 + z) ^ l ^ c with hw
    have hwb : ‖w - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
      have h5 := hdec (1 + z) (by simpa using hzρ) c
      have hq : q0 ^ c * ρ' ≤ q0 ^ c := by have := pow_nonneg hq00 c; nlinarith
      linarith [hc]
    have hwU : U1 w := by
      unfold U1; refine lt_of_le_of_lt hwb ?_
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hhw : C.h (lo l w) = 0 := by
      rw [hw, hlopow _ hu, map_nsmul, h0, smul_zero]
    have hmemG : C.cl w ∈ C.G ‖w - 1‖ := AddSubgroup.subset_closure ⟨w, ⟨hwU, le_rfl⟩, rfl⟩
    obtain ⟨z', hz'h, hz'1, hz'ρ, hcl⟩ := ((hN1c ‖w - 1‖ (norm_nonneg _)).1 (C.cl w)).1 hmemG
    have hu' : U1 (1 + z') := by unfold U1; simpa using hz'1
    have hh' : C.h (lo l (1 + z')) = 0 := by rw [hloh _ _ hu' hwU hcl.symm, hhw]
    have hz'b : ‖z'‖ ≤ ((l : ℝ) ^ 2)⁻¹ := hz'ρ.trans hwb
    have hφ := lipschitz_norm_padicLogarithm_sub_id_sub_le hp hl h1 hI z' 0 hz'b (by rw [norm_zero]; positivity)
    simp only [add_zero, padicLogarithm_one, sub_zero] at hφ
    have e2 : z' = -C.h (lo l (1 + z') - z') := by
      have h6 : C.h (lo l (1 + z') - z') = C.h (lo l (1 + z')) - C.h z' := map_sub _ _ _
      rw [h6, hh', hz'h]; ring
    have hz0 : z' = 0 := by
      have h3 : ‖z'‖ ≤ ‖z'‖ / l := by
        calc ‖z'‖ = ‖C.h (lo l (1 + z') - z')‖ := (congrArg norm e2).trans (norm_neg _)
          _ ≤ ‖lo l (1 + z') - z'‖ := norm_projH_le_of_ultrametric C _
          _ ≤ ‖z'‖ / l := hφ
      have h7 : ‖z'‖ ≤ 0 := by
        by_contra hcn; push Not at hcn
        have := div_lt_self hcn hl1; linarith
      exact norm_le_zero_iff.1 h7
    rw [← hclpow _ (oneUnit_isUnit_of_complete _ hu), ← hw, hcl, hz0, add_zero, hcl1]
end PadicSections.G.LocalCurveModels
