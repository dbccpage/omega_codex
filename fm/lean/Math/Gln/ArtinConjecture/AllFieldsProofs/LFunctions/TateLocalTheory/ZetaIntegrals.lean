import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.FourierTransform
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.RationalFunctions
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
open ArtinAllFieldsProofs.Z (mean nrm localAdditiveCharacter shell far nearNeg)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
namespace ArtinAllFieldsLemmas.TateLocalFunctionalEquation

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}


variable (c : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ)

def sh (f : (w.adicCompletion K) → ℂ) (n : ℤ) : (w.adicCompletion K) → ℂ := (shell w n).indicator fun x => f x * quasiCharacterFun c x

def T (f : (w.adicCompletion K) → ℂ) (n : ℤ) : ℂ := mean w (sh c f n)

theorem mem_shell {n : ℤ} {x : (w.adicCompletion K)} : x ∈ shell w n ↔ Valued.v x = exp (-n) := Iff.rfl

theorem sh_apply (f : (w.adicCompletion K) → ℂ) (n : ℤ) (x : (w.adicCompletion K)) :
    sh c f n x = if Valued.v x = exp (-n) then f x * quasiCharacterFun c x else 0 := by
  rw [sh, Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl

variable {c} {M : ℤ} (hM1 : 1 ≤ M) (hM : ∀ y ∈ B w M, quasiCharacterFun c (1 + y) = 1)

include hM1 hM

theorem shell_stable {n N : ℤ} (hN : n + M ≤ N) {x y : (w.adicCompletion K)} (hx : Valued.v x = exp (-n)) (hy : y ∈ B w N) :
    Valued.v (x + y) = exp (-n) ∧ quasiCharacterFun c (x + y) = quasiCharacterFun c x := by
  have x0 : x ≠ 0 := fun h => exp_ne_zero ((hx.symm.trans (by rw [h, map_zero])) : exp (-n) = 0)
  have h1 : x⁻¹ * y ∈ B w (N - n) := (mem_B_iff_mul (x := x⁻¹ * y) hx).1 (by rwa [mul_inv_cancel_left₀ x0])
  have e : x + y = x * (1 + x⁻¹ * y) := by rw [mul_add, mul_one, mul_inv_cancel_left₀ x0]
  refine ⟨?_, by rw [e, quasiCharacterFun_mul, hM _ (B_mono (by omega) h1), mul_one]⟩
  have h1' : x⁻¹ * y ∈ B w 1 := B_mono (by omega) h1
  rw [e, map_mul, hx, Valuation.map_one_add_of_lt, mul_one]
  exact lt_of_le_of_lt (mem_B.1 h1') (by rw [← exp_zero, exp_lt_exp]; omega)

theorem inv_sh {f : (w.adicCompletion K) → ℂ} {m : ℤ} (hf : Inv m f) (n : ℤ) : Inv (max m (n + M)) (sh c f n) := fun x y hy => by
  rw [sh_apply, sh_apply]
  by_cases hx : Valued.v x = exp (-n)
  · obtain ⟨a, b⟩ := shell_stable hM1 hM (le_max_right m (n + M)) hx hy
    rw [if_pos a, if_pos hx, b, (hf.mono (le_max_left _ _)) x y hy]
  · rw [if_neg hx, if_neg fun h => hx ?_]
    have := (shell_stable hM1 hM (le_max_right m (n + M)) h (neg_mem hy)).1
    rwa [add_neg_cancel_right] at this

theorem sc_sh {f : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) (n : ℤ) : IsSchwartzWithLevels (sh c f n) := by
  obtain ⟨⟨m, hm⟩, L, hL⟩ := hf
  exact ⟨⟨_, inv_sh hM1 hM hm n⟩, n, fun x hx => by
    rw [sh_apply] at hx
    exact le_of_eq (of_not_not fun h => hx (if_neg h))⟩

theorem T_add {f g : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) (hg : IsSchwartzWithLevels g) (n : ℤ) : T c (f + g) n = T c f n + T c g n := by
  rw [T, T, T, ← mean_add (sc_sh hM1 hM hf n) (sc_sh hM1 hM hg n)]
  congr 1; funext x
  simp only [sh_apply, Pi.add_apply]
  split_ifs <;> ring

theorem T_smul {f : (w.adicCompletion K) → ℂ} (a : ℂ) (hf : IsSchwartzWithLevels f) (n : ℤ) : T c (a • f) n = a * T c f n := by
  rw [T, T, ← mean_smul a (sc_sh hM1 hM hf n)]
  congr 1; funext x
  simp only [sh_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

omit hM1 hM in
theorem T_eq_zero {f : (w.adicCompletion K) → ℂ} {n : ℤ} (h : ∀ x, Valued.v x = exp (-n) → f x = 0) : T c f n = 0 := by
  rw [T, show sh c f n = 0 from funext fun x => ?_, mean_zero]
  rw [sh_apply]
  split_ifs with hx
  · rw [h x hx, zero_mul]; rfl
  · rfl

theorem T_succ {f : (w.adicCompletion K) → ℂ} {m : ℤ} (hf : IsSchwartzWithLevels f) (hm : Inv m f) {n : ℤ} (hn : m ≤ n) :
    T c f (n + 1) = (nrm K w : ℂ)⁻¹ * quasiCharacterFun c (pw w 1) * T c f n := by
  have h1 := mean_mul (valued_uniformiser_zpow (w := w) 1) (sc_sh hM1 hM hf (n + 1))
  have e : (fun x => sh c f (n + 1) (pw w 1 * x)) = quasiCharacterFun c (pw w 1) • sh c f n := by
    funext x
    have hv : Valued.v (pw w 1 * x) = exp (-(n + 1)) ↔ Valued.v x = exp (-n) := by
      rw [map_mul, valued_uniformiser_zpow, show -(n + 1) = -1 + -n by ring, exp_add]
      exact mul_right_inj' exp_ne_zero
    simp only [sh_apply, Pi.smul_apply, smul_eq_mul, hv, quasiCharacterFun_mul]
    split_ifs with hx
    · have a := hm 0 x (B_mono hn hx.le)
      have b := hm 0 (pw w 1 * x) (B_mono (le_trans hn (by omega : n ≤ 1 + n)) (B_mul (valued_uniformiser_zpow (w := w) 1).le hx.le))
      simp only [zero_add] at a b
      rw [a, b]; ring
    · ring
  rw [e, mean_smul _ (sc_sh hM1 hM hf n), vol_eq] at h1
  simp only [neg_neg, zpow_one] at h1
  rw [T, T, mul_assoc, h1, inv_mul_cancel_left₀ q_ne]

theorem T_series {f : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) : ∃ (a b : ℤ) (r : ℂ),
    (∀ n < a, T c f n = 0) ∧ ∀ n ≥ b, T c f (n + 1) = r * T c f n := by
  obtain ⟨⟨m, hm⟩, L, hL⟩ := id hf
  refine ⟨L, m, _, fun n hn => T_eq_zero fun x hx => ?_, fun n hn => T_succ hM1 hM hf hm hn⟩
  by_contra h
  have := mem_B.1 (hL x h)
  rw [hx, exp_le_exp] at this
  omega

theorem T_dil {f : (w.adicCompletion K) → ℂ} {a : (w.adicCompletion K)} {v : ℤ} (hv : Valued.v a = exp (-v)) (hf : IsSchwartzWithLevels f) (n : ℤ) :
    T c (fun x => f (a⁻¹ * x)) n = (nrm K w : ℂ) ^ (-v) * quasiCharacterFun c a * T c f (n - v) := by
  have a0 : a ≠ 0 := fun h => exp_ne_zero ((hv.symm.trans (by rw [h, map_zero])) : exp (-v) = 0)
  have h1 := mean_mul hv (sc_sh hM1 hM (hf.comp_mul (inv_ne_zero a0)) n)
  have e : (fun x => sh c (fun x => f (a⁻¹ * x)) n (a * x)) = quasiCharacterFun c a • sh c f (n - v) := by
    funext x
    have hv' : Valued.v (a * x) = exp (-n) ↔ Valued.v x = exp (-(n - v)) := by
      rw [map_mul, hv, show -n = -v + -(n - v) by ring, exp_add]
      exact mul_right_inj' exp_ne_zero
    simp only [sh_apply, Pi.smul_apply, smul_eq_mul, hv', quasiCharacterFun_mul, inv_mul_cancel_left₀ a0]
    split_ifs <;> ring
  rw [e, mean_smul _ (sc_sh hM1 hM hf (n - v)), vol_eq, neg_neg] at h1
  rw [T, T, mul_assoc, h1, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ q_ne)]

omit hM1 hM

theorem sc_fourier {f : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) : IsSchwartzWithLevels (ArtinAllFieldsProofs.Z.fourier w f) := by
  obtain ⟨d, hd, hd'⟩ := exists_cond w
  obtain ⟨⟨n, hn⟩, -⟩ := id hf
  refine (induct (P := fun g => IsSchwartzWithLevels g ∧ IsSchwartzWithLevels (ArtinAllFieldsProofs.Z.fourier w g)) hf hn ⟨IsSchwartzWithLevels.zero, ?_⟩ ?_ ?_).2
  · have h : ArtinAllFieldsProofs.Z.fourier w (0 : (w.adicCompletion K) → ℂ) = 0 := by simpa using fourier_smul (w := w) 0 IsSchwartzWithLevels.zero
    rw [h]; exact IsSchwartzWithLevels.zero
  · rintro g k ⟨a, a'⟩ ⟨b, b'⟩
    exact ⟨a.add b, by rw [fourier_add a b]; exact a'.add b'⟩
  · intro a _
    refine ⟨(sc_e a n).smul _, ?_⟩
    rw [fourier_smul _ (sc_e a n), fourier_e hd hd']
    exact ((sc_psi (sc_e 0 (d - n)) a).smul (sd w * vol w n)).smul _

theorem fourier_dil {f : (w.adicCompletion K) → ℂ} {a : (w.adicCompletion K)} {v : ℤ} (hv : Valued.v a = exp (-v)) (hf : IsSchwartzWithLevels f) :
    ArtinAllFieldsProofs.Z.fourier w (fun x => f (a⁻¹ * x)) = (nrm K w : ℂ) ^ (-v) • fun u => ArtinAllFieldsProofs.Z.fourier w f (a * u) := by
  have a0 : a ≠ 0 := fun h => exp_ne_zero ((hv.symm.trans (by rw [h, map_zero])) : exp (-v) = 0)
  funext u
  have h1 := mean_mul hv (sc_psi (hf.comp_mul (inv_ne_zero a0)) u)
  simp only [inv_mul_cancel_left₀ a0, vol_eq, neg_neg] at h1
  simp only [ArtinAllFieldsProofs.Z.fourier, Pi.smul_apply, smul_eq_mul, show ∀ x : (w.adicCompletion K), a * u * x = u * (a * x) from fun x => by ring]
  rw [h1, mul_left_comm, ← mul_assoc ((nrm K w : ℂ) ^ (-v)), ← zpow_add₀ q_ne, neg_add_cancel, zpow_zero, one_mul]

def term (c : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ) (f : (w.adicCompletion K) → ℂ) (z : ℂ) (n : ℤ) : ℂ := T c f n * z ^ n

def zF (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (s : ℂ) : ℂ := (nrm K w : ℂ) * X w s

def zN (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (s : ℂ) : ℂ := (X w s)⁻¹

theorem X_ne (s : ℂ) : X w s ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl q_ne)

structure Rel (c : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ) (f : (w.adicCompletion K) → ℂ) (A A' : RatFunc ℂ) : Prop where
  sc : IsSchwartzWithLevels f
  far : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, HasSum (term c f (zF w s)) (ev w A s)
  near : ∀ᶠ s in ArtinAllFieldsProofs.Z.nearNeg, HasSum (term c⁻¹ (ArtinAllFieldsProofs.Z.fourier w f) (zN w s)) (ev w A' s)

theorem Rel.unique {f : (w.adicCompletion K) → ℂ} {A A' C C' : RatFunc ℂ} (h : Rel c f A A') (h' : Rel c f C C') : A = C ∧ A' = C' := by
  have := far_neBot
  have := near_neBot
  exact ⟨ev_inj (avoid_far (w := w)) ((h.far.and h'.far).mono fun s x => x.1.unique x.2),
    ev_inj (avoid_near (w := w)) ((h.near.and h'.near).mono fun s x => x.1.unique x.2)⟩

theorem norm_X (s : ℂ) : ‖X w s‖ = (nrm K w : ℝ) ^ (-s.re) := by
  rw [X, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans nrm_one_lt)]; simp

theorem tendsto_zetaVariable_far : Tendsto (zF w) ArtinAllFieldsProofs.Z.far (𝓝 0) := by
  have q1 : (1 : ℝ) < nrm K w := by exact_mod_cast nrm_one_lt
  have h : Tendsto (X w) ArtinAllFieldsProofs.Z.far (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by
    simp only [norm_X, Real.rpow_neg (zero_le_one.trans q1.le)]
    exact ((tendsto_rpow_atTop_of_base_gt_one _ q1).comp tendsto_comap).inv_tendsto_atTop)
  have h2 := h.const_mul (nrm K w : ℂ)
  rw [mul_zero] at h2
  exact h2

theorem tendsto_zetaVariable_nearNeg : Tendsto (zN w) ArtinAllFieldsProofs.Z.nearNeg (𝓝 0) := by
  have q1 : (1 : ℝ) < nrm K w := by exact_mod_cast nrm_one_lt
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simp only [zN, norm_inv, norm_X, Real.rpow_neg (zero_le_one.trans q1.le), inv_inv]
  exact (tendsto_rpow_atBot_of_base_gt_one _ q1).comp tendsto_comap

theorem exists_rel (hc : IsLocallyConstant c) {f : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) : ∃ A A', Rel c f A A' := by
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  have hM' : ∀ y ∈ B w M, quasiCharacterFun c⁻¹ (1 + y) = 1 := fun y hy => by rw [← quasiCharacterFun_inv, hM y hy, inv_one]
  obtain ⟨a, b, r, ha, hb⟩ := T_series hM1 hM hf
  obtain ⟨a', b', r', ha', hb'⟩ := T_series hM1 hM' (sc_fourier hf)
  obtain ⟨A, hA⟩ := exists_series (avoid_far (w := w)) (zF w) (RatFunc.C (nrm K w : ℂ) * RatFunc.X)
    ((ev_mul (avoid_far (w := w)) _ _).mono fun s h => by rw [h, ev_C, ev_X]; rfl)
    (fun s => mul_ne_zero q_ne (X_ne s)) tendsto_zetaVariable_far _ a b r ha hb
  obtain ⟨A', hA'⟩ := exists_series (avoid_near (w := w)) (zN w) (RatFunc.X)⁻¹
    ((ev_inv (avoid_near (w := w)) _).mono fun s h => by rw [h, ev_X]; rfl)
    (fun s => inv_ne_zero (X_ne s)) tendsto_zetaVariable_nearNeg _ a' b' r' ha' hb'
  exact ⟨A, A', hf, hA, hA'⟩

variable (hc : IsLocallyConstant c)
include hc

theorem Rel.add {f g : (w.adicCompletion K) → ℂ} {A A' C C' : RatFunc ℂ} (h : Rel c f A A') (h' : Rel c g C C') :
    Rel c (f + g) (A + C) (A' + C') := by
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  have hM' : ∀ y ∈ B w M, quasiCharacterFun c⁻¹ (1 + y) = 1 := fun y hy => by rw [← quasiCharacterFun_inv, hM y hy, inv_one]
  refine ⟨h.sc.add h'.sc, ?_, ?_⟩
  · filter_upwards [h.far, h'.far, ev_add (avoid_far (w := w)) A C] with s a b e
    rw [e]
    exact (a.add b).congr_fun fun n => by simp only [term, T_add hM1 hM h.sc h'.sc]; ring
  · filter_upwards [h.near, h'.near, ev_add (avoid_near (w := w)) A' C'] with s a b e
    rw [e]
    exact (a.add b).congr_fun fun n => by
      simp only [term, fourier_add h.sc h'.sc, T_add hM1 hM' (sc_fourier h.sc) (sc_fourier h'.sc)]; ring

theorem Rel.smul {f : (w.adicCompletion K) → ℂ} {A A' : RatFunc ℂ} (a : ℂ) (h : Rel c f A A') :
    Rel c (a • f) (RatFunc.C a * A) (RatFunc.C a * A') := by
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  have hM' : ∀ y ∈ B w M, quasiCharacterFun c⁻¹ (1 + y) = 1 := fun y hy => by rw [← quasiCharacterFun_inv, hM y hy, inv_one]
  refine ⟨h.sc.smul a, ?_, ?_⟩
  · filter_upwards [h.far, ev_mul (avoid_far (w := w)) (RatFunc.C a) A] with s x e
    rw [e, ev_C]
    exact (x.mul_left a).congr_fun fun n => by simp only [term, T_smul hM1 hM a h.sc]; ring
  · filter_upwards [h.near, ev_mul (avoid_near (w := w)) (RatFunc.C a) A'] with s x e
    rw [e, ev_C]
    exact (x.mul_left a).congr_fun fun n => by
      simp only [term, fourier_smul a h.sc, T_smul hM1 hM' a (sc_fourier h.sc)]; ring

theorem Rel.dil {f : (w.adicCompletion K) → ℂ} {A A' : RatFunc ℂ} {a : (w.adicCompletion K)} {v : ℤ} (hv : Valued.v a = exp (-v)) (h : Rel c f A A') :
    Rel c (fun x => f (a⁻¹ * x)) (RatFunc.C (quasiCharacterFun c a) * RatFunc.X ^ v * A)
      (RatFunc.C (quasiCharacterFun c a) * RatFunc.X ^ v * A') := by
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  have hM' : ∀ y ∈ B w M, quasiCharacterFun c⁻¹ (1 + y) = 1 := fun y hy => by rw [← quasiCharacterFun_inv, hM y hy, inv_one]
  have a0 : a ≠ 0 := fun h => exp_ne_zero ((hv.symm.trans (by rw [h, map_zero])) : exp (-v) = 0)
  refine ⟨h.sc.comp_mul (inv_ne_zero a0), ?_, ?_⟩
  · filter_upwards [h.far, ev_mul (avoid_far (w := w)) (RatFunc.C (quasiCharacterFun c a) * RatFunc.X ^ v) A,
      ev_mul (avoid_far (w := w)) (RatFunc.C (quasiCharacterFun c a)) (RatFunc.X ^ v), ev_zpow (avoid_far (w := w)) RatFunc.X v] with s x e1 e2 e3
    rw [e1, e2, e3, ev_C, ev_X]
    refine (((Equiv.subRight v).hasSum_iff).2 x |>.mul_left (quasiCharacterFun c a * X w s ^ v)).congr_fun fun n => ?_
    simp only [term, Function.comp_apply, Equiv.subRight_apply, T_dil hM1 hM hv h.sc]
    rw [zpow_sub₀ (show zF w s ≠ 0 from mul_ne_zero q_ne (X_ne s)), show zF w s ^ v = (nrm K w : ℂ) ^ v * X w s ^ v from mul_zpow _ _ _, zpow_neg]
    field_simp [X_ne, zpow_ne_zero, q_ne]
  · filter_upwards [h.near, ev_mul (avoid_near (w := w)) (RatFunc.C (quasiCharacterFun c a) * RatFunc.X ^ v) A',
      ev_mul (avoid_near (w := w)) (RatFunc.C (quasiCharacterFun c a)) (RatFunc.X ^ v), ev_zpow (avoid_near (w := w)) RatFunc.X v] with s x e1 e2 e3
    rw [e1, e2, e3, ev_C, ev_X]
    refine (((Equiv.addRight v).hasSum_iff).2 x |>.mul_left (quasiCharacterFun c a * X w s ^ v)).congr_fun fun n => ?_
    have hv' : Valued.v a⁻¹ = exp (-(-v)) := by rw [map_inv₀, hv, WithZero.exp_neg (-v)]
    have hd := T_dil (c := c⁻¹) hM1 hM' hv' (sc_fourier h.sc) n
    rw [inv_inv, sub_neg_eq_add, neg_neg, ← quasiCharacterFun_inv, ← quasiCharacterFun_eq_inv_inv c a0] at hd
    simp only [term, Function.comp_apply, Equiv.coe_addRight, fourier_dil hv h.sc]
    rw [T_smul hM1 hM' _ ((sc_fourier h.sc).comp_mul a0), hd, zpow_add₀ (show zN w s ≠ 0 from inv_ne_zero (X_ne s)),
      show zN w s ^ v = (X w s ^ v)⁻¹ from inv_zpow _ _, zpow_neg]
    field_simp [X_ne, zpow_ne_zero, q_ne]
    rw [div_eq_iff (zpow_ne_zero _ q_ne)]; ring

end ArtinAllFieldsLemmas.TateLocalFunctionalEquation
