import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.ZetaIntegrals
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
open ArtinAllFieldsProofs.Z (mean nrm localAdditiveCharacter)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
namespace ArtinAllFieldsLemmas.TateLocalFunctionalEquation

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}
variable {c : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ}

theorem v_one : Valued.v (1 : w.adicCompletion K) = exp (-0 : ℤ) := by simp

theorem T_e_one {M : ℤ} (hM1 : 1 ≤ M) (hM : ∀ y ∈ B w M, quasiCharacterFun c (1 + y) = 1) (n : ℤ) :
    T c (e w 1 M) n = if n = 0 then vol w M else 0 := by
  have key : ∀ x, x - 1 ∈ B w M → Valued.v x = exp (-0 : ℤ) ∧ quasiCharacterFun c x = 1 := fun x hx => by
    have h := shell_stable (N := M) hM1 hM (n := 0) (by omega) v_one hx
    rw [add_sub_cancel] at h
    refine ⟨h.1, ?_⟩
    have := hM _ hx
    rwa [add_sub_cancel] at this
  split_ifs with h
  · subst h
    rw [T, vol, ← mean_e_shift 1 M]
    congr 1; funext x
    rw [sh_apply]
    by_cases hx : x - 1 ∈ B w M
    · rw [if_pos (key x hx).1, (key x hx).2, mul_one]
    · simp [e, hx]
  · refine T_eq_zero fun x hx => if_neg fun hm => h ?_
    have h2 := exp_injective (hx.symm.trans (key x hm).1)
    omega

theorem hasSum_e_one {M : ℤ} (hM1 : 1 ≤ M) (hM : ∀ y ∈ B w M, quasiCharacterFun c (1 + y) = 1) (a z : ℂ) :
    HasSum (term c (a • e w 1 M) z) (a * vol w M) := by
  have h : HasSum (term c (a • e w 1 M) z) (term c (a • e w 1 M) z 0) := hasSum_single 0 fun n hn => by
    simp [term, T_smul hM1 hM a (sc_e _ _), T_e_one hM1 hM, hn]
  convert h using 1
  simp [term, T_smul hM1 hM a (sc_e _ _), T_e_one hM1 hM]

theorem vol_ne (n : ℤ) : vol w n ≠ 0 := by rw [vol_eq]; exact zpow_ne_zero _ q_ne

theorem C_ne {a : ℂ} (ha : a ≠ 0) : RatFunc.C a ≠ 0 := (map_ne_zero _).2 ha

theorem rel_e_one {M : ℤ} (hc : IsLocallyConstant c) (hM1 : 1 ≤ M) (hM : ∀ y ∈ B w M, quasiCharacterFun c (1 + y) = 1) :
    ∃ A', Rel c (e w 1 M) (RatFunc.C (vol w M)) A' := by
  obtain ⟨A, A', h⟩ := exists_rel hc (sc_e (w := w) 1 M)
  have := far_neBot
  have hA : A = RatFunc.C (vol w M) := ev_inj (avoid_far (w := w)) (h.far.mono fun s x => by
    rw [ev_C]
    refine x.unique ?_
    simpa only [one_smul, one_mul] using hasSum_e_one hM1 hM 1 (zF w s))
  exact ⟨A', hA ▸ h⟩

def Good (c : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ) (R : RatFunc ℂ) (f : w.adicCompletion K → ℂ) : Prop :=
  ∃ A, Rel c f A (R * A)

variable {R : RatFunc ℂ} (hc : IsLocallyConstant c)
include hc

theorem Good.zero : Good c R (0 : w.adicCompletion K → ℂ) := by
  obtain ⟨A, A', h⟩ := exists_rel hc (IsSchwartzWithLevels.zero (w := w))
  refine ⟨0, ?_⟩
  simpa only [zero_smul, map_zero, zero_mul, mul_zero] using Rel.smul hc 0 h

theorem Good.add {f g : w.adicCompletion K → ℂ} (hf : Good c R f) (hg : Good c R g) : Good c R (f + g) := by
  obtain ⟨A, a⟩ := hf
  obtain ⟨C, b⟩ := hg
  exact ⟨A + C, mul_add R A C ▸ Rel.add hc a b⟩

theorem Good.smul {f : w.adicCompletion K → ℂ} (a : ℂ) (hf : Good c R f) : Good c R (a • f) := by
  obtain ⟨A, h⟩ := hf
  refine ⟨RatFunc.C a * A, ?_⟩
  rw [mul_left_comm]; exact Rel.smul hc a h

theorem Good.dil {f : w.adicCompletion K → ℂ} {a : w.adicCompletion K} {v : ℤ} (hv : Valued.v a = exp (-v))
    (hf : Good c R f) : Good c R (fun x => f (a⁻¹ * x)) := by
  obtain ⟨A, h⟩ := hf
  refine ⟨RatFunc.C (quasiCharacterFun c a) * RatFunc.X ^ v * A, ?_⟩
  rw [mul_left_comm]; exact Rel.dil hc hv h

omit hc in
theorem e_dil {a : w.adicCompletion K} {v : ℤ} (hv : Valued.v a = exp (-v)) (b : w.adicCompletion K) (n : ℤ) :
    (fun x => e w b n (a⁻¹ * x)) = e w (a * b) (n + v) := by
  have hv' : Valued.v a⁻¹ = exp (-(-v)) := by rw [map_inv₀, hv, WithZero.exp_neg (-v)]
  rw [e_mul hv', inv_inv, sub_neg_eq_add]

theorem exists_R {M : ℤ} (hM1 : 1 ≤ M) (hM : ∀ y ∈ B w M, quasiCharacterFun c (1 + y) = 1) :
    ∃ R, ∀ k, M ≤ k → Good c R (e w 1 k) := by
  obtain ⟨A₁, h₁⟩ := rel_e_one hc hM1 hM
  refine ⟨A₁ / RatFunc.C (vol w M), fun k hk => ⟨RatFunc.C (vol w k), ?_⟩⟩
  obtain ⟨A, hA⟩ := rel_e_one hc (le_trans hM1 hk) (fun y hy => hM y (B_mono hk hy))
  obtain ⟨t, ht⟩ : ∃ t : ℂ, Rel c (e w 1 M) (RatFunc.C t * RatFunc.C (vol w k)) (RatFunc.C t * A) := by
    refine induct (P := fun g => ∃ t : ℂ, Rel c g (RatFunc.C t * RatFunc.C (vol w k)) (RatFunc.C t * A))
      (sc_e 1 M) ((inv_e 1 M).mono hk) ?_ ?_ ?_
    · refine ⟨0, ?_⟩
      simpa only [zero_smul, map_zero, zero_mul] using Rel.smul hc 0 hA
    · rintro f g ⟨s, a⟩ ⟨t, b⟩
      exact ⟨s + t, by rw [map_add, add_mul, add_mul]; exact Rel.add hc a b⟩
    · intro a ha
      have hm : a - 1 ∈ B w M := by by_contra h; exact ha (if_neg h)
      have e1 : e w 1 M a = 1 := if_pos hm
      have hv := (shell_stable (N := M) hM1 hM (n := 0) (by omega) v_one hm).1
      have hca := hM _ hm
      rw [add_sub_cancel] at hv hca
      have h := Rel.dil hc hv hA
      rw [e_dil hv, add_zero, mul_one, hca, map_one, zpow_zero, one_mul, one_mul, one_mul] at h
      exact ⟨1, by rw [e1, one_smul, map_one, one_mul, one_mul]; exact h⟩
  obtain ⟨e1, e2⟩ := Rel.unique h₁ ht
  have t0 : RatFunc.C t ≠ 0 := fun h => C_ne (vol_ne (w := w) M) (by rw [e1, h, zero_mul])
  have := C_ne (vol_ne (w := w) k)
  convert hA using 1
  rw [e1, e2]
  field_simp

variable {M : ℤ} (hM1 : 1 ≤ M) (hR : ∀ k, M ≤ k → Good c R (e w 1 k))
include hM1 hR

theorem good_vanish {f : w.adicCompletion K → ℂ} (hf : IsSchwartzWithLevels f) {m : ℤ} (hm : Inv m f) (h0 : f 0 = 0) : Good c R f := by
  refine induct (P := Good c R) hf (hm.mono (le_add_of_nonneg_right (by omega : (0 : ℤ) ≤ M))) (Good.zero hc)
    (fun _ _ => Good.add hc) fun a ha => Good.smul hc _ ?_
  have a0 : a ∉ B w m := fun h => ha (by simpa [h0] using hm 0 a h)
  obtain ⟨v, hv⟩ := exists_v (fun h => a0 (h ▸ zero_mem _) : a ≠ 0)
  have hvm : v < m := lt_of_not_ge fun h => a0 (B_mono h hv.le)
  have h := Good.dil hc hv (hR (m + M - v) (by omega))
  rwa [e_dil hv, mul_one, sub_add_cancel] at h

theorem good_all {f : w.adicCompletion K → ℂ} (hf : IsSchwartzWithLevels f) : Good c R f := by
  have h00 : Good c R (e w 0 0) := by
    obtain ⟨A, A', h⟩ := exists_rel hc (sc_e (w := w) 0 0)
    have h1 := Rel.dil hc (valued_uniformiser_zpow (w := w) 1) h
    rw [e_dil (valued_uniformiser_zpow 1), mul_zero, zero_add, zpow_one] at h1
    have hD := Rel.add hc h (Rel.smul hc (-1) h1)
    obtain ⟨C, hC⟩ := good_vanish hc hM1 hR hD.sc
      (m := 1) (fun x y hy => by
        simp [(inv_e (w := w) 0 0).mono zero_le_one x y hy, inv_e (w := w) 0 1 x y hy])
      (by simp [e])
    obtain ⟨e1, e2⟩ := Rel.unique hD hC
    set Y := RatFunc.C (quasiCharacterFun c (pw w 1)) * RatFunc.X with hY
    have hY1 : 1 - Y ≠ 0 := fun h => by
      have := far_neBot
      rw [sub_eq_zero] at h
      obtain ⟨s, a, b⟩ := ((avoid_far (w := w) (quasiCharacterFun c (pw w 1))⁻¹).and
        (ev_mul (avoid_far (w := w)) (RatFunc.C (quasiCharacterFun c (pw w 1))) RatFunc.X)).exists
      rw [← hY, ← h, ev_one, ev_C, ev_X] at b
      exact a (eq_inv_of_mul_eq_one_right b.symm)
    refine ⟨A, ?_⟩
    convert h using 1
    rw [← e1, map_neg, map_one] at e2
    refine mul_left_cancel₀ hY1 ?_
    linear_combination -e2
  obtain ⟨⟨m, hm⟩, -⟩ := id hf
  have hm0 : Good c R (e w 0 m) := by
    have h := Good.dil hc (valued_uniformiser_zpow (w := w) m) h00
    rwa [e_dil (valued_uniformiser_zpow m), mul_zero, zero_add] at h
  have h1 : Good c R (f + (-f 0) • e w 0 m) :=
    good_vanish hc hM1 hR (hf.add ((sc_e 0 m).smul _)) (m := m)
      (fun x y hy => by simp [hm x y hy, inv_e (w := w) 0 m x y hy]) (by simp [e])
  have h := Good.add hc h1 (Good.smul hc (f 0) hm0)
  have hfe : f + (-f 0) • e w 0 m + f 0 • e w 0 m = f := by funext x; simp
  rwa [hfe] at h

omit hR hM1 hc

theorem zeta_far {f : w.adicCompletion K → ℂ} {s a : ℂ} (h : HasSum (term c f (zF w s)) a) :
    ArtinAllFieldsProofs.Z.zeta w f (quasiCharacterFun c) s = a := by
  refine (h.congr_fun fun n => ?_).tsum_eq
  rw [term, T, sh, zF, X, mul_comm]
  congr 1
  rw [show (nrm K w : ℂ) * (nrm K w : ℂ) ^ (-s) = (nrm K w : ℂ) ^ (1 - s) by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ q_ne, Complex.cpow_one], ← Complex.cpow_int_mul]
  congr 1; ring

theorem zeta_near {f : w.adicCompletion K → ℂ} {s a : ℂ} (h : HasSum (term c⁻¹ f (zN w s)) a) :
    ArtinAllFieldsProofs.Z.zeta w f (fun x => (quasiCharacterFun c x)⁻¹) (1 - s) = a := by
  refine (h.congr_fun fun n => ?_).tsum_eq
  rw [term, T, sh, zN, X, mul_comm]
  simp only [quasiCharacterFun_inv]
  congr 1
  rw [← Complex.cpow_neg, ← Complex.cpow_int_mul]
  congr 1; ring

theorem isGamma_of (hg : ∀ f, IsSchwartzWithLevels f → Good c R f) : ArtinAllFieldsProofs.Z.IsGamma w (quasiCharacterFun c) R := fun φ hφ => by
  obtain ⟨A, h⟩ := hg φ (IsSchwartzWithLevels.isSchwartzWithLevels_of_schwartz hφ)
  exact ⟨A, R * A, h.far.mono fun s x => zeta_far x, h.near.mono fun s x => zeta_near x, rfl⟩

theorem ne_zero_of (hc : IsLocallyConstant c) (hg : ∀ f, IsSchwartzWithLevels f → Good c R f) : R ≠ 0 := by
  intro R0
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  have hM' : ∀ y ∈ B w M, quasiCharacterFun c⁻¹ (1 + y) = 1 := fun y hy => by rw [← quasiCharacterFun_inv, hM y hy, inv_one]
  obtain ⟨d, hd, hd'⟩ := exists_cond w
  obtain ⟨A, h⟩ := hg _ (sc_psi (sc_e (w := w) 0 (d - M)) (-1))
  have hF : ArtinAllFieldsProofs.Z.fourier w (fun x => e w 0 (d - M) x * localAdditiveCharacter w ((-1) * x)) = (sd w * vol w (d - M)) • e w 1 M := by
    funext u
    have e2 : (fun x => e w 0 (d - M) x * localAdditiveCharacter w ((-1) * x) * localAdditiveCharacter w (u * x))
        = fun x => e w 0 (d - M) x * localAdditiveCharacter w ((u - 1) * x) := by
      funext x
      rw [mul_assoc, ← localAdditiveCharacter_add]; congr 2; ring
    rw [ArtinAllFieldsProofs.Z.fourier, e2, mean_psi hd hd', sub_sub_cancel, Pi.smul_apply, smul_eq_mul, sd]
    simp only [e, sub_zero]
    ring
  have := near_neBot
  obtain ⟨s, hs⟩ := h.near.exists
  rw [hF, R0, zero_mul, ev_zero] at hs
  exact mul_ne_zero (mul_ne_zero (sd_ne w) (vol_ne _)) (vol_ne M) ((hasSum_e_one hM1 hM' _ _).unique hs)

theorem gamma_unique (hc : IsLocallyConstant c) {R' : RatFunc ℂ} (h : ArtinAllFieldsProofs.Z.IsGamma w (quasiCharacterFun c) R)
    (h' : ArtinAllFieldsProofs.Z.IsGamma w (quasiCharacterFun c) R') : R = R' := by
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  have := far_neBot
  have := near_neBot
  have hs := (sc_e (w := w) 1 M).isSchwartz_of_isSchwartzWithLevels
  have one : ∀ s, ArtinAllFieldsProofs.Z.zeta w (e w 1 M) (quasiCharacterFun c) s = vol w M := fun s =>
    zeta_far (by simpa only [one_smul, one_mul] using hasSum_e_one hM1 hM 1 (zF w s))
  obtain ⟨A, C, a, b, rfl⟩ := h _ hs
  obtain ⟨A', C', a', b', rfl⟩ := h' _ hs
  have eA : A = RatFunc.C (vol w M) :=
    ev_inj (avoid_far (w := w)) (a.mono fun s x => by rw [ev_C]; exact x.symm.trans (one s))
  have eA' : A' = RatFunc.C (vol w M) :=
    ev_inj (avoid_far (w := w)) (a'.mono fun s x => by rw [ev_C]; exact x.symm.trans (one s))
  have eB : R * A = R' * A' := ev_inj (avoid_near (w := w)) ((b.and b').mono fun s x => x.1.symm.trans x.2)
  rw [eA, eA'] at eB
  exact mul_right_cancel₀ (C_ne (vol_ne M)) eB

end ArtinAllFieldsLemmas.TateLocalFunctionalEquation

open ArtinAllFieldsLemmas.TateLocalFunctionalEquation in
theorem ArtinAllFieldsProofs.Z.X.headTateFE_holds : ArtinAllFieldsProofs.Z.X.HeadTateFE := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTateFE
  intro K _ _ w c hc
  obtain ⟨M, hM1, hM⟩ := exists_level c hc
  obtain ⟨R, hR⟩ := exists_R hc hM1 hM
  have hg : ∀ f, IsSchwartzWithLevels f → Good c R f := fun f hf => good_all hc hM1 hR hf
  exact ⟨⟨R, ne_zero_of hc hg, isGamma_of hg⟩, fun R R' h h' => gamma_unique hc h h'⟩
