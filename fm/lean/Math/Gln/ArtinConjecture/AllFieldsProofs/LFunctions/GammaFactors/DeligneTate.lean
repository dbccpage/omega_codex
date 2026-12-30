import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateReduction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.TateRationalFunctionEvaluation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology Matrix
open ArtinAllFieldsProofs.Z (far nearNeg nrm localAdditiveCharacter)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
open scoped Classical
open ArtinAllFieldsLemmas.TateLocalFunctionalEquation (ev X IsSchwartzWithLevels sc_e vol)

namespace ArtinAllFieldsLemmas.DeligneTateGammaFactor

theorem re_gt_far (a : ℝ) : ∀ᶠ s : ℂ in far, a < s.re := tendsto_comap.eventually (eventually_gt_atTop a)

theorem refl_near : Tendsto (fun s : ℂ => 1 - s) nearNeg far := by
  refine tendsto_comap_iff.2 (tendsto_atTop.2 fun a => ?_)
  filter_upwards [tendsto_comap.eventually (eventually_le_atBot (1 - a))] with s hs
  simp only [Function.comp_apply, Complex.sub_re, Complex.one_re]
  linarith

theorem one_coord {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {g : w.adicCompletion K → ℂ} (hg : ArtinAllFieldsProofs.Z.IsLocalSchwartz w g) :
    IsLocallyConstant (fun v : Fin 1 → w.adicCompletion K => g (v 0)) ∧
      HasCompactSupport (fun v : Fin 1 → w.adicCompletion K => g (v 0)) :=
  ⟨hg.1.comp_continuous (continuous_apply 0), hg.2.comp_homeomorph (Homeomorph.funUnique (Fin 1) _)⟩

end ArtinAllFieldsLemmas.DeligneTateGammaFactor

open ArtinAllFieldsLemmas.DeligneTateGammaFactor in
theorem ArtinAllFieldsProofs.Z.G.hGammaTate_holds : ArtinAllFieldsProofs.Z.G.HGammaTate := by
  unfold ArtinAllFieldsProofs.Z.G.HGammaTate ArtinAllFieldsProofs.Z.G.GammaTate
  intro hHat hZeta hPsi hFE K _ _ w a ε r hL c hc n hn V V' Φ ψ hdet hdual hΦ hψ
  subst hn
  have ψne : ψ ≠ 1 := fun h => by
    obtain ⟨x, hx⟩ := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.localAdditiveCharacter_nontrivial w
    exact hx (by rw [← (hPsi K w).2 ψ hψ x, h]; simp)
  obtain ⟨D, rfl⟩ := (ArtinSoluble.Z.Form.FC.llc.2.1.1 (LocalCorrespondence.lf w)).2.1 ψ hψ.1 ψne
  obtain ⟨σ, hσ⟩ := exists_irr (x := LocalCorrespondence.lf w) c hc
  obtain ⟨τ, hτ⟩ := exists_irr (x := LocalCorrespondence.lf w) 1 continuous_const
  obtain ⟨-, -, fe⟩ := (hL.2.1.one _ D σ τ c V V' Φ hσ hτ hdet hdual hΦ 1 hτ).2 0 rfl rfl
  have cl : IsLocallyConstant c := char_lc (x := LocalCorrespondence.lf w) hc
  obtain ⟨⟨R, -, hR⟩, uni⟩ := hFE K w c cl
  have gam : ∀ s, ArtinAllFieldsProofs.Z.gamma w (quasiCharacterFun c) s = ev w R s := fun s => by
    rw [ArtinAllFieldsProofs.Z.gamma, uni _ R (Classical.epsilon_spec ⟨R, hR⟩) hR]; rfl
  obtain ⟨M, hM1, hM⟩ := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.exists_level c cl
  set g := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.e w 1 M with hgdef
  have sg : ArtinAllFieldsProofs.Z.IsLocalSchwartz w g := (sc_e 1 M).isSchwartz_of_isSchwartzWithLevels
  have sf : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (ArtinAllFieldsProofs.Z.fourier w g) := (ArtinAllFieldsLemmas.TateLocalFunctionalEquation.sc_fourier (sc_e 1 M)).isSchwartz_of_isSchwartzWithLevels
  have zone : ∀ s, ArtinAllFieldsProofs.Z.zeta w g (quasiCharacterFun c) s = vol w M := fun s =>
    ArtinAllFieldsLemmas.TateLocalFunctionalEquation.zeta_far (by simpa only [one_smul, one_mul] using
      ArtinAllFieldsLemmas.TateLocalFunctionalEquation.hasSum_e_one hM1 hM 1 (ArtinAllFieldsLemmas.TateLocalFunctionalEquation.zF w s))
  let φ : (Fin 1 → (LocalCorrespondence.lf w).K) → ℂ := fun v => g (v 0)
  obtain ⟨C, C0, hW⟩ := exists_smul_char_det_mem_whittaker hσ D.ψ
  obtain ⟨C', C0', hW'⟩ := exists_smul_char_det_mem_whittaker hτ D.ψ⁻¹
  let W : (LocalCorrespondence.lf w).G 1 → ℂ := fun h => C * (c (GeneralLinearGroup.det h) : ℂ)
  let W' : (LocalCorrespondence.lf w).G 1 → ℂ := fun h => C' * ((1 : (LocalCorrespondence.lf w).Kˣ →* ℂˣ) (GeneralLinearGroup.det h) : ℂ)
  obtain ⟨e, e', ⟨-, b, hb⟩, ⟨⟨p, N, hp⟩, b', hb'⟩, heq⟩ :=
    fe (LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ, LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D φ))
      ⟨W, hW, W', hW', φ, (one_coord sg).1, (one_coord sg).2, rfl⟩
  obtain ⟨d, d0, hz⟩ := hZeta K w D
  have pW : ∀ h, W h * W' h = C * C' * (c (GeneralLinearGroup.det h) : ℂ) := fun h => by
    simp only [W, W', MonoidHom.one_apply, Units.val_one]; ring
  have pT : ∀ h, LocalCorrespondence.tilde W h * LocalCorrespondence.tilde W' h = C * C' * (c⁻¹ (GeneralLinearGroup.det h) : ℂ) := fun h => by
    rw [tilde_one, tilde_one, pW, map_inv, map_inv]; rfl
  have hcon : Continuous c⁻¹ := continuous_inv.comp hc
  have eh : LocalCorrespondence.hat D φ = fun v => ArtinAllFieldsProofs.Z.fourier w g (v 0) := funext fun v =>
    hHat K w D hψ φ (one_coord sg).1 (one_coord sg).2 v
  have z1 : ∀ᶠ s in far, LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ s = C * C' * d * vol w M := by
    filter_upwards [hz W W' (C * C') c hc pW φ (one_coord sg).1 (one_coord sg).2] with s hs
    rw [hs, ← zone s]
  have z2 : ∀ᶠ t in far, LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D φ) t =
      C * C' * d * ArtinAllFieldsProofs.Z.zeta w (ArtinAllFieldsProofs.Z.fourier w g) (fun x => (quasiCharacterFun c x)⁻¹) t := by
    rw [eh]
    filter_upwards [hz (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (C * C') c⁻¹ hcon pT _ (one_coord sf).1 (one_coord sf).2] with t ht
    simp only [ArtinAllFieldsLemmas.TateLocalFunctionalEquation.quasiCharacterFun_inv]
    exact ht
  obtain ⟨A, B, ha, hB, rfl⟩ := hR g sg
  have := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.far_neBot
  have := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.near_neBot
  have aF := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.avoid_far (w := w)
  have aN := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.avoid_near (w := w)
  have eA : A = RatFunc.C (vol w M) := ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_inj aF
    (ha.mono fun s h => by rw [ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_C]; exact h.symm.trans (zone s))
  subst eA
  obtain ⟨H, hH⟩ := ArtinSoluble.Z.Form.FC.exists_poly V' Φ 1
  set q : ℂ := ((LocalCorrespondence.lf w).q : ℂ)
  have q0 : q ≠ 0 := ArtinSoluble.Z.Form.FC.q_ne _
  let Y : RatFunc ℂ := RatFunc.C q * RatFunc.X
  have hY : ∀ {l : Filter ℂ}, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.Avoid w l → ∀ᶠ s in l, ev w Y s = q ^ (1 - s) := fun hl => by
    filter_upwards [ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_mul hl (RatFunc.C q) RatFunc.X] with s h
    rw [h, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_C, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_X, sub_eq_add_neg, Complex.cpow_add _ _ q0,
      Complex.cpow_one]
    rfl
  have hP : ∀ s, V'.WeilDeligneLFactorInv Φ (1 - s) = H.eval (q ^ (1 - s))⁻¹ := fun s => by
    rw [hH, mul_one, ArtinSoluble.Z.Form.FC.linv_eq_det_one_sub_frobenius, Complex.cpow_neg]
  have hE : ∀ {l : Filter ℂ}, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.Avoid w l →
      ∀ᶠ s in l, ev w (Polynomial.aeval Y p * (Y ^ N)⁻¹) s = e' (1 - s) := fun hl => by
    filter_upwards [hY hl, ev_aeval hl Y p, ev_pow hl Y N, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_inv hl (Y ^ N),
      ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_mul hl (Polynomial.aeval Y p) (Y ^ N)⁻¹] with s y a b' c' m
    rw [m, a, c', b', y, ← hp (1 - s)]
    have : q ^ (1 - s) ≠ 0 := by simp [q0]
    exact mul_inv_cancel_right₀ (pow_ne_zero _ this) _
  set k : ℂ := C * C' * d with hk
  let B : RatFunc ℂ := R * RatFunc.C (vol w M)
  have hPf : ∀ {l : Filter ℂ}, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.Avoid w l →
      ∀ᶠ s in l, ev w (RatFunc.C k * B * Polynomial.aeval Y⁻¹ H) s = k * ev w B s * V'.WeilDeligneLFactorInv Φ (1 - s) := fun hl => by
    filter_upwards [hY hl, ev_aeval hl Y⁻¹ H, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_inv hl Y,
      ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_mul hl (RatFunc.C k * B) (Polynomial.aeval Y⁻¹ H),
      ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_mul hl (RatFunc.C k) B] with s y a i m m'
    rw [m, m', a, i, y, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_C, hP]
  have key : Polynomial.aeval Y p * (Y ^ N)⁻¹ = RatFunc.C k * B * Polynomial.aeval Y⁻¹ H := by
    refine ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_inj aN ?_
    filter_upwards [hE aN, hPf aN, hB, refl_near.eventually z2, refl_near.eventually (re_gt_far b')] with s a h u z t
    rw [a, h, hb' _ t]
    dsimp only
    rw [z, u]
    rfl
  have H0 : H ≠ 0 := fun h => by simpa [h] using (hH 0).symm
  have hne : ∀ᶠ s in far, V'.WeilDeligneLFactorInv Φ (1 - s) ≠ 0 := by
    have h := (H.roots.toFinset.eventually_all (l := far) (p := fun r s => X w s ≠ (q * r)⁻¹)).2 fun r _ => aF _
    filter_upwards [h] with s hs h0
    rw [hP] at h0
    refine hs _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨H0, h0⟩)) ?_
    show q ^ (-s) = _
    rw [mul_inv, inv_inv, sub_eq_add_neg, Complex.cpow_add _ _ q0, Complex.cpow_one, inv_mul_cancel_left₀ q0]
  filter_upwards [hE aF, hPf aF, z1, re_gt_far b, hne, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_mul aF R (RatFunc.C (vol w M))]
    with s a h z t ne m
  rw [key, h, heq] at a
  rw [hb _ t] at a
  dsimp only at a
  rw [z] at a
  change k * ev w (R * RatFunc.C (vol w M)) s * _ = _ at a
  rw [m, ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_C] at a
  rw [gam, eps_eq, eq_div_iff ne]
  simp only [MonoidHom.one_apply, Units.val_one, Nat.sub_self, pow_zero, one_mul] at a
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero C0 C0') d0) (ArtinAllFieldsLemmas.TateLocalFunctionalEquation.vol_ne (w := w) M)) ?_
  rw [← hk]
  linear_combination a
