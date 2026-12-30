import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Intertwining
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SmoothIrreducible
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticIsInduced
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedSelfTwist.Valuation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedSelfTwist.InducedParameter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalGeneric
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.InducingCharacterConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.UnramifiedInduction
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.NormTwist
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.TraceCharacter
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.EllipticTwist
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.UnramifiedTwist
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal Matrix
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor)
open ArtinGalois.EllipticPrimeRank (Congr Ell)
noncomputable section
namespace ArtinSoluble.X.A12
namespace EllPar
variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {x y : LF} {n e : ℕ}

theorem q_gt (x : LF) : (1 : ℝ) < x.q := by exact_mod_cast ArtinGaloisProofs.a5e_cond.one_lt_q x

theorem norm_unif {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ) :=
  (ArtinGaloisProofs.a5_e2d.unif_iff x.v (ϖ : x.K)).1 h

theorem norm_unif_pow {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (l : ℕ) : ‖(ϖ : x.K) ^ l‖ = (x.q : ℝ) ^ (-(l : ℤ)) := by
  rw [norm_pow, norm_unif h]; simp

theorem norm_of_congr {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {l : ℕ} (hl : 1 ≤ l) {z : x.K} (hz : Congr x ϖ l z) : ‖z‖ = 1 := by
  have h1 : ‖z - 1‖ < ‖(1 : x.K)‖ := lt_of_le_of_lt hz (by
    rw [norm_unif_pow h, norm_one]; exact zpow_lt_one_of_neg₀ (q_gt x) (by omega))
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rwa [sub_add_cancel, max_eq_right h1.le, norm_one] at h2

theorem scalar_val_rank_one (z : x.Kˣ) (i j : Fin 1) : (RamanujanSelberg.blockScalarDiagonal 1 z : x.G 1).val i j = z := by
  obtain rfl := Subsingleton.elim i j
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem diagonal_unit_mem_integralPoints (z : x.Kˣ) (h : ‖(z : x.K)‖ = 1) : (RamanujanSelberg.blockScalarDiagonal 1 z : x.G 1) ∈ RamanujanSelberg.KO x.v 1 := by
  have hi : (RamanujanSelberg.blockScalarDiagonal 1 z : x.G 1)⁻¹ = RamanujanSelberg.blockScalarDiagonal 1 z⁻¹ := Units.ext rfl
  rw [LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup]
  exact ⟨fun i j => by rw [scalar_val_rank_one]; exact h.le, fun i j => by rw [hi, scalar_val_rank_one]; simp [h]⟩

theorem artinConductor_iso_invariant {V U : WD x n} (h : V.Iso U) : weilDeligneArtinConductor ε V = weilDeligneArtinConductor ε U := by
  unfold weilDeligneArtinConductor
  simp only [fun Φ => (ArtinGaloisProofs.EpsilonGammaBounds.iso_facts h Φ).2 ε]

theorem indOne : IndOneSt := fun _ _ _ _ _ _ _ h _ => ArtinGaloisProofs.LocalParameterResInd.ind_ex _ _ (by simp [h.1])

theorem char_spec (hC : WeilDeligneDictionary.Conductors) (hA : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) (hL : IsLocalLanglandsData a ε r) (χ : WD x 1) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) :
    ∃ ω : x.Kˣ →* ℂˣ, (∀ w, χ.ρ w = (ω (a x w) : ℂ) • 1) ∧
      ∀ l, 1 ≤ l → (weilDeligneArtinConductor ε χ ≤ l ↔ ∀ z : x.Kˣ, Congr x ϖ l z → ω z = 1) := by
  obtain ⟨σ, hσ⟩ := hL.2.2.surj x 1 χ
  obtain ⟨ω, hω⟩ := cC_holds x 1 σ
  obtain ⟨h1, h2⟩ := (hC.2.2 a ε r hL).2 x 1 σ _ one_pos (sCGenSt_holds x 1 σ le_rfl fun i _ _ => by omega)
    (hA a ε r hL x 1 (r x 1 σ)).1
  rw [artinConductor_iso_invariant hσ] at h1 h2
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := WeilDeligneDictionary.fixed σ (weilDeligneArtinConductor ε χ)) fun h => by
    rw [h] at h1; simp at h1
  have mem : ∀ l, v ∈ WeilDeligneDictionary.fixed σ l ↔ ∀ k ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup x 1 l, σ.π k v = v := fun l => by
    simp [WeilDeligneDictionary.fixed, sub_eq_zero]
  refine ⟨ω, fun w => ?_, fun l hl => ⟨fun h z hz => ?_, fun h => ?_⟩⟩
  · have h3 := hL.2.2.cc x 1 σ ω hω w
    have h4 := ArtinGaloisProofs.LocalParameterResInd.iso_tr hσ w
    rw [det_fin_one] at h3
    rw [WD.tr, WD.tr, trace_fin_one, trace_fin_one, h3] at h4
    ext i j
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, h4]
  · have := (mem _).1 hv (RamanujanSelberg.blockScalarDiagonal 1 z) ⟨diagonal_unit_mem_integralPoints z (norm_of_congr hϖ hl hz), fun i j _ => by
      rw [scalar_val_rank_one, Subsingleton.elim i j, one_apply_eq]
      refine le_trans hz ?_
      rw [norm_unif_pow hϖ]
      exact zpow_le_zpow_right₀ (q_gt x).le (by omega)⟩
    rw [hω] at this
    exact Units.ext (smul_left_injective ℂ v0 (this.trans (one_smul ℂ v).symm))
  · by_contra hlt
    refine v0 ((Submodule.eq_bot_iff _).1 (h2 l (by omega)) v ((mem l).2 fun k hk => ?_))
    have hk' : k = RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det k) := Units.ext (Matrix.ext fun i j => by
      rw [scalar_val_rank_one, Subsingleton.elim i 0, Subsingleton.elim j 0]; simp)
    rw [hk', hω, h, Units.val_one, one_smul]
    rw [Congr, norm_unif_pow hϖ]
    simpa using hk.2 0 0 rfl

theorem eps_spec (hC : WeilDeligneDictionary.Conductors) (hA : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) (hL : IsLocalLanglandsData a ε r) (V : WD x n) {D : Ms x} (hD : PsiUnr D.ψ)
    {Φ : x.W} (hΦ : deg Φ = -1) : V.eps ε Φ D.ψ (-1) / V.eps ε Φ D.ψ 0 = (x.q : ℂ) ^ weilDeligneArtinConductor ε V := by
  obtain ⟨f, c, hf, hc, h⟩ := (hC.2.2 a ε r hL).1 x D n V Φ 0 hΦ ⟨fun b hb => hD.1 b (by simpa using hb), fun d hd => by
    by_contra h
    obtain ⟨b, hb, hb'⟩ := hD.2
    exact hb' (hd b (hb.trans (by simpa using zpow_le_zpow_right₀ (q_gt x).le (show 1 ≤ d by omega))))⟩
  obtain ⟨L, hT⟩ := hf.1
  obtain rfl : f = weilDeligneArtinConductor ε V := by exact_mod_cast (hf.2 L hT).symm.trans ((hA a ε r hL x n V).1.2 L hT)
  simp [h, hc]

theorem q_eq (hLLC : LLC) (hL : IsLocalLanglandsData a ε r) (j : Ext x y) {ϖ : x.Kˣ} {ϖ' : y.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (hϖ' : RamanujanSelberg.Unif y.v ϖ') (h : (ϖ' : y.K) = j.f ϖ) : y.q = x.q ^ j.deg := by
  obtain ⟨f, hq, hf⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex j
  obtain ⟨w', hw'⟩ := (hL.1 y).1 ϖ'
  obtain ⟨w, hi, hd⟩ := hf w'
  have h1 := ((hLLC.2.2.2.2.2.2 a ε r hL).2 x y j).1 w' w hi
  have h2 : j.nm (j.f ϖ) = (ϖ : x.K) ^ j.deg := by
    let _ := j.f.toAlgebra
    exact Algebra.norm_algebraMap (S := y.K) (ϖ : x.K)
  have d1 := (hL.1 y).2.1 w'
  have d2 := (hL.1 x).2.1 w
  rw [hw', norm_unif hϖ'] at d1
  rw [h1, hw', h, h2, norm_unif_pow hϖ] at d2
  have e1 := (zpow_right_strictMono₀ (q_gt y)).injective d1
  have e2 := (zpow_right_strictMono₀ (q_gt x)).injective d2
  rw [← e1, ← e2] at hd
  rw [hq, show f = j.deg by omega]

theorem artinConductor_elliptic_eq_mul (hLLC : LLC) (hC : WeilDeligneDictionary.Conductors) (hA : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) (hE : EllipticParameterPrimeRank) (hL : IsLocalLanglandsData a ε r) {σ : Irr x n}
    (hp : n.Prime) (ho : Odd n) (hσ : Ell e σ) : weilDeligneArtinConductor ε (r x n σ) = n * e := by
  obtain ⟨y, j, χ, ϖ, hd, hϖ, ⟨ϖ', hj, hϖ'⟩, hI, h⟩ := hE a ε r hL x n e σ hp ho hσ
  obtain ⟨h1, ⟨w, w1, w2, w3⟩, -⟩ := h ϖ' hϖ'
  have he := hσ.1
  have hS := hLLC.2.1
  have hq : y.q = x.q ^ n := by rw [q_eq hLLC hL j hϖ hϖ' hj, hd]
  have hu : UnrExt j n := ⟨hd, hp.pos, hq⟩
  obtain ⟨ω, hω, hc⟩ := char_spec hC hA hL χ hϖ'
  have c1 : weilDeligneArtinConductor ε χ ≤ e := (hc e (by omega)).2 fun z hz => by
    obtain ⟨u, rfl⟩ := (hL.1 y).1 z
    have hn := norm_of_congr hϖ' (by omega) hz
    rw [(hL.1 y).2.1, ← zpow_zero (y.q : ℝ)] at hn
    have := congrFun₂ (h1 u hz ((zpow_right_strictMono₀ (q_gt y)).injective hn)) 0 0
    simpa [hω] using this
  have c2 : ¬ weilDeligneArtinConductor ε χ ≤ e - 1 := fun hle => w3 (by rw [hω, (hc _ (by omega)).1 hle _ w1]; simp)
  obtain ⟨D, hD⟩ := e3PsiEx_holds hS x
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.a5e_cond.psi_ex hS j (hd ▸ hp.pos) D
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  obtain ⟨Φ', hΦ'⟩ := (hS.1 y).2.2
  obtain ⟨c, c0, hce⟩ := e3EpsInd_holds twistNormClaim_holds indOne a ε r hL hLLC.1 hS x y j n D D' χ _ Φ Φ' hu hD hD' hΦ hΦ'
    ⟨w, w2, w3⟩ hI
  have k := eps_spec hC hA hL (r x n σ) hD hΦ
  rw [hce, hce, mul_div_mul_left _ _ c0, eps_spec hC hA hL χ (traceUnramifiedClaim_holds x y j n D D' hu hD hD') hΦ', hq,
    show weilDeligneArtinConductor ε χ = e by omega, Nat.cast_pow, ← pow_mul] at k
  exact Nat.pow_right_injective (ArtinGaloisProofs.a5e_cond.one_lt_q x) (by exact_mod_cast k.symm)

theorem selfTwist (hL : IsLocalLanglandsData a ε r) {σ : Irr x n} (hn : 2 ≤ n) (hσ : Ell e σ) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) :
    ∃ z : ℂ, (x.q : ℂ) ^ z ≠ 1 ∧ (r x n σ).tr * nrm z = (r x n σ).tr := by
  obtain ⟨χ, hu, hprim, htw⟩ := e2c_holds (elliptic_isCompactlyInduced_holds (e1b_holds intertwining_centreCompact_holds ellipticSupercuspidalClaim_holds)) x n e σ ϖ (by omega) hσ hϖ
  obtain ⟨X, -, hX⟩ := hL.2.2.tw x n σ σ χ (ArtinGaloisProofs.UnramifiedTwistZeta.cont_unr χ hu) htw
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (x.q : ℂ) ^ z = (χ ϖ : ℂ)⁻¹ := by
    have l0 : Complex.log x.q ≠ 0 := by
      rw [← Complex.natCast_log]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (q_gt x)).ne'
    exact ⟨Complex.log (χ ϖ : ℂ)⁻¹ / Complex.log x.q, by
      rw [Complex.cpow_def_of_ne_zero (ArtinGaloisProofs.NormTwistWeilDeligne.q_ne x), mul_div_cancel₀ _ l0, Complex.exp_log (by simp)]⟩
  refine ⟨z, by rw [hz]; exact inv_ne_one.2 (hprim.ne_one hn), funext fun w => ?_⟩
  have h1 : nrm z w = χ (a x w) := by
    rw [nrm, Complex.cpow_int_mul, hz, ArtinGaloisProofs.a5_e2d.chi_val hu hϖ (a x w) (deg w) ((hL.1 x).2.1 w)]; simp
  have h2 := congrArg (fun M => (M * (X⁻¹).val).trace) (hX w)
  simp only [Units.mul_inv_cancel_right, smul_mul_assoc, trace_smul, trace_units_conj, smul_eq_mul] at h2
  rw [Pi.mul_apply, h1, mul_comm]
  exact h2.symm

theorem exists_twist (hC : WeilDeligneDictionary.Conductors) (hA : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) (hL : IsLocalLanglandsData a ε r) {σ : Irr x n} (hn : 1 ≤ n) (hσ : Ell e σ)
    {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (χ : WD x 1) (hχ : weilDeligneArtinConductor ε χ ≤ e) : ∃ τ : Irr x n, Ell e τ ∧ (r x n σ).IsTensorProductWD χ (r x n τ) := by
  obtain ⟨ω, hω, hc⟩ := char_spec hC hA hL χ hϖ
  have ht := (hc e (by have := hσ.1; omega)).1 hχ
  obtain ⟨τ, htw, hτ⟩ := twistEllipticClaim_holds x n e σ ω ϖ hn hσ hϖ ht
  have cont : Continuous ω := by
    refine continuous_of_continuousAt_one ω (continuousAt_const (y := (1 : ℂˣ)).congr ?_)
    have ho : IsOpen {z : x.Kˣ | ‖(z : x.K) - 1‖ < ‖(ϖ : x.K) ^ e‖} :=
      isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
    filter_upwards [ho.mem_nhds (x := 1) (by simp)] with z hz
    exact (ht z (le_of_lt hz)).symm
  obtain ⟨X, hN, hX⟩ := hL.2.2.tw x n σ τ ω cont htw
  refine ⟨τ, hτ, (mul_one n).symm, ((LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).smulRight X.val.mulVecLin).flip,
    eq_top_iff.2 fun c _ => Submodule.subset_span ⟨(X⁻¹).val *ᵥ c, 1, by simp⟩, fun u b => ⟨?_, fun w => ?_⟩⟩
  · simp [ArtinGaloisProofs.a5e_cond.weilDeligne_one_monodromy_eq_zero, mulVec_smul, hN]
  · simp [mulVec_smul, hX, hω, smul_mulVec, smul_smul, mul_comm]

end EllPar

theorem MEllPar_holds : ArtinGalois.BaseChangeLemmaOfInputs.MEllPar := by
  intro hLLC hC hA _ hE a ε r hL x n e σ hp ho _ hσ
  have sc := ellipticSupercuspidalClaim_holds x n e σ hp.pos hσ
  obtain ⟨D⟩ := (hLLC.2.1.1 x).1
  refine ⟨(hL.2.2.sc x n σ hp.pos).1 sc, sc, EllPar.selfTwist hL hp.two_le hσ D.unif,
    EllPar.artinConductor_elliptic_eq_mul hLLC hC hA hE hL hp ho hσ, fun χ T hχ hT => ?_⟩
  obtain ⟨τ, hτ, ht⟩ := EllPar.exists_twist hC hA hL hp.pos hσ D.unif χ hχ
  have key : ∀ l (T : WD x l), n = l → (r x n σ).IsTensorProductWD χ T → weilDeligneArtinConductor ε T = n * e := by
    rintro _ T rfl hT
    rw [EllPar.artinConductor_iso_invariant (ArtinGaloisProofs.LocalParameterResInd.isTensor_unique₂ hT ht), EllPar.artinConductor_elliptic_eq_mul hLLC hC hA hE hL hp ho hτ]
  exact key _ T (mul_one n).symm hT

end ArtinSoluble.X.A12
