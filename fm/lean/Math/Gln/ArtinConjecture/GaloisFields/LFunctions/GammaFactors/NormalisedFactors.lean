import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.UnramifiedParameter
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)
open scoped Classical
namespace ArtinGaloisProofs.UnramifiedTwistGammaFactor
variable {x : LocalCorrespondence.LF}

theorem q_ne' (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := LocalCorrespondence.LocalFieldBasicFacts.q_ne x

theorem normChar_frobenius_eq_cpow_neg {Φ : x.W} (hΦ : deg Φ = -1) (c : ℂ) : nrm c Φ = (x.q : ℂ) ^ (-c) := by
  simp only [nrm, hΦ]; congr 1; push_cast; ring

theorem inv_lFactor_eq_prod_detOn (ε : EpsilonFactorFunction) (D : Ms x) {N m l : ℕ} {V : WD x N} {X : WD x m} {U : WD x l} (hV : V.Unr)
    (hT : V.IsTensorProductWD X U) {Φ : x.W} (hΦ : deg Φ = -1) (ts : Multiset ℂ) (hc : ts.card = N)
    (htr : ∀ (w : x.W) (k : ℕ), deg w = -k → 0 < k → V.tr w = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum ts k) (s : ℂ) :
    U.WeilDeligneLFactorInv Φ s = (ts.map fun t => detOn (1 - (t * (x.q : ℂ) ^ (-s)) • X.ρ Φ) X.inertiaInvariantsKerMonodromy).prod := by
  obtain ⟨c, htrc, hsum⟩ := eig_data hV hΦ
  have hms := frobenius_eigenvalues_eq_of_trace_eq_powerSum hΦ c V.tr htrc ts hc htr
  rw [ArtinGaloisProofs.e_loc3.inverse_lFactor_directSum _ _ (hsum _ _ X U hT), ← hms, Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [Function.comp_apply, (ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D hΦ X (c i) s).1, WD.WeilDeligneLFactorInv, normChar_frobenius_eq_cpow_neg hΦ,
    ← Complex.cpow_add _ _ (q_ne' x)]
  congr 4
  ring

theorem eps_num {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {N m l : ℕ} {V : WD x N} {X : WD x m}
    {U : WD x l} (hV : V.Unr) (hT : V.IsTensorProductWD X U) {Φ : x.W} (hΦ : deg Φ = -1) (ts : Multiset ℂ) (hc : ts.card = N)
    (htr : ∀ (w : x.W) (k : ℕ), deg w = -k → 0 < k → V.tr w = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum ts k) {b : ℂ} {f : ℤ}
    (hX : ∀ s, X.eps ε Φ D.ψ s = b * ((x.q : ℂ) ^ (-s)) ^ f) (s : ℂ) :
    U.eps ε Φ D.ψ s = b ^ N * ts.prod ^ f * ((x.q : ℂ) ^ (-s)) ^ ((N : ℤ) * f) := by
  obtain ⟨c, htrc, hsum⟩ := eig_data hV hΦ
  have hms := frobenius_eigenvalues_eq_of_trace_eq_powerSum hΦ c V.tr htrc ts hc htr
  have h := hsum _ _ X U hT
  rw [ArtinGaloisProofs.e_s4.eps_isSum hE D h ?_ s]
  · simp only [(ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D hΦ _ _ _).2, hX]
    have e1 : ∀ i, b * ((x.q : ℂ) ^ (-(s + c i))) ^ f = b * ((x.q : ℂ) ^ (-s)) ^ f * (nrm (c i) Φ) ^ f := by
      intro i
      rw [normChar_frobenius_eq_cpow_neg hΦ, mul_assoc, ← mul_zpow, ← Complex.cpow_add _ _ (q_ne' x)]
      congr 3; ring
    simp only [e1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_zpow,
      Finset.prod_eq_multiset_prod, hms, mul_pow, ← zpow_natCast (((x.q : ℂ) ^ (-s)) ^ f) N, ← _root_.zpow_mul, mul_comm f (N : ℤ)]
    ring
  · exact (ArtinGaloisProofs.e_ranks.tr_sum h).2.trans (Finset.sum_congr rfl fun i _ => funext fun w => by simp [ArtinGaloisProofs.e_s4.norm_character_zero])

theorem x_mono {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (D : Ms x) {m : ℕ} (σ : Irr x m)
    (hσ : σ.Generic) (hm : 0 < m) {Φ : x.W} (hΦ : deg Φ = -1) :
    ∃ (b : ℂ) (f : ℤ), b ≠ 0 ∧ ∀ s, (r x m σ).eps ε Φ D.ψ s = b * ((x.q : ℂ) ^ (-s)) ^ f := by
  set X := r x m σ
  set T := r x 1 (ArtinGaloisProofs.CharacterDualTrivial.triv x)
  have hT := ArtinGaloisProofs.CharacterDualTrivial.rec_triv hL.2.2 x
  have hTu : T.Unr := ⟨hT.1, (ArtinGaloisProofs.i2.inv_top_iff T).2 fun w _ => hT.2 w⟩
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ X T
  obtain ⟨U', hU'⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex U
  have hLE := hL.2.2.pair x D m 1 σ (ArtinGaloisProofs.CharacterDualTrivial.triv x) U U' Φ one_pos hσ ArtinGaloisProofs.CharacterDualTrivial.triv_gen hU hU' hΦ
  have hFE := hLE 1 ArtinGaloisProofs.CharacterDualTrivial.triv_cc
  obtain ⟨C, j, hC, hj⟩ : ∃ (C : ℂ) (j : ℤ), C ≠ 0 ∧ ∀ s, U.eps ε Φ D.ψ s = C * ((x.q : ℂ) ^ (-s)) ^ j := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · obtain ⟨C, j, hC, hj⟩ := ArtinGaloisProofs.a5_fac.epsilon_eq_monomial_of_functionalEquation (hFE.1 h1)
      exact ⟨C, j, hC, fun s => by simpa using hj s⟩
    · obtain rfl : m = 0 + 1 := by omega
      obtain ⟨C, j, hC, hj⟩ := ArtinGaloisProofs.a5_fac.epsilon_eq_monomial_of_functionalEquation (hFE.2 0 rfl rfl)
      exact ⟨C, j, hC, fun s => by simpa using hj s⟩
  obtain ⟨c, -, hsum⟩ := eig_data hTu hΦ
  have h := hsum _ _ X U (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ hU)
  have hE : ∀ s, U.eps ε Φ D.ψ s = X.eps ε Φ D.ψ (s + c 0) := by
    intro s
    rw [ArtinGaloisProofs.e_s4.eps_isSum hL.2.1 D h ?_ s]
    · simp [(ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D hΦ _ _ _).2]
    · exact (ArtinGaloisProofs.e_ranks.tr_sum h).2.trans (Finset.sum_congr rfl fun i _ => funext fun w => by simp [ArtinGaloisProofs.e_s4.norm_character_zero])
  refine ⟨C * ((x.q : ℂ) ^ (c 0)) ^ j, j, mul_ne_zero hC (zpow_ne_zero _ (Complex.cpow_ne_zero_iff.2 (Or.inl (q_ne' x)))),
    fun s => ?_⟩
  have := (hE (s - c 0)).symm.trans (hj (s - c 0))
  rw [sub_add_cancel] at this
  rw [this, mul_assoc, ← mul_zpow, ← Complex.cpow_add _ _ (q_ne' x)]
  congr 3; ring

theorem le_uniq (D : Ms x) {N m : ℕ} (hmN : m ≤ N) (hm : 0 < m) (τ : Irr x N) (σ : Irr x m)
    {P Pd ε P' Pd' ε' : ℂ → ℂ} (h : HasLocalLAndEpsilonFactors D τ σ P Pd ε) (hN : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε) (h' : HasLocalLAndEpsilonFactors D τ σ P' Pd' ε')
    (hN' : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P' Pd' ε') : P = P' ∧ Pd = Pd' ∧ ε = ε' := by
  obtain ⟨ω, hω⟩ := ArtinGaloisProofs.a5_cc.cc_of σ
  have hk : ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have sc : ∀ {P Pd ε : ℂ → ℂ}, ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε →
      ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd (fun s => ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) * ε s) := by
    intro P Pd ε hN
    obtain ⟨a, b, c, j, c0, hc⟩ := hN
    exact ⟨a, b, ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) * c, j, mul_ne_zero hk c0, fun s => by simp only [hc]; ring⟩
  have fin : ∀ {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))}, LocalCorrespondence.HasLocalFactors x 𝓘 P Pd (fun s => ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) * ε s) →
      LocalCorrespondence.HasLocalFactors x 𝓘 P' Pd' (fun s => ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) * ε' s) → P = P' ∧ Pd = Pd' ∧ ε = ε' := by
    intro 𝓘 h1 h2
    obtain ⟨e1, e2, e3⟩ := ArtinGaloisProofs.LocalRankinSelbergIntegrals.functionalEquation_factors_unique₂ h1 h2 (sc hN) (sc hN')
    refine ⟨e1, e2, funext fun t => mul_left_cancel₀ hk (congrFun e3 t)⟩
  rcases lt_or_eq_of_le hmN with hlt | heq
  · exact fin ((h ω hω).1 hlt) ((h' ω hω).1 hlt)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst heq
    exact fin ((h ω hω).2 k rfl rfl) ((h' ω hω).2 k rfl rfl)

theorem eps_gam (D : Ms x) {N m : ℕ} (hmN : m ≤ N) (hm : 0 < m) (τ : Irr x N) (σ : Irr x m)
    {P Pd ε : ℂ → ℂ} (h : HasLocalLAndEpsilonFactors D τ σ P Pd ε) (hN : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε) :
    (∀ s, ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = ε s) ∧ ∀ s, ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ s = ε s * P s / Pd (1 - s) := by
  have hex : ∃ P Pd ε : ℂ → ℂ, HasLocalLAndEpsilonFactors D τ σ P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε := ⟨P, Pd, ε, h, hN⟩
  obtain ⟨hL', hN'⟩ := hex.choose_spec.choose_spec.choose_spec
  obtain ⟨e1, e2, e3⟩ := le_uniq D hmN hm τ σ hL' hN' h hN
  refine ⟨fun s => ?_, fun s => ?_⟩
  · unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon; rw [dif_pos hex, e3]
  · unfold ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma; rw [dif_pos hex, e3, e2, e1]

end ArtinGaloisProofs.UnramifiedTwistGammaFactor
