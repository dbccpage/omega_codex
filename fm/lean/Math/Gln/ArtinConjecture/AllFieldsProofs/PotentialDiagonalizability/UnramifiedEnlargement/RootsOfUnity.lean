import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.CanonicalLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedExtensionBasis
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem norm_rootOfUnity₂ {N : ℕ} (hN : 0 < N) {a : PadicAlgCl p} (ha : a ^ N = 1) : ‖a‖ = 1 := by
  have : ‖a‖ ^ N = 1 := by rw [← norm_pow, ha, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this

theorem norm_natCast_of_not_dvd {N : ℕ} (hp : ¬ p ∣ N) : ‖(N : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hp)

theorem rootOfUnity_eq_of_norm_sub_lt_one₄ {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) {a b : PadicAlgCl p}
    (ha : a ^ N = 1) (hb : b ^ N = 1) (h : ‖a - b‖ < 1) : a = b := by
  have nb : ‖b‖ = 1 := norm_rootOfUnity₂ hN hb
  have b0 : b ≠ 0 := by
    intro e
    rw [e, norm_zero] at nb
    exact zero_ne_one nb
  have uN : (a / b) ^ N = 1 := by rw [div_pow, ha, hb, div_one]
  have nu : ‖a / b‖ = 1 := norm_rootOfUnity₂ hN uN
  have u1 : ‖1 - a / b‖ < 1 := by
    rw [← div_self b0, ← sub_div, norm_div, nb, div_one, ← norm_neg, neg_sub]
    exact h
  by_contra hab
  have hu1 : a / b - 1 ≠ 0 := by
    intro e
    exact hab ((div_eq_one_iff_eq b0).1 (sub_eq_zero.1 e))
  have hs : ∑ i ∈ Finset.range N, (a / b) ^ i = 0 := by
    have := geom_sum_mul (a / b) N
    rw [uN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right hu1
  have key : ∀ i, ‖1 - (a / b) ^ i‖ ≤ ‖1 - a / b‖ := by
    intro i
    rw [← mul_neg_geom_sum (a / b) i, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_pow, nu, one_pow]
  have hN' : (N : PadicAlgCl p) = ∑ i ∈ Finset.range N, (1 - (a / b) ^ i) := by
    rw [Finset.sum_sub_distrib, hs, sub_zero]
    simp
  have : ‖(N : PadicAlgCl p)‖ < 1 := by
    rw [hN']
    exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun i _ => key i) u1
  rw [norm_natCast_of_not_dvd hp] at this
  exact lt_irrefl _ this

theorem norm_sub_rootOfUnity_eq_one {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) {a b : PadicAlgCl p}
    (ha : a ^ N = 1) (hb : b ^ N = 1) (hab : a ≠ b) : ‖a - b‖ = 1 := by
  refine le_antisymm ?_ (not_lt.1 fun h => hab (rootOfUnity_eq_of_norm_sub_lt_one₄ hN hp ha hb h))
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max a (-b)).trans ?_
  rw [norm_neg, norm_rootOfUnity₂ hN ha, norm_rootOfUnity₂ hN hb, max_self]

theorem inertia_fix {s : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) {ζ : PadicAlgCl p}
    (hζ : ζ ^ N = 1) : s ζ = ζ := by
  have h := hs ζ (norm_rootOfUnity₂ hN hζ).le
  rw [pow_zero, pow_one] at h
  exact rootOfUnity_eq_of_norm_sub_lt_one₄ hN hp (by rw [← map_pow, hζ, map_one]) hζ h

theorem rootOfUnity_mem_tilt_per {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) {ζ : PadicAlgCl p} (hζ : ζ ^ N = 1) :
    ζ ∈ Blk.Tilt.per p (PadicHodge.Qp p) := by
  refine ⟨N.totient, Nat.totient_pos.2 hN, ?_⟩
  have hm : p ^ N.totient ≡ 1 [MOD orderOf ζ] :=
    (Nat.ModEq.pow_totient (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hp)).of_dvd
      (orderOf_dvd_of_pow_eq_one hζ)
  rw [← pow_mod_orderOf, hm, pow_mod_orderOf, pow_one]

theorem exists_fD_rootOfUnity_eq_aD {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) {ζ : PadicAlgCl p} (hζ : ζ ^ N = 1) :
    ∃ t : PadicHodge.Ainf p, PadicHodge.G.fD p ζ = PadicHodge.aD p t := by
  obtain ⟨x, ⟨n, n0, hx⟩, hu⟩ := Blk.Tilt.exists_untilt_per (rootOfUnity_mem_tilt_per hN hp hζ)
  refine ⟨PadicHodge.tm x, PadicHodge.G.int_inj (PadicHodge.G.isIntegral_algClosureToBdRPlus ζ) ?_ ?_⟩
  · refine ⟨Polynomial.X ^ p ^ n - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
    · rw [Polynomial.degree_X]
      exact_mod_cast Nat.one_lt_pow n0.ne' (Fact.out : p.Prime).one_lt
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, ← map_pow, PadicHodge.tm, ← map_pow, hx,
        sub_self]
  · rw [PadicHodge.G.thetaBdR_algClosureToBdRPlus, PadicHodge.G.thetaBdR_ainfToBdRPlus, PadicHodge.θ, PadicHodge.tm, WittVector.fontaineTheta_teichmuller]
    exact hu.symm

end ArtinAllFieldsProofs.UnramifiedExtensionBasis
