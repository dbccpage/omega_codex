import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageChebotarev
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule EllipticTateModule.Se
noncomputable section
namespace ModularityOverCMFields.ComplexAutTranscendental

theorem bounded_part_primes_of_chebotarev (hCh : CharactersWithLocalConditions.Chebotarev) : ModularityOverCMFields.Z.ChebotarevBoundedPrimePart := by
  intro N N' σ B hN hNN' hN' fN' hσ
  have := nf (⊥ : Fld)
  have nN : IsGaloisOverRat₂ N := fun g => hN.2 g (Gal_bot g)
  have nN' : IsGaloisOverRat₂ N' := fun g => hN'.2 g (Gal_bot g)
  have fN : FiniteDimensional ℚ N := Module.Finite.of_injective
    (IntermediateField.inclusion hNN').toLinearMap (IntermediateField.inclusion hNN').injective
  have : (Gal N').Normal := ⟨fun x hx g => nN' g x hx⟩
  have : Finite (G ⧸ Gal N') := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N')
  have : (Gal N').FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set n := (Gal N').index
  have n0 : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have gN : ∀ τ : G, τ ^ n ∈ Gal N' := fun τ => Subgroup.pow_index_mem _ τ
  obtain ⟨c, τ, hτ⟩ := MoretBaillyTheory.BigImageEllipticCurve.pk0 σ n n0 (B.filter Nat.Prime) fun p hp => (Finset.mem_filter.1 hp).2
  refine ⟨c, fun b => ?_⟩
  obtain ⟨n1, hn1⟩ := ram_bound fN'
  set Mc := ∏ p ∈ B.filter Nat.Prime, p ^ c
  have M0 : 0 < Mc := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have := fd_cyc M0
  obtain ⟨Ω, fΩ, hΩ, nΩ⟩ := exists_normal (N' ⊔ cyc Mc)
  obtain ⟨P₂, hP₂, o, -, φ, f1, f2⟩ := hCh ⊥ Ω fΩ (IsGaloisOverRat₂.over nΩ bot_le) (σ * τ ^ n) (Gal_bot _)
    ((Finset.range (b + n1 + 1) ∪ B).filter Nat.Prime) (by simp)
  obtain ⟨l, lp, lP⟩ := exists_prime_under P₂
  have : Fact l.Prime := ⟨lp⟩
  have lB : ∀ p ∈ B, p.Prime → p ≠ l := fun p hp pp e => o l (by simp [pp, ← e, hp]) lP
  have hbl : b + n1 < l := by_contra fun c => o l (by simp [lp]; omega) lP
  have hΩN : Gal Ω ≤ Gal N' := Gal_anti (le_sup_left.trans hΩ)
  have ine : Ine P₂ ≤ Gal N' := hn1 l lp (by omega) P₂ hP₂ lP
  have hg : σ * τ ^ n ∈ Gal N := mul_mem hσ (Gal_anti hNN' (gN τ))
  have hφ : φ ∈ Gal N := by simpa [mul_assoc] using mul_mem hg (inv_mem (Gal_anti hNN' (hΩN f2)))
  have hsp : SplC l N := fun P' hP' h' =>
    dec_all nN lp hP₂ lP (dec_le fN hP₂ (ine.trans (Gal_anti hNN')) f1 hφ) P' hP' h'
  have hnd : ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1 := fun p hp pp d => by
    obtain ⟨ζ, hz, hne⟩ := hτ p (Finset.mem_filter.2 ⟨hp, pp⟩)
    have nd : ¬ l ∣ p ^ c := fun c' =>
      lB p hp pp ((Nat.prime_dvd_prime_iff_eq lp pp).1 (lp.dvd_of_dvd_pow c')).symm
    have e1 := frob_root hP₂ lp lP f1 nd hz 1
    have zM : ζ ∈ Ω := hΩ (le_sup_right (a := N') (IntermediateField.subset_adjoin _ _ (show ζ ^ Mc = 1 by
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p => p ^ c) (Finset.mem_filter.2 ⟨hp, pp⟩)
      rw [show Mc = _ from hm, pow_mul, hz, one_pow])))
    have e3 : (φ⁻¹ * (σ * τ ^ n)) ζ = ζ := mem_Gal.1 f2 ζ zM
    have e5 : (σ * τ ^ n) ζ = φ ζ := by
      have := congrArg φ e3; rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    have e4 : ζ ^ l = ζ := by
      obtain ⟨m, hm⟩ := d
      rw [← Nat.sub_add_cancel lp.one_le, pow_succ, hm, pow_mul, hz, one_pow, one_mul]
    rw [pow_one, pow_one, e4] at e1
    exact hne (e5.trans e1)
  refine ⟨l, lp, by omega, hsp, hnd, P₂, φ, hP₂, lP, f1, ?_⟩
  have := mul_mem (gN τ) (inv_mem (hΩN f2))
  simpa [mul_assoc] using this

end ModularityOverCMFields.ComplexAutTranscendental
