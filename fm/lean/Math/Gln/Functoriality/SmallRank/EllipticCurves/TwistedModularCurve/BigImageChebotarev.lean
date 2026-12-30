import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageStatements
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule EllipticTateModule.Se
noncomputable section
namespace MoretBaillyTheory.BigImageEllipticCurve

lemma pk0 (σ : G) (n : ℕ) (n0 : n ≠ 0) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ (c : ℕ) (τ : G), ∀ p ∈ B, ∃ ζ : Qb, ζ ^ p ^ c = 1 ∧ (σ * τ ^ n) ζ ≠ ζ := by
  have := nf (⊥ : Fld)
  obtain ⟨Q, hQ, hcard⟩ := (Nat.infinite_setOfPred_prime.sdiff B.finite_toSet).exists_subset_card_eq (B.card + 1)
  have qp : ∀ q ∈ Q, q.Prime ∧ q ∉ B := fun q hq => by
    have := hQ (Finset.mem_coe.2 hq)
    exact ⟨this.1, fun c => this.2 (Finset.mem_coe.2 c)⟩
  have ex : ∀ q, q ∈ Q → ∃ τ : G, ∀ m : ℕ, ¬ q ∣ m → ∀ z : Qb, z ^ m = 1 → (τ ^ n) z = z ^ q ^ n := by
    intro q hq
    obtain ⟨P, hP, hqP⟩ := exists_over (qp q hq).1
    obtain ⟨τ, hτ⟩ := exists_frob ⊥ P
    exact ⟨τ, fun m hm z hz => frob_root hP (qp q hq).1 hqP hτ hm hz n⟩
  choose! τ hτ using ex
  refine ⟨Q.sup fun q => q ^ n, ?_⟩
  set c := Q.sup fun q => q ^ n with hc
  by_contra hno
  have bad : ∀ q ∈ Q, ∃ p ∈ B, ∀ ζ : Qb, ζ ^ p ^ c = 1 → (σ * τ q ^ n) ζ = ζ := fun q _ => by
    by_contra h
    push Not at h
    exact hno ⟨τ q, h⟩
  choose! f hf hf' using bad
  obtain ⟨q, hq, q', hq', ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Q) (t := B)
    (by omega) hf
  have pp := hB _ (hf q hq)
  set p := f q with hp
  have : NeZero (p ^ c) := ⟨pow_ne_zero _ pp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ c)
  have nd : ∀ r ∈ Q, ¬ r ∣ p ^ c := fun r hr d => (qp r hr).2 (by
    rw [(Nat.prime_dvd_prime_iff_eq (qp r hr).1 pp).1 ((qp r hr).1.dvd_of_dvd_pow d)]
    exact hf q hq)
  have a := hf' q hq ζ hζ.pow_eq_one
  have a' := hf' q' hq' ζ (e ▸ hζ.pow_eq_one)
  rw [AlgEquiv.mul_apply, hτ q hq _ (nd q hq) ζ hζ.pow_eq_one] at a
  rw [AlgEquiv.mul_apply, hτ q' hq' _ (nd q' hq') ζ hζ.pow_eq_one] at a'
  have lt : ∀ r ∈ Q, r ^ n < p ^ c := fun r hr =>
    (Finset.le_sup (f := fun q => q ^ n) hr).trans_lt (Nat.lt_pow_self pp.one_lt)
  have := hζ.pow_inj (lt q hq) (lt q' hq') (σ.injective (a.trans a'.symm))
  exact ne (Nat.pow_left_injective n0 this)

theorem bigImageChebotarev_aux (hCh : CharactersWithLocalConditions.Chebotarev) (hI : EllipticTateModule.T.AbelianInertiaImages) (hu : MoretBaillyTheory.T.BigImageUniform) : MoretBaillyTheory.T.BigImageChebotarev := by
  intro k N N' W b σ hTR ov hnD h5N hN hNN' hN' fN' hσ
  have := nf (⊥ : Fld)
  obtain ⟨B, hB⟩ := hu k W hTR ov hnD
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
  obtain ⟨c, τ, hτ⟩ := pk0 σ n n0 (B.filter Nat.Prime) fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨b1, hb1⟩ := hB c
  obtain ⟨n1, hn1⟩ := ram_bound fN'
  set Mc := ∏ p ∈ B.filter Nat.Prime, p ^ c
  have M0 : 0 < Mc := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have := fd_cyc M0
  obtain ⟨Ω, fΩ, hΩ, nΩ⟩ := exists_normal (N' ⊔ cyc Mc)
  obtain ⟨P₂, hP₂, o, -, φ, f1, f2⟩ := hCh ⊥ Ω fΩ (IsGaloisOverRat₂.over nΩ bot_le) (σ * τ ^ n) (Gal_bot _)
    ((Finset.range (b + b1 + n1 + 1) ∪ B).filter Nat.Prime) (by simp)
  obtain ⟨l, lp, lP⟩ := exists_prime_under P₂
  have : Fact l.Prime := ⟨lp⟩
  have lB : ∀ p ∈ B, p.Prime → p ≠ l := fun p hp pp e => o l (by simp [pp, ← e, hp]) lP
  have hbl : b + b1 + n1 < l := by_contra fun c => o l (by simp [lp]; omega) lP
  have hΩN : Gal Ω ≤ Gal N' := Gal_anti (le_sup_left.trans hΩ)
  have ine : Ine P₂ ≤ Gal N' := hn1 l lp (by omega) P₂ hP₂ lP
  have hg : σ * τ ^ n ∈ Gal N := mul_mem hσ (Gal_anti hNN' (gN τ))
  have hφ : φ ∈ Gal N := by simpa [mul_assoc] using mul_mem hg (inv_mem (Gal_anti hNN' (hΩN f2)))
  have hsp : SplC l N := fun P' hP' h' =>
    dec_all nN lp hP₂ lP (dec_le fN hP₂ (ine.trans (Gal_anti hNN')) f1 hφ) P' hP' h'
  have hsp5 : SplC l (tf k W 5) := fun P a b => (hsp P a b).trans (Gal_anti h5N)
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
  obtain ⟨h1, h2⟩ := hb1 l (by omega) hsp5 hnd
  refine ⟨l, ‹_›, by omega, hsp, hn1 l lp (by omega), ⟨P₂, φ, hP₂, lP, f1, ?_⟩, h1, h2⟩
  have := mul_mem (gN τ) (inv_mem (hΩN f2))
  simpa [mul_assoc] using this

end MoretBaillyTheory.BigImageEllipticCurve
