import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.KummerEmbedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module PadicSections.B
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis IsPrincipalDivisorOf)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {f g : L} {D E : HDiv k L}
theorem hasDivisor_div (a : IsPrincipalDivisorOf f D) (b : IsPrincipalDivisorOf g E) : IsPrincipalDivisorOf (f / g) (D - E) :=
  ⟨div_ne_zero a.1 b.1, fun V t h => by rw [map_div₀, a.2 V t h, b.2 V t h, Finsupp.sub_apply, zpow_sub₀ (Voc_unif_ne_zero V h)]⟩
theorem hasDivisor_pow (a : IsPrincipalDivisorOf f D) (n : ℕ) : IsPrincipalDivisorOf (f ^ n) (n • D) :=
  ⟨pow_ne_zero _ a.1, fun V t h => by rw [map_pow, a.2 V t h, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]⟩
variable [IsAlgClosed k] (ff : IsFunField k L)
include ff
theorem hasDivisor_unique (a : IsPrincipalDivisorOf f D) (b : IsPrincipalDivisorOf f E) : D = E := Finsupp.ext fun V => by
  obtain ⟨t, h⟩ := (Pf.curveLemma_CI1_Base k L ff).2.1 V
  exact zpow_right_injective₀ (zero_lt_iff.2 (Voc_unif_ne_zero V h)) h.1.ne ((a.2 V t h).symm.trans (b.2 V t h))
theorem exists_const_of_divisor_zero (a : IsPrincipalDivisorOf f (0 : HDiv k L)) : ∃ c, algebraMap k L c = f := by
  obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, Submodule.subset_span fun V t _ => by simp⟩ : LSp (0 : HDiv k L)) fun e => one_ne_zero (congrArg Subtype.val e)).1
    (Pf.curveLemma_CI1_Base k L ff).2.2.2.1 ⟨f, Submodule.subset_span fun V t h => by simp [a.2 V t h]⟩
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans (congrArg Subtype.val e)⟩
end
theorem curveKummerClass_of_freeValues (rb : ProPGrothendieck.AbsoluteGenusZero.CompleteCurveMapsFreeValues) : ProPGrothendieck.AbsoluteGenusZero.N.CurveKummerClassStatement := by
  intro p hp F _ _ _ C cv
  obtain ⟨g, x, ⟨_, _, _, hg⟩, bj, -⟩ := rb p (Qb p) F C ⟨RingHom.id _⟩ cv
  have ff : IsFunField (Qb p) C := PadicSections.K.isFunField_of_finite_ratFunc _ _
  have p0 : ∀ n, p ^ n ≠ 0 := fun n => pow_ne_zero _ hp.out.ne_zero
  refine ⟨ff, fun ξ hξ T => ?_⟩
  obtain ⟨E, ie, hE⟩ := exists_injective_kummer_embedding hξ cv (fun v y => ∃ (n : ℕ) (D : HDiv (Qb p) C) (f : C), T.b v = QuotientAddGroup.mk D ∧ IsPrincipalDivisorOf f (p ^ n • D) ∧ y ^ p ^ n = f) (fun v => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖v‖ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
    obtain ⟨D, e⟩ := QuotientAddGroup.mk_surjective (T.b v)
    have : T.b (p ^ n • v) = 0 := (T.ker _).2 fun i => by
      rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ ((norm_nonneg _).trans_lt hn), mul_one]
      exact (norm_le_pi_norm v i).trans hn.le
    rw [map_nsmul, ← e, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at this
    obtain ⟨f, a⟩ := this
    obtain ⟨y, o⟩ := IsAlgClosed.exists_pow_nat_eq (f : F) (Nat.pos_of_ne_zero (p0 n))
    exact ⟨y, n, D, f, e.symm, a, o⟩) (by
    rintro v v' y y' ⟨n, D, f, a, b, c⟩ ⟨n', D', f', a', b', c'⟩
    refine ⟨n + n', D - D', f ^ p ^ n' / f' ^ p ^ n, by rw [map_sub, a, a', QuotientAddGroup.mk_sub], ?_, ?_⟩
    · have := hasDivisor_div (hasDivisor_pow b (p ^ n')) (hasDivisor_pow b' (p ^ n))
      rwa [smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm n', ← smul_sub] at this
    · show _ = (f : F) ^ _ / (f' : F) ^ _
      rw [← c, ← c', ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm n', div_pow]) (by
    rintro v y ⟨n, D, f, a, b, c⟩
    exact ⟨fun o => b.1 (Subtype.ext (by rw [← c, o, zero_pow (p0 n)]; rfl)), n, c ▸ f.2⟩) (by
    rintro v y ⟨n, D, f, a, b, c⟩
    rw [← T.ker, a, QuotientAddGroup.eq_zero_iff]
    refine ⟨fun m => ?_, fun ⟨t, s⟩ => ?_⟩
    · obtain rfl : (⟨y, m⟩ : C) ^ p ^ n = f := Subtype.ext c
      have y0 : (⟨y, m⟩ : C) ≠ 0 := fun o => b.1 (by rw [o, zero_pow (p0 n)])
      obtain ⟨D', o⟩ := (Pf.curveLemma_CI1_Base _ _ ff).2.2.1 _ y0
      obtain rfl : D = D' := nsmul_right_injective (p0 n) (hasDivisor_unique ff b (hasDivisor_pow ⟨y0, o⟩ _))
      exact ⟨_, y0, o⟩
    have := hasDivisor_div b (hasDivisor_pow (f := t) s (p ^ n))
    rw [sub_self] at this
    obtain ⟨z, e⟩ := exists_const_of_divisor_zero ff this
    have t0 : (t : F) ≠ 0 := fun o => s.1 (Subtype.ext o)
    have i : IsIntegral (Qb p) (y / t) := IsIntegral.of_pow (Nat.pos_of_ne_zero (p0 n)) (by
      rw [div_pow, c, show (f : F) / (t : F) ^ p ^ n = algebraMap _ F z from (congrArg Subtype.val e).symm]
      exact isIntegral_algebraMap)
    obtain ⟨r, o⟩ := i.mem_range_algebraMap_of_minpoly_splits (K := Qb p) (IsAlgClosed.splits _)
    rw [← div_mul_cancel₀ y t0, ← o]
    exact mul_mem (C.algebraMap_mem r) t.2) (by
    rintro v y ⟨n, D, f, -, b, c⟩ V pl
    suffices ∃ t : C, (V.comap (algebraMap C F)).valuation (f * t ^ p ^ n) = 1 by
      obtain ⟨t, o⟩ := this
      have z : f * t ^ p ^ n ≠ 0 := fun e => by simp [e] at o
      have a : V.valuation (algebraMap C F (f * t ^ p ^ n)) ≤ 1 := (V.valuation_le_one_iff _).2 ((ValuationSubring.valuation_le_one_iff (V.comap (algebraMap C F)) _).1 o.le)
      have a' : V.valuation (algebraMap C F (f * t ^ p ^ n)⁻¹) ≤ 1 := (V.valuation_le_one_iff _).2 ((ValuationSubring.valuation_le_one_iff (V.comap (algebraMap C F)) _).1 (by rw [map_inv₀, o, inv_one]))
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 z)))] at a'
      refine ⟨t, t.2, (pow_eq_one_iff_of_nonneg zero_le' (p0 n)).1 ?_⟩
      rw [← map_pow, mul_pow, c]
      exact a.antisymm a'
    by_cases o : V.comap (algebraMap C F) = ⊤
    · have a : ∀ z, (V.comap (algebraMap C F)).valuation z ≤ 1 := fun z => (ValuationSubring.valuation_le_one_iff _ _).2 (o ▸ ValuationSubring.mem_top z)
      have a' := a f⁻¹
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 b.1))] at a'
      exact ⟨1, by rw [one_pow, mul_one]; exact (a f).antisymm a'⟩
    let W : HPlace (Qb p) C := ⟨_, fun c => pl.2 _ (isAlgebraic_algebraMap c), o⟩
    obtain ⟨t, h⟩ := (Pf.curveLemma_CI1_Base _ _ ff).2.1 W
    refine ⟨t ^ (-D W), show W.1.valuation _ = 1 from ?_⟩
    rw [map_mul, b.2 W t h, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Voc_unif_ne_zero W h), Finsupp.smul_apply, nsmul_eq_mul, neg_mul, mul_comm, add_neg_cancel, zpow_zero])
  let e : PadicH1OfSubfield p C ≃ₗ[ℚ_[p]] (Fin g ⊕ Fin g → ℚ_[p]) := LinearEquiv.ofBijective (LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _) bj
  have := e.symm.finiteDimensional
  obtain ⟨g', gn⟩ := (Pf.curveLemma_CI1_Base _ _ ff).1
  refine ⟨E.linearEquivOfInjective ie ?_, hξ, fun v n D f y a b c => hE v y n ⟨n, D, f, a, b, c⟩ (c ▸ f.2)⟩
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    PadicSections.G.ArtinSchreierPicard.torsionBasis_rank_eq_two_mul_genus Pf.principalDivisorDegreeZero_holds₂ Pf.picTorsionCardCharZeroOrFinite_holds (.inl inferInstance) ff g' gn (Nat.cast_ne_zero.2 hp.out.ne_zero) T, PadicSections.K.eq_gen_of_isGenus ff gn, hg, two_mul]
end ProPGrothendieck.AbsoluteGenusZero.N
