import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.ValuationsAndInertia.BinomialGenerators

noncomputable section
namespace ProPGrothendieck.Birational₂
open Polynomial IntermediateField
theorem not_isPrimitiveRoot_padic_of_lt {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : p < q) (ζ : ℚ_[p]) : ¬ IsPrimitiveRoot ζ q := fun a => by
  obtain ⟨ζ, rfl⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = ζ := ⟨⟨ζ, ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hq.out.ne_zero).1 (by rw [← norm_pow, a.pow_eq_one, norm_one])).le⟩, rfl⟩
  have b : IsPrimitiveRoot ζ q := a.of_map_of_injective (f := PadicInt.Coe.ringHom) Subtype.val_injective
  have c : PadicInt.toZMod ζ ^ q = 1 := by rw [← map_pow, b.pow_eq_one, map_one]
  by_cases e : PadicInt.toZMod ζ = 1
  · have := congrArg PadicInt.toZMod (b.geom_sum_eq_zero hq.out.one_lt)
    simp only [map_sum, map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_one, map_zero, ZMod.natCast_eq_zero_iff] at this
    exact h.ne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 this)
  · have := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (a := PadicInt.toZMod ζ) fun z => by simp [z, hq.out.ne_zero] at c)
    rw [orderOf_eq_prime c e] at this
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) this
    omega
theorem pow_ne_prime_of_isAbelianGalois {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : p < q) {k L : Type} [Field k] [Field L] [Algebra k L] [IsAbelianGalois k L] (ι : k →+* ℚ_[p]) (b : L) : b ^ q ≠ p := fun e => by
  have n : ∀ c : k, c ^ q ≠ p := fun c o => by
    have := congrArg (fun x => (ι x).valuation) o
    simp only [map_pow, map_natCast, Padic.valuation_pow, Padic.valuation_p] at this
    exact hq.out.ne_one (Int.ofNat_isUnit.1 (IsUnit.of_mul_eq_one _ this) |> Nat.isUnit_iff.1)
  have i : IsIntegral k b := Algebra.IsIntegral.isIntegral b
  have := adjoin.finiteDimensional i
  have r : Module.finrank k k⟮b⟯ = q := by
    rw [adjoin.finrank i, ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hq.out n) (by simp [e]) (monic_X_pow_sub_C _ hq.out.ne_zero), natDegree_X_pow_sub_C]
  obtain ⟨c, e'⟩ : ∃ c : k⟮b⟯, c ^ q = p := ⟨AdjoinSimple.gen k b, Subtype.ext (by simpa using e)⟩
  obtain ⟨σ, s⟩ : ∃ σ : k⟮b⟯ ≃ₐ[k] k⟮b⟯, σ c ≠ c := by
    by_contra! o
    obtain ⟨x, rfl⟩ := mem_bot.1 ((IsGalois.mem_bot_iff_fixed c).2 o)
    exact n x ((algebraMap k k⟮b⟯).injective (by rw [map_pow, e', map_natCast]))
  have c0 : c ≠ 0 := fun o => s (by simp [o])
  have z : IsPrimitiveRoot (σ c / c) q := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (by
    rw [div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ c0), e', map_natCast]) fun o => s ((div_eq_one_iff_eq c0).1 o))
  generalize σ c / c = ζ at z
  have d := natDegree_le_of_dvd (minpoly.dvd k ζ (p := cyclotomic q k) (by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact z.isRoot_cyclotomic hq.out.pos)) (cyclotomic_ne_zero q k)
  rw [natDegree_cyclotomic, Nat.totient_prime hq.out] at d
  obtain ⟨x, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (((Nat.dvd_prime hq.out).1 (r ▸ minpoly.degree_dvd (Algebra.IsIntegral.isIntegral ζ))).resolve_right (by omega))
  exact not_isPrimitiveRoot_padic_of_lt h _ ((z.of_map_of_injective (algebraMap k k⟮b⟯).injective).map_of_injective ι.injective)
theorem exists_functionField_with_primitiveRoots {p : ℕ} [hp : Fact p.Prime] (d : ℕ) {k : Type} [Field k] (ι : k →+* ℚ_[p]) : ∃ (X : Fd) (_ : Algebra k X.L), IsGalois k X.L ∧ X.d = d + 1 ∧ HyperbolicCurves.MissesAlgebraicNumber X.L ∧ ¬ IsAlgClosed X.L ∧
    IsGaloisOrFiniteTower k 1 X.L ∧ ∀ n, ∃ z : X.L, IsPrimitiveRoot z (p ^ n) := by
  have := ι.charZero
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L), IsCyclotomicExtension Set.univ k L :=
    ⟨_, _, _, isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot Set.univ k (AlgebraicClosure k) fun n _ o =>
      have : NeZero n := ⟨o⟩
      HasEnoughRootsOfUnity.exists_primitiveRoot _ n⟩
  have := IsCyclotomicExtension.isAbelianGalois Set.univ k L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (_ : IsAlgClosed Ω) (t : Fin (d + 1) → Ω), IsTranscendenceBasis L t :=
    have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin (d + 1)) L)) (nonZeroDivisors (MvPolynomial (Fin (d + 1)) L))
    ⟨AlgebraicClosure (FractionRing (MvPolynomial (Fin (d + 1)) L)), inferInstance, inferInstance, inferInstance, _,
      ((IsTranscendenceBasis.mvPolynomial (Fin (d + 1)) L).algebraMap_comp (A := FractionRing (MvPolynomial (Fin (d + 1)) L))).algebraMap_comp⟩
  have := ht.isAlgebraic_field
  have e : Algebra.trdeg L (adjoin L (Set.range t)) = d + 1 := by
    have := trdeg_add_eq L (adjoin L (Set.range t)) (A := Ω)
    rw [trdeg_eq_zero (A := Ω), add_zero, ← ht.cardinalMk_eq_trdeg] at this
    simpa using this
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have := Fact.mk hq
  have mi : HyperbolicCurves.MissesAlgebraicNumber L := ⟨X ^ q - C (p : ℤ), by rw [natDegree_X_pow_sub_C]; exact hq.pos, fun s => by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at s
    obtain ⟨b, o⟩ := s.exists_eval_eq_zero (by rw [degree_X_pow_sub_C hq.pos]; exact_mod_cast hq.ne_zero)
    exact pow_ne_prime_of_isAbelianGalois h ι b (by simpa [sub_eq_zero] using o)⟩
  exact ⟨{ L := L, Ω := Ω, F := adjoin L (Set.range t), fg := fg_adjoin_of_finite (Set.finite_range t), tr := by rw [e]; simp }, ‹Algebra k L›, (inferInstance : IsGalois k L), e, mi,
    fun _ => mi.elim fun f a => a.2 (IsAlgClosed.splits _), ⟨k, _, ‹Algebra k L›, .inl (inferInstance : IsGalois k L), inferInstance, inferInstance⟩,
    fun n => IsCyclotomicExtension.exists_isPrimitiveRoot k L (S := Set.univ) trivial (pow_ne_zero n hp.out.ne_zero)⟩
theorem not_isGaloisOrFiniteTower_zero_of_primitiveRoots {p : ℕ} [Fact p.Prime] {L : Type} [Field L] (h : ∀ n, ∃ z : L, IsPrimitiveRoot z (p ^ n)) : ¬ IsGaloisOrFiniteTower ℚ_[p] 0 L := by
  rintro ⟨_, _⟩
  have : IsAlgClosure ℚ_[p] (AlgebraicClosure L) := ⟨inferInstance, Algebra.IsAlgebraic.trans _ L _⟩
  obtain ⟨n, a⟩ := (k0a_holds p ℚ_[p] (normalClosure ℚ_[p] L (AlgebraicClosure L)) (.inr ⟨.refl _⟩)).1
  obtain ⟨z, b⟩ := h n
  exact a _ (b.map_of_injective (algebraMap L _).injective)
theorem metabelianQuotients_holds : ProPGrothendieck.Birational₂.TowerExamplesInEveryDimension := by
  intro p d _
  obtain ⟨X, _, a1, a2, a3, a4, a5, a6⟩ := exists_functionField_with_primitiveRoots d (algebraMap ℚ ℚ_[p])
  obtain ⟨Y, -, -, b2, -, b4, b5, b6⟩ := exists_functionField_with_primitiveRoots d (RingHom.id ℚ_[p])
  exact ⟨X, Y, ⟨a4, a4, .inl ⟨a5, a5⟩⟩, ⟨b4, b4, .inr ⟨b5, b5, not_isGaloisOrFiniteTower_zero_of_primitiveRoots b6, not_isGaloisOrFiniteTower_zero_of_primitiveRoots b6⟩⟩, a5, b5, a2, b2, ⟨ℚ, _, _, a1, ℚ_[p], _, _, fg_top _ _, ⟨algebraMap _ _⟩⟩, a3, fun n => ⟨a6 n, b6 n⟩⟩
end ProPGrothendieck.Birational₂
