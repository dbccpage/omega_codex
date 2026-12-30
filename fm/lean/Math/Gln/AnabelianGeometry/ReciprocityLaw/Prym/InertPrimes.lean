import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.WeilTrace
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Cyclotomic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open NumberField Filter Polynomial

theorem Cyclotomic.exists_absNorm_eq (hC : Step.Chebotarev) {K : Type} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (h : Irreducible (cyclotomic n K)) (u : (ZMod n)ˣ) {S : Set (Place K)}
    (hS : S.HasDirichletDensity 1) :
    ∃ v ∈ S, (n : 𝓞 K) ∉ v.asIdeal → (v.asIdeal.absNorm : ZMod n) = u := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  have hu := hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := K) (x := ζ ^ u.1.val)
    (Algebra.IsAlgebraic.isAlgebraic ζ) (by
      rw [← hζ.minpoly_eq_cyclotomic_of_irreducible h, hu.minpoly_eq_cyclotomic_of_irreducible h,
        minpoly.aeval])
  obtain ⟨τ, ⟨v, hv, hτ⟩, e⟩ := (hC K S hS).exists_mem_open
    ((stabilizer_isOpen_of_isIntegral (K := K) ζ).preimage (continuous_const_mul σ⁻¹)) ⟨σ, by simp⟩
  refine ⟨v, hv, fun hn => ?_⟩
  replace e : τ ζ = σ ζ := σ.symm_apply_eq.1 e
  rw [hσ, Motives.frobenius_apply_of_pow_eq_one hτ hn hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff] at e
  simpa using e

theorem eventually_exists_inert_place (hC : Step.Chebotarev) (K : Type) [Field K] [NumberField K] :
    ∀ᶠ ℓ : ℕ in atTop, ℓ.Prime → ∀ S : Set (Place K), S.HasDirichletDensity 1 → ∃ v ∈ S,
      ∀ (p : ℕ) [Fact p.Prime], (p : 𝓞 K) ∈ v.asIdeal → p ≠ ℓ →
        ∀ a m : ℕ, Irreducible (cyclotomic (ℓ ^ a * p ^ m) ℚ_[p]) := by
  filter_upwards [eventually_ne_atTop 2, eventually_gt_atTop (discr K).natAbs] with ℓ h2 hK hℓ S hS
  have := Fact.mk hℓ
  have hd : ¬ (ℓ : ℤ) ∣ discr K := fun e =>
    (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 e)).not_gt hK
  obtain ⟨u, hu⟩ :=
    isCyclic_iff_exists_orderOf_eq_natCard.1 (ZMod.isCyclic_units_of_prime_pow ℓ hℓ h2 2)
  obtain ⟨v, hv, hvu⟩ :=
    Cyclotomic.exists_absNorm_eq hC (Cyclotomic.irreducible_of_not_dvd_discr K hd 2) u hS
  refine ⟨v, hv, fun p hp hpv hne a => ?_⟩
  have hc := (Nat.coprime_primes hp.out hℓ).2 hne
  have hnot {n : ℕ} (h : p.Coprime n) : (n : 𝓞 K) ∉ v.asIdeal := fun hn =>
    let ⟨x, y, e⟩ := h.cast (R := 𝓞 K)
    v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ x hpv) (Ideal.mul_mem_left _ y hn))
  obtain ⟨q, f, -, hqv, hq, hf⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  obtain rfl : p = q := by_contra fun e => hnot ((Nat.coprime_primes hp.out hq).2 e) hqv
  refine Cyclotomic.irreducible_padic (hp.out.coprime_iff_not_dvd.1 (hc.pow_right a))
    (Cyclotomic.orderOf_eq_totient hℓ h2 hc ?_ a)
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, ← hu, ← orderOf_units,
    ← hvu (hnot (hc.pow_right 2)), hf, Nat.cast_pow]
  exact orderOf_pow_dvd f

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
