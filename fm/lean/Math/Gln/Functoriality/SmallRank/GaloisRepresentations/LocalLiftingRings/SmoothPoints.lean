import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.PowerSeriesCriterion

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPolynomial

namespace LocalLiftingRing.A

theorem dom_of_lifts {E R : Type} [Field E] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra E R] (x : R →ₐ[E] E) (hL : LiftingRingComputation.Lifts E R) : IsDomain R := by
  obtain ⟨n, r, hr, hi⟩ := LiftingRingComputation.exists_gens x (maximalIdeal R).fg_of_isNoetherianRing
  let e := fun N => AlgEquiv.ofBijective (Ideal.quotientMapₐ _ _ (LiftingRingComputation.pow_le_comap (E := E) hr N))
    ⟨Ideal.quotientMap_injective' (H := LiftingRingComputation.pow_le_comap (E := E) hr N)
      (LiftingRingComputation.comap_pow' x hL hr hi N), LiftingRingComputation.psi_surj x hr N⟩
  have he : ∀ {a b : ℕ} (h : a ≤ b) (q : LiftingRingComputation.TruncatedPolynomialRing E n b),
      Ideal.Quotient.factorₐ E (Ideal.pow_le_pow_right h) (e b q) =
        e a (Ideal.Quotient.factorₐ E (Ideal.pow_le_pow_right h) q) := fun h q => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  let F : R →ₐ[E] AdicCompletion (idealOfVars (Fin n) E) (MvPolynomial (Fin n) E) :=
    AdicCompletion.liftAlgHom _ (fun N => (e N).symm.toAlgHom.comp (Ideal.Quotient.mkₐ E _))
      fun {a b} h => AlgHom.ext fun y => (e a).injective (by
        rw [AlgHom.comp_apply, ← he h]
        simp)
  have hF : ∀ N y, AdicCompletion.evalₐ _ N (F y) = (e N).symm (Ideal.Quotient.mk _ y) :=
    fun N y => AdicCompletion.evalₐ_liftAlgHom _ _ _ N y
  have : IsDomain (MvPowerSeries (Fin n) E) := NoZeroDivisors.to_isDomain _
  have := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) E).symm.toMulEquiv.isDomain _
  refine Function.Injective.isDomain F ((injective_iff_map_eq_zero F).2 fun y hy =>
    haus_eq (I := maximalIdeal R) fun N => ?_)
  have := hF N y
  rw [hy, map_zero, eq_comm, map_eq_zero_iff _ (e N).symm.injective] at this
  simpa using Ideal.Quotient.eq_zero_iff_mem.1 this

variable {l : ℕ} [Fact l.Prime]

noncomputable def oe (E : Cf l) : OE E →+* E :=
  (OE E).subtype.codRestrict E fun o => o.2.1

theorem frac (E : Cf l) : @IsFractionRing (OE E) _ E _ (oe E).toAlgebra := by
  let := (oe E).toAlgebra
  have : FaithfulSMul (OE E) E := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
    Subtype.ext (congrArg (fun z : E => (z : Ql l)) h)
  refine .of_field _ _ fun z => ?_
  by_cases h : ‖(z : Ql l)‖ ≤ 1
  · exact ⟨⟨z, mem_coefficientRing_iff.2 ⟨z.2, h⟩⟩, 1, by rw [map_one, div_one]; rfl⟩
  · refine ⟨1, ⟨z⁻¹, mem_coefficientRing_iff.2 ⟨inv_mem z.2, ?_⟩⟩, ?_⟩
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
    · rw [map_one, one_div, eq_comm, inv_eq_iff_eq_inv]; rfl

theorem _root_.LocalLiftingRing.formallySmoothLocallyDomain_holds : T.FormallySmoothLocallyDomain := fun l _ E A _ _ _ x hs hx a b hab => by
  let := (oe E).toAlgebra
  have := frac E
  have := RingHom.ker_isPrime x
  let S := Localization.AtPrime (RingHom.ker x)
  have hu : ∀ o : nonZeroDivisors (OE E), IsUnit (algebraMap (OE E) S o) := fun o => by
    rw [IsScalarTower.algebraMap_apply (OE E) A S]
    refine IsLocalization.map_units S (⟨_, fun h => nonZeroDivisors.coe_ne_zero o ?_⟩ :
      (RingHom.ker x).primeCompl)
    exact Subtype.ext ((x.commutes o).symm.trans h)
  let : Algebra E S := (IsLocalization.lift hu).toAlgebra
  have hE : ∀ o : OE E, algebraMap E S (oe E o) = algebraMap A S (algebraMap _ _ o) := fun o =>
    IsLocalization.lift_eq hu o
  have ext : ∀ (B : Type) [CommRing B] [Algebra E B] (f : A →+* B),
      (∀ o : OE E, f (algebraMap _ A o) = algebraMap E B (oe E o)) →
      (∀ y : (RingHom.ker x).primeCompl, IsUnit (f y)) →
      ∃ F : S →ₐ[E] B, ∀ a, F (algebraMap A S a) = f a := fun B _ _ f h1 h2 =>
    ⟨⟨IsLocalization.lift h2, fun z => RingHom.congr_fun (IsLocalization.ringHom_ext
      (nonZeroDivisors (OE E)) (j := (IsLocalization.lift h2).comp (algebraMap E S))
      (k := algebraMap E B) (RingHom.ext fun o => (congrArg (IsLocalization.lift h2) (hE o)).trans
        ((IsLocalization.lift_eq h2 _).trans (h1 o)))) z⟩, IsLocalization.lift_eq h2⟩
  obtain ⟨X, -⟩ := ext E ((x : A →+* Ql l).codRestrict E hx) (fun o => Subtype.ext (x.commutes o))
    fun y => IsUnit.mk0 _ fun h => y.2 (congrArg Subtype.val h)
  have hD : IsDomain S := dom_of_lifts X fun B C _ _ _ _ hB hC φ hφ f => by
    obtain ⟨f', h1, h2⟩ := hs B C hB hC φ hφ ((f : S →+* C).comp (algebraMap A S)) fun o =>
      (congrArg f (hE o).symm).trans (f.commutes _)
    have := hB.2.1
    have := hC.2.1
    have := IsLocalHom.of_surjective (φ : B →+* C) hφ
    obtain ⟨F, hF⟩ := ext B f' h1 fun y => (isUnit_map_iff (φ : B →+* C) _).1 (by
      rw [← RingHom.comp_apply, h2]
      exact (IsLocalization.map_units S y).map f)
    refine ⟨F, AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (RingHom.ker x).primeCompl
      (RingHom.ext fun a => ?_))⟩
    exact (congrArg φ (hF a)).trans (RingHom.congr_fun h2 a)
  have h0 : algebraMap A S a * algebraMap A S b = 0 := by rw [← map_mul, hab, map_zero]
  rcases mul_eq_zero.1 h0 with h | h <;>
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker x).primeCompl S _).1 h
  exacts [⟨c, c.2, .inl hc⟩, ⟨c, c.2, .inr hc⟩]

end LocalLiftingRing.A
