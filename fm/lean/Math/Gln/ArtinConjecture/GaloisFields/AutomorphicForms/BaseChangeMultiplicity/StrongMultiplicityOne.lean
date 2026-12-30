import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnramifiedCharacterCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.StrongMultiplicityOne
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.MultiplicityBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem two_dvd_residueDegree_of_conj_fixed (hU : UnitaryLift.Unr E) (w : AdelicSymplecticBasics.Pl E) (hw : AutomorphyLiftingStatement.conjPlace E w = w) : 2 ∣ SolubleTowers.fQ w := by
  classical
  have := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  have hfin : Finite (𝓞 E ⧸ w.asIdeal) := UnitaryConverseTheorem.UnitaryConverseAssembly.fin_res w
  set c := IsCMField.ringOfIntegersComplexConj E
  have hmem : ∀ x, x ∈ w.asIdeal → c x ∈ w.asIdeal := fun x hx => by
    have e : (AutomorphyLiftingStatement.conjPlace E w).asIdeal = w.asIdeal.comap c.toRingEquiv.toRingHom := rfl
    rw [hw] at e
    rw [e] at hx
    exact hx
  have cc : ∀ x, c (c x) = x := fun x => RingOfIntegers.ext (by simp [c])
  let cb : 𝓞 E ⧸ w.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    Ideal.quotientMap w.asIdeal c.toRingEquiv.toRingHom (fun x hx => hmem x hx)
  have cbmk : ∀ x, cb (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (c x) := fun x => rfl
  have cb2 : ∀ y, cb (cb y) = y := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [cbmk, cbmk, cc]
  obtain ⟨b, hb⟩ := hU w hw
  have cb1 : cb (Ideal.Quotient.mk _ b) ≠ Ideal.Quotient.mk _ b := fun h => by
    rw [cbmk, Ideal.Quotient.eq] at h
    have h1 : w.valuation E (algebraMap (𝓞 E) E (c b - b)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem w (c b - b)).2 h
    have e : algebraMap (𝓞 E) E (c b - b) = star (b : E) - b := by rw [map_sub]; rfl
    rw [e, hb] at h1
    exact lt_irrefl _ h1
  set p := ringChar (𝓞 E ⧸ w.asIdeal)
  have hp : p.Prime := UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ w
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (𝓞 E ⧸ w.asIdeal) p := ringChar.charP _
  letI : Algebra (ZMod p) (𝓞 E ⧸ w.asIdeal) := ZMod.algebra _ p
  let eR : (𝓞 E ⧸ w.asIdeal) ≃+* (𝓞 E ⧸ w.asIdeal) :=
    RingEquiv.ofRingHom cb cb (RingHom.ext cb2) (RingHom.ext cb2)
  let eA : (𝓞 E ⧸ w.asIdeal) ≃ₐ[ZMod p] (𝓞 E ⧸ w.asIdeal) := AlgEquiv.ofRingEquiv (f := eR) (fun x => by
    have := RingHom.ext_zmod (eR.toRingHom.comp (algebraMap (ZMod p) _)) (algebraMap (ZMod p) _)
    exact DFunLike.congr_fun this x)
  have o2 : orderOf eA = 2 := orderOf_eq_prime (AlgEquiv.ext fun y => by
      rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply]; exact cb2 y)
    (fun h => cb1 (by
      have := DFunLike.congr_fun h (Ideal.Quotient.mk _ b)
      rwa [AlgEquiv.one_apply] at this))
  have := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal)
  have hcard : Nat.card ((𝓞 E ⧸ w.asIdeal) ≃ₐ[ZMod p] (𝓞 E ⧸ w.asIdeal)) =
      Module.finrank (ZMod p) (𝓞 E ⧸ w.asIdeal) := by
    rw [← Nat.card_eq_of_bijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (𝓞 E ⧸ w.asIdeal))]
    simp
  have d2 : 2 ∣ Module.finrank (ZMod p) (𝓞 E ⧸ w.asIdeal) := by
    rw [← hcard, ← o2]; exact orderOf_dvd_natCard eA
  have hR : Ideal.absNorm w.asIdeal = p ^ Module.finrank (ZMod p) (𝓞 E ⧸ w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hpu : ((p : ℕ) : 𝓞 UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0) ∈ (AutomorphicTensorProduct.und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le E) w).asIdeal := by
    rw [BaseChangeAndInduction.below_spec, Ideal.mem_comap, map_natCast]
    exact UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_mem_asIdeal w
  have hdvd : Ideal.absNorm (AutomorphicTensorProduct.und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le E) w).asIdeal ∣ p := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hpu)
    rw [Ideal.absNorm_span_singleton, show ((p : ℕ) : 𝓞 UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0) = algebraMap ℤ (𝓞 UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0) (p : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank, show Module.finrank ℚ UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 = 1 from
        IntermediateField.finrank_bot] at this
    simpa using this
  have hq : Ideal.absNorm (AutomorphicTensorProduct.und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le E) w).asIdeal = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (BaseChangeAndInduction.one_lt_absNorm _).ne'
  have hN := BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le E) w
  rw [hR, hq] at hN
  have := Nat.pow_right_injective hp.two_le hN
  show 2 ∣ AutomorphicTensorProduct.fd (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le E) w
  rw [← this]; exact d2
theorem pi_eq (hU : UnitaryLift.Unr E) {N : ℕ} (hN : 0 < N) (P P' : AutomorphicRepresentationsGL.Cusp E (Fin N))
    (h : ∀ᶠ w in Filter.cofinite, AutomorphyLiftingStatement.conjPlace E w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (P.loc w) (P'.loc w)) : P = P' := by
  have := SolubleTowers.splitSMO CyclicBaseChange.Top.inn E 2 Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} (h.mono fun w hw hd => by
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind, Multiset.sum_singleton]
    exact UnitaryBaseChange.UQ.sat_eq_of_iso (hw fun e => hd (two_dvd_residueDegree_of_conj_fixed hU w e)))
  have e := Multiset.singleton_inj.1 this
  have e' := congrArg (fun x : AutomorphicTensorProduct.CF E => x.1) e
  exact eq_of_heq (Sigma.mk.inj e').2
end ArtinGaloisProofs.MultiplicityBound
