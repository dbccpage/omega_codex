import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberShape.HeckeCharacterRestriction
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.memShape
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory.F AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces BaseChangeAndInduction.QuadraticCharacterInduction

theorem fix_unif {R : Type} [CommRing R] [IsDedekindDomain R] (P : HeightOneSpectrum R) (c : R →+* R)
    (hc : ∀ x, c (c x) = x) (hP : ∀ x, x ∈ P.asIdeal ↔ c x ∈ P.asIdeal)
    (hx : ∃ x, c x - x ∉ P.asIdeal) : ∃ a, c a = a ∧ a ∈ P.asIdeal ∧ a ∉ P.asIdeal ^ 2 := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨p, hp, hp2⟩ := SetLike.exists_of_lt
    (show P.asIdeal ^ 2 < P.asIdeal from Ideal.pow_lt_self P.asIdeal P.ne_bot P.isPrime.ne_top 2 le_rfl)
  by_cases h : p + c p ∈ P.asIdeal ^ 2
  · refine ⟨x * p + c (x * p), by rw [map_add, hc, add_comm],
      add_mem (Ideal.mul_mem_left _ _ hp) ((hP _).1 (Ideal.mul_mem_left _ _ hp)), fun hb => ?_⟩
    have h' : p * (x - c x) ∈ P.asIdeal ^ 2 := by
      have := sub_mem hb (Ideal.mul_mem_left _ (c x) h)
      rw [map_mul] at this
      convert this using 1; ring
    have := P.isPrime
    refine hx ?_
    rcases Ideal.IsPrime.mem_pow_mul P.asIdeal (n := 2) h' with h1 | h1
    · exact absurd h1 hp2
    · rw [← neg_mem_iff, neg_sub]; exact h1
  · exact ⟨p + c p, by rw [map_add, hc, add_comm], add_mem hp ((hP p).1 hp), h⟩

variable (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k]

set_option maxHeartbeats 800000 in
theorem inert_one (ω : Hecke k) (h1 : letI := (AutomorphicRepresentationsGL.incl (maximalRealSubfield_le₃ k)).toAlgebra
      (BaseChangeAndInduction.QuadraticCharacterInduction.res (K := kp k) ω).χ = 1)
    (w : RamanujanSelberg.Pl k) (hur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ω.loc w)) (hw : UnitaryTraceFormula.IsConjugatePlace w w)
    (hB : ∃ x y : 𝓞 k, (y : k) = IsCMField.complexConj k x ∧ y - x ∉ w.asIdeal) :
    ω.loc w (SymplecticTransfer.unif w) = 1 := by
  let _ := (AutomorphicRepresentationsGL.incl (maximalRealSubfield_le₃ k)).toAlgebra
  obtain ⟨s, hs, hs'⟩ := exists_s k
  have hG := galover k
  obtain ⟨ga, r, rs, rv, rk⟩ := ClassFieldsTheory.I.gal_res hG
  have : IsGalois (kp k) k := ga
  have : FiniteDimensional (kp k) k := Module.Finite.of_restrictScalars_finite ℚ (kp k) k
  have es : ∀ a : k, r ⟨s, hs⟩ a = IsCMField.complexConj k a := fun a =>
    Subtype.ext ((rv ⟨s, hs⟩ a).trans (conj_eq k hs hs' a))
  have cd : Nat.card (k ≃ₐ[kp k] k) = 2 :=
    (IsGalois.card_aut_eq_finrank _ _).trans ((WeilDeligneTheory.F.index_Gal hG.1).symm.trans (relIndex_gal_realSubfield_eq_two k))
  have := Fact.mk Nat.prime_two
  have hg : ∀ x, x ∈ Subgroup.zpowers (r ⟨s, hs⟩) := fun x =>
    mem_zpowers_of_prime_card cd (mt (rk _).1 hs')
  let c : 𝓞 k →+* 𝓞 k := RingOfIntegers.mapRingHom (IsCMField.complexConj k : k →+* k)
  have cv : ∀ x : 𝓞 k, (c x : k) = IsCMField.complexConj k x := fun x => rfl
  obtain ⟨x, y, hy, hxy⟩ := hB
  obtain rfl : y = c x := RingOfIntegers.ext hy
  obtain ⟨a, ca, ha, ha2⟩ := fix_unif w c
    (fun x => RingOfIntegers.ext (IsCMField.complexConj_apply_apply k (x : k)))
    (fun x => hw x (c x) (cv x)) ⟨x, hxy⟩
  have hw' : ∀ x : 𝓞 k, x ∈ w.asIdeal ↔ r ⟨s, hs⟩ • x ∈ w.asIdeal := fun x =>
    hw x _ (es (x : k))
  have hfix : (a : k) ∈ Set.range (algebraMap (kp k) k) := by
    refine (IsGalois.mem_range_algebraMap_iff_fixed (a : k)).2 fun g => ?_
    have e : r ⟨s, hs⟩ (a : k) = a := (es _).trans ((cv a).symm.trans (congrArg _ ca))
    obtain ⟨i, rfl⟩ := hg g
    exact (zpow_mem (show r ⟨s, hs⟩ ∈ MulAction.stabilizer (k ≃ₐ[kp k] k) (a : k) from e) i :)
  obtain ⟨a0, ea⟩ := hfix
  have a0' : a0 ≠ 0 := fun h => ha2 (by
    have : (a : k) = 0 := by rw [← ea, h, map_zero]
    rw [RingOfIntegers.coe_eq_zero_iff] at this
    simp [this])
  let v := w.under (𝓞 (kp k))
  have b0 : algebraMap (kp k) (AdelicSymplecticBasics.Fv (kp k) v) a0 ≠ 0 := (map_ne_zero _).2 a0'
  let b : (AdelicSymplecticBasics.Fv (kp k) v)ˣ := Units.mk0 _ b0
  have h := res_loc ω v b
  rw [show (res ω).loc v b = 1 by
    rw [Hecke.loc_apply, h1]; rfl] at h
  have hT : w ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap (kp k) k) v := WeilDeligneTheory.F.mem_placesOverHom.2 (under_iff.1 rfl)
  have uq : ∀ w' : WeilDeligneTheory.F.PlacesOverHom (algebraMap (kp k) k) v, w' = ⟨w, hT⟩ := fun w' =>
    Subtype.ext (NonSolubleDescent.CoboundaryLemmas.inert hg hw' (under_iff.2 (WeilDeligneTheory.F.mem_placesOverHom.1 w'.2)))
  have : Subsingleton (WeilDeligneTheory.F.PlacesOverHom (algebraMap (kp k) k) v) := ⟨fun p q => (uq p).trans (uq q).symm⟩
  rw [Fintype.prod_subsingleton _ (⟨w, hT⟩ : WeilDeligneTheory.F.PlacesOverHom (algebraMap (kp k) k) v)] at h
  generalize ey' : Units.map (WeilDeligneTheory.F.exT (⟨w, hT⟩ : WeilDeligneTheory.F.PlacesOverHom (algebraMap (kp k) k) v)).toMonoidHom b = y' at h
  have ey : (y' : AdelicSymplecticBasics.Fv k w) = algebraMap k (AdelicSymplecticBasics.Fv k w) (a : k) := by
    rw [← ea, ← ey']; exact (WeilDeligneTheory.F.isContinuousExtension_placesOverHom (⟨w, hT⟩ : WeilDeligneTheory.F.PlacesOverHom (algebraMap (kp k) k) v)).2 a0
  have vy : Valued.v (y' : AdelicSymplecticBasics.Fv k w) = WithZero.exp (-1 : ℤ) := by
    rw [ey]
    show Valued.v (((a : k) : k) : w.adicCompletion k) = _
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    rw [show (a : k) = algebraMap (𝓞 k) k a from rfl, HeightOneSpectrum.valuation_of_algebraMap]
    refine le_antisymm ?_ (le_of_not_gt fun hlt => ha2 ?_)
    · have := (w.intValuation_le_pow_iff_mem a 1).2 (by rwa [pow_one])
      simpa using this
    · refine (w.intValuation_le_pow_iff_mem a 2).1 ?_
      generalize w.intValuation a = z at hlt ⊢
      rcases eq_or_ne z 0 with rfl | hz
      · exact zero_le
      · rw [← WithZero.exp_log hz, WithZero.exp_lt_exp] at hlt
        rw [← WithZero.exp_log hz, WithZero.exp_le_exp]; push_cast; omega
  have vu : Valued.v (SymplecticTransfer.unif w : AdelicSymplecticBasics.Fv k w) = WithZero.exp (-1 : ℤ) := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif
  have n1 : ‖((SymplecticTransfer.unif w)⁻¹ * y').val‖ = 1 := by
    have e1 : Valued.v ((SymplecticTransfer.unif w)⁻¹ * y').val = 1 := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, vu, vy, inv_mul_cancel₀ WithZero.exp_ne_zero]
    refine le_antisymm (WeilDeligneTheory.F.nle.2 e1.le) ?_
    have e2 : Valued.v (((SymplecticTransfer.unif w)⁻¹ * y')⁻¹ : (AdelicSymplecticBasics.Fv k w)ˣ).val = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, e1, inv_one]
    have := WeilDeligneTheory.F.nle.2 e2.le
    rw [Units.val_inv_eq_inv_val, norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))).1 this
  have e : y' = SymplecticTransfer.unif w * ((SymplecticTransfer.unif w)⁻¹ * y') := by simp
  rw [e, map_mul, hur _ n1, mul_one] at h
  exact h.symm

end ArtinGaloisProofs.memShape
