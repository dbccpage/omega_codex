import Gln.AbelianVarieties.EllipticCurves.LocalPolynomial

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical

lemma lpoly_smul {k : Type*} [Field k] (W : WeierstrassCurve k) (γ : VariableChange k) :
    lpoly (γ • W) = lpoly W := by
  simp [lpoly, variableChange_Δ, card_smul]

lemma lpoly_map {k k' : Type*} [Field k] [Field k'] (W : WeierstrassCurve k) (e : k ≃+* k') :
    lpoly (W.map (e : k →+* k')) = lpoly W := by
  have h : Nat.card W.toAffine.Point = Nat.card (W.map (e : k →+* k')).toAffine.Point :=
    Nat.card_congr <| (Affine.nonsingularPointEquiv _).trans <| .trans (Equiv.optionCongr <|
      (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun p =>
        (W.toAffine.map_nonsingular (f := (e : k →+* k')) e.injective p.1 p.2).symm)
      (Affine.nonsingularPointEquiv _).symm
  simp [lpoly, h, Nat.card_congr e.toEquiv]

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {R' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
  {K' : Type*} [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [Algebra K K']

theorem localPolynomial_baseChange [Finite (ResidueField R)] (f : R →+* R')
    (hf : ∀ r, algebraMap R' K' (f r) = algebraMap K K' (algebraMap R K r)) (hπ : Irreducible π)
    (hπ' : Irreducible (f π)) (hs : ∀ x, ∃ r, f π ∣ x - f r) (W : WeierstrassCurve K)
    [W.IsElliptic] : (W.baseChange K').localPolynomial R' = W.localPolynomial R := by
  have := isLocalHom_of hπ hπ'.not_isUnit
  have hb : Function.Bijective (ResidueField.map f) := ⟨RingHom.injective _, fun x => by
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨r, hr⟩ := hs x
    rw [dvd_iff_residue hπ', map_sub, sub_eq_zero] at hr
    exact ⟨residue R r, hr.symm⟩⟩
  have : Finite (ResidueField R') := .of_surjective _ hb.2
  have e : (((W.minimal R).integralModel R).map f).baseChange K' = (W.minimal R).baseChange K' := by
    conv_rhs => rw [← baseChange_integralModel_eq R (W.minimal R)]
    ext <;> exact hf _
  obtain ⟨δ, hδ⟩ := exists_smul_of_not_depth hπ' (not_depth_map f hπ hπ'
    (fun h => (W.minimal R).isUnit_Δ.ne_zero (by rw [← integralModel_Δ_eq R, h, map_zero]))
    (not_depth_of_isMinimal hπ _)) (not_depth_of_isMinimal hπ' ((W.baseChange K').minimal R'))
    (γ := ((W.baseChange K').exists_isMinimal R').choose *
      ((W.exists_isMinimal R).choose.map (algebraMap K K'))⁻¹) (by
      rw [baseChange_integralModel_eq, e, mul_smul]
      exact congrArg _ (inv_smul_eq_iff.2 (map_variableChange ..).symm))
  rw [localPolynomial_eq, localPolynomial_eq, reduction, reduction, ← hδ, ← map_variableChange,
    lpoly_smul, ← lpoly_map _ (RingEquiv.ofBijective _ hb)]
  rfl

open NumberField IsDedekindDomain in
theorem localPolynomial_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Finite (ResidueField (v.valuation K).integer) ∧
    ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      (W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
        W.localPolynomial (v.valuation K).integer := by
  have hK (k : K) : Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
    v.valuedAdicCompletion_eq_valuation' k
  have hm (x : (v.valuation K).integer) : residue _ x = 0 ↔ v.valuation K x < 1 :=
    (residue_eq_zero_iff x).trans Valuation.Integer.not_isUnit_iff_valuation_lt_one
  have fin : Finite (ResidueField (v.valuation K).integer) := by
    let g : 𝓞 K →+* (v.valuation K).integer :=
      (algebraMap _ K).codRestrict _ v.valuation_le_one
    have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    refine .of_surjective (Ideal.Quotient.lift v.asIdeal ((residue _).comp g) fun a ha =>
      (hm _).2 ((v.valuation_lt_one_iff_mem a).2 ha)) fun x => ?_
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer x.2 1
    exact ⟨Ideal.Quotient.mk _ a, sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((hm (g a - x)).2 ha))⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.valuation K).integer
  obtain ⟨f, hf⟩ : ∃ f : (v.valuation K).integer →+* v.adicCompletionIntegers K,
      ∀ x, (f x).1 = algebraMap K (v.adicCompletion K) x :=
    ⟨((algebraMap K (v.adicCompletion K)).comp (v.valuation K).integer.subtype).codRestrict _
      fun x : (v.valuation K).integer => (hK x).trans_le x.2, fun _ => rfl⟩
  have H (x : v.adicCompletionIntegers K) : Valued.v x.1 < 1 ↔ f π ∣ x := by
    obtain ⟨k, hk⟩ := v.valuation_surjective K (Valued.v x.1)
    have := (hm ⟨k, hk.trans_le x.2⟩).symm.trans ((dvd_iff_residue hπ).symm.trans
      (Valuation.integer.integers _).le_iff_dvd.symm)
    refine .trans ?_ (Valuation.valuationSubring.integers Valued.v).le_iff_dvd
    change _ ↔ Valued.v x.1 ≤ Valued.v (f π).1
    rw [hf, hK, ← hk]
    exact this
  refine ⟨fin, fun W _ => localPolynomial_baseChange f hf hπ
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (Ideal.ext fun x =>
      (Valuation.mem_maximalIdeal_iff _ _).trans ((H x).trans Ideal.mem_span_singleton.symm)))
    (fun x => ?_) W⟩
  obtain ⟨a, ha⟩ := (v.denseRange_algebraMap K).exists_dist_lt x.1 one_pos
  rw [dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at ha
  have : v.valuation K a ≤ 1 := by simpa [← hK] using Valued.v.map_sub_le x.2 ha.le
  exact ⟨⟨a, this⟩, (H _).1 (by simpa [hf] using ha)⟩

end Map
