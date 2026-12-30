import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.TotallyComplexGaloisField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
open NumberField Polynomial ProPGrothendieck.MeasureValuedCocycles
open scoped IntermediateField

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p r : ℕ} [Fact p.Prime]

variable (K Ω) in
theorem exists_isTotallyComplex : ∃ (E : IntermediateField K Ω) (_ : NumberField E),
    IsTotallyComplex E ∧ Module.finrank K E ≤ 2 := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
  have hint : IsIntegral K i := Algebra.IsIntegral.isIntegral i
  have := IntermediateField.adjoin.finiteDimensional hint
  refine ⟨K⟮i⟯, .of_module_finite K _,
    ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun hv => ?_⟩, ?_⟩
  · have hsq : IntermediateField.AdjoinSimple.gen K i ^ 2 = -1 := Subtype.ext hi
    have h := sq_nonneg (InfinitePlace.embedding_of_isReal hv (IntermediateField.AdjoinSimple.gen K i))
    rw [← map_pow, hsq] at h
    norm_num at h
  · rw [IntermediateField.adjoin.finrank hint, ← natDegree_X_pow_add_C (n := 2) (r := (1 : K))]
    exact natDegree_le_natDegree (minpoly.min K i (monic_X_pow_add_C _ two_ne_zero) (by simp [hi]))

theorem artin_reciprocity_unramified (hp : p ≠ 2)
    {ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r))} {d : Ideal (𝓞 K) → _}
    (ho : IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω))) (hd : Fd p ψ d)
    (h : ∀ w : Ideal (𝓞 Ω), w.IsMaximal → w.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker) {x : 𝓞 K}
    (hx : IsNonzeroCoprimeIdeal p (Ideal.span {x})) : om d (Ideal.span {x}) = 1 := by
  obtain ⟨E, _, _, hE⟩ := exists_isTotallyComplex K Ω
  have : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  obtain ⟨hdE, hnorm⟩ := holdsNF K Ω E _ p ψ d hd
  have hxE : IsNonzeroCoprimeIdeal p (Ideal.span {algebraMap (𝓞 K) (𝓞 E) x}) :=
    (coprime_span_singleton_iff_norm_embedding_eq_one _).2 fun τ => (coprime_span_singleton_iff_norm_embedding_eq_one x).1 hx (τ.comp (algebraMap K E))
  have hpow : Algebra.intNorm (𝓞 K) (𝓞 E) (algebraMap _ _ x) = x ^ Module.finrank K E :=
    RingOfIntegers.ext <| (Algebra.algebraMap_intNorm (K := K) (L := E) _).trans <|
      (Algebra.norm_algebraMap (x : K)).trans (by simp)
  have h1 := reciprocity_unramified_case_holds p E Ω r (ψ.comp (rs E)) _ (isOpen_comap_galoisRestrictScalars E ψ.ker ho) hdE
    (fun w hw g hg => @h w hw (rs E g) hg) _ hxE
  rw [hnorm _ hxE.1, Ideal.relNorm_singleton, hpow, ← Ideal.span_singleton_pow, idealExtension_pow] at h1
  have hprime : p.Prime := Fact.out
  have hcoprime : (Nat.card (Multiplicative (ZMod (p ^ r)))).Coprime (Module.finrank K E) := by
    simpa using (Nat.coprime_of_lt_prime Module.finrank_pos.ne'
      (hE.trans_lt (hprime.two_le.lt_of_ne' hp)) hprime).pow_left r
  exact hcoprime.pow_left_bijective.1 (h1.trans (one_pow _).symm)

theorem idealCharacter_span_coeff_zero_eq_one {A : Type} [CommGroup A] (d : Ideal (𝓞 K) → A) {P : (𝓞 K)[X]} (hP : P.Monic)
    (h0 : P.coeff 0 ≠ 0)
    (h : ∀ a : 𝓞 Ω, aeval a P = 0 → om d (Ideal.span {(minpoly (𝓞 K) a).coeff 0}) = 1) :
    om d (Ideal.span {P.coeff 0}) = 1 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with | _ n ih
  by_cases h1 : P.natDegree = 0
  · rw [hP.natDegree_eq_zero.1 h1, coeff_one_zero, Ideal.span_singleton_one, idealExtension_top₂]
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap (𝓞 K) Ω))
    (by rw [hP.degree_map]; exact fun e => h1 (natDegree_eq_of_degree_eq_some e))
  rw [IsRoot, eval_map_algebraMap] at hz
  let a : 𝓞 Ω := ⟨z, isIntegral_trans (R := ℤ) (A := 𝓞 K) z ⟨P, hP, hz⟩⟩
  have ha : aeval a P = 0 := RingOfIntegers.ext ((aeval_algebraMap_apply Ω a P).symm.trans hz)
  clear_value a
  have hint : IsIntegral (𝓞 K) a := Algebra.IsIntegral.isIntegral a
  obtain ⟨Q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hint ha
  have hQ : Q.Monic := (minpoly.monic hint).of_mul_monic_left hP
  have := (minpoly.monic hint).natDegree_mul hQ
  have := minpoly.natDegree_pos hint
  rw [mul_coeff_zero, mul_ne_zero_iff] at h0
  rw [mul_coeff_zero, ← Ideal.span_singleton_mul_span_singleton,
    idealExtension_mul₂ d (by simpa using h0.1) (by simpa using h0.2), h a ha, one_mul]
  exact ih _ (by omega) hQ h0.2 (fun b hb => h b (by rw [map_mul, hb, mul_zero])) rfl

variable (K) in
theorem exists_relNorm_eq (a : 𝓞 Ω) : ∃ (E : IntermediateField K Ω) (_ : NumberField E) (b : 𝓞 E),
    algebraMap (𝓞 E) (𝓞 Ω) b = a ∧
      Ideal.relNorm (𝓞 K) (Ideal.span {b}) = Ideal.span {(minpoly (𝓞 K) a).coeff 0} := by
  have hint : IsIntegral K (a : Ω) := Algebra.IsIntegral.isIntegral _
  have := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField K⟮(a : Ω)⟯ := .of_module_finite K _
  let B := IntermediateField.adjoin.powerBasis hint
  let b : 𝓞 K⟮(a : Ω)⟯ := ⟨B.gen,
    (isIntegral_algHom_iff (algebraMap K⟮(a : Ω)⟯ Ω).toIntAlgHom Subtype.val_injective).1
      a.isIntegral_coe⟩
  have hb : Algebra.intNorm (𝓞 K) _ b = (-1) ^ B.dim * (minpoly (𝓞 K) a).coeff 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [Algebra.algebraMap_intNorm (L := K⟮(a : Ω)⟯), map_mul, map_pow, map_neg, map_one,
      ← coeff_map, ← minpoly.isIntegrallyClosed_eq_field_fractions K Ω
        (Algebra.IsIntegral.isIntegral a), ← IntermediateField.minpoly_gen]
    exact Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B
  refine ⟨_, inferInstance, b, rfl, ?_⟩
  rw [Ideal.relNorm_singleton, hb, Ideal.span_singleton_mul_left_unit (isUnit_neg_one.pow _)]

theorem artin_reciprocity (hp : p ≠ 2) {ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r))}
    {d : Ideal (𝓞 K) → _} (ho : IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω))) (hd : Fd p ψ d) :
    ∃ M : ℕ, ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w →
      w.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker ∨ x - 1 ∈ w.under (𝓞 K) ^ M) → om d (Ideal.span {x}) = 1 := by
  obtain ⟨f, M, hf, hdeg, hfp, hM⟩ := reciprocity_lemma_one_holds p K Ω ψ.ker inferInstance ho
  suffices key : ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → (∀ w : Ideal (𝓞 Ω), w.IsMaximal →
      (p : 𝓞 Ω) ∈ w → w.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker ∨ x - 1 ∈ w.under (𝓞 K) ^ M) →
      om d (Ideal.span {f.coeff 0 * x}) = 1 by
    refine ⟨M, fun x hx h => ?_⟩
    have h1 := key 1 (by simpa using idealCoprime_top p) fun _ _ _ => .inr (by simp)
    rw [mul_one] at h1
    rw [← key x hx h, ← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ d hfp.1 hx.1, h1, one_mul]
  intro x hx h
  let P := f + C (f.coeff 0 * (x - 1))
  have hP : f.coeff 0 * x = P.coeff 0 := by rw [coeff_add, coeff_C_zero]; ring
  have hPp := idealCoprime_mul_iff.2 ⟨hfp, hx⟩
  rw [Ideal.span_singleton_mul_span_singleton, hP] at hPp
  rw [hP]
  refine idealCharacter_span_coeff_zero_eq_one (Ω := Ω) d
    (hf.add_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 hdeg)))
    (mt Ideal.span_singleton_eq_bot.2 hPp.1) fun a ha => ?_
  obtain ⟨E, _, b, rfl, hb⟩ := exists_relNorm_eq K a
  have : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  obtain ⟨hdE, hnorm⟩ := holdsNF K Ω E _ p ψ d hd
  have hbp : IsNonzeroCoprimeIdeal p (Ideal.span {b}) := by
    have hroot : (P.map (algebraMap (𝓞 K) (𝓞 E))).IsRoot b := by
      rwa [IsRoot, eval_map_algebraMap, ← aeval_algebraMap_eq_zero_iff (𝓞 Ω)]
    obtain ⟨c, hc⟩ := hroot.dvd_coeff_zero
    refine (idealCoprime_mul_iff (J := Ideal.span {c})).1 ?_ |>.1
    rw [Ideal.span_singleton_mul_span_singleton, ← hc, coeff_map, coprime_span_singleton_iff_norm_embedding_eq_one]
    exact fun τ => (coprime_span_singleton_iff_norm_embedding_eq_one _).1 hPp (τ.comp (algebraMap K E))
  rw [← hb, ← hnorm _ hbp.1]
  refine artin_reciprocity_unramified hp (ψ := ψ.comp (rs E)) (isOpen_comap_galoisRestrictScalars E ψ.ker ho) hdE
    (fun w hw => ?_) hbp
  by_cases hpw : (p : 𝓞 Ω) ∈ w
  · intro g (hg : rs E g ∈ w.inertia (Ω ≃ₐ[K] Ω))
    obtain h | h := h w hw hpw
    · exact h hg
    · exact hM _ _ w (rs E g) hw hpw (Ideal.mul_mem_left _ _ h) ha (w.inertia_le_stabilizer hg)
        (RingOfIntegers.ext (g.commutes (b : E)))
  · exact ((holdsFE E Ω).2 _ p _).1 ⟨_, hdE⟩ w hw hpw

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
