import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {k : Fld} [NumberField k] [IsCMField k]

theorem pow_q {u : HeightOneSpectrum (𝓞 k)}
    (hu : ∀ b : 𝓞 k, IsCMField.ringOfIntegersComplexConj k b - b ∈ u.asIdeal) {P : Ideal Zb} [P.IsMaximal]
    (hP : P.under (𝓞 k) = u.asIdeal) (x : 𝓞 k) :
    x ^ Nat.card (𝓞 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) ⧸ P.under (𝓞 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k))) - x ∈ u.asIdeal := by
  obtain ⟨φ, hφK, hφ⟩ := exists_frob (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) P
  have h1 : φ • algebraMap (𝓞 k) Zb x - algebraMap (𝓞 k) Zb x ∈ P := by
    by_cases hk : φ ∈ Gal k
    · rw [smul_alg hk, sub_self]; exact P.zero_mem
    · have : φ • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k x) :=
        RingOfIntegers.ext (by
          rw [CharactersWithLocalConditions.coe_smul, coe_alg, coe_alg, IsCMField.coe_ringOfIntegersComplexConj]
          exact AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq k hφK hk x)
      rw [this, ← map_sub]
      have := hu x
      rw [← hP] at this
      exact this
  have h2 := hφ (algebraMap (𝓞 k) Zb x)
  rw [← hP]
  show algebraMap (𝓞 k) Zb (x ^ _ - x) ∈ P
  rw [map_sub, map_pow]
  convert P.sub_mem h1 h2 using 1
  ring

theorem card_le {u : HeightOneSpectrum (𝓞 k)} {q : ℕ} (hq : 1 < q) (h : ∀ x : 𝓞 k, x ^ q - x ∈ u.asIdeal) :
    Ideal.absNorm u.asIdeal ≤ q := by
  have := u.isMaximal
  letI := Ideal.Quotient.field u.asIdeal
  have : Finite (𝓞 k ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
  letI := Fintype.ofFinite (𝓞 k ⧸ u.asIdeal)
  rw [AutomorphicTensorProduct.absNorm_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 k ⧸ u.asIdeal) hq]
  refine Polynomial.card_le_degree_of_subset_roots fun a _ => ?_
  rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hq)]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact h x

end UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {k : Fld} [NumberField k] [IsCMField k]

theorem cv_eq_cPl_apply (u : HeightOneSpectrum (𝓞 k)) : AutomorphicTensorProduct.cv u = conjPlace k u := by
  apply HeightOneSpectrum.ext
  rw [AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap]
  ext x
  rw [Ideal.mem_comap]
  show _ ↔ IsCMField.ringOfIntegersComplexConj k x ∈ u.asIdeal
  have : RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom x =
      IsCMField.ringOfIntegersComplexConj k x :=
    RingOfIntegers.ext (by rw [IsCMField.coe_ringOfIntegersComplexConj]; rfl)
  rw [this]

theorem unr_of (h : AutomorphicTensorProduct.IsUnramifiedCMField k) : UnitarySimilitudeShimura.Unr k := by
  intro u hu
  by_contra hne
  push Not at hne
  have H : ∀ b : 𝓞 k, IsCMField.ringOfIntegersComplexConj k b - b ∈ u.asIdeal := fun b => by
    by_contra hb
    apply hne b
    have e : star ((b : k)) - (b : k) = algebraMap (𝓞 k) k (IsCMField.ringOfIntegersComplexConj k b - b) := by
      rw [map_sub, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        IsCMField.coe_ringOfIntegersComplexConj]
      rfl
    rw [e, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hb
  obtain ⟨P, hP, hPu⟩ := WeilDeligneTheory.exists_over k u
  have hle := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k
  have hq := pow_q H hPu
  obtain ⟨hn, h1⟩ := AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow hle u
  have e' := AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := hle) hPu
  rw [← e', AutomorphicTensorProduct.absNorm_eq_card (Ideal.under (𝓞 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k)) P)] at hn h1
  have hc := card_le h1 hq
  have f1 : AutomorphicTensorProduct.fd hle u = 1 := by
    rw [hn] at hc
    rcases Nat.lt_or_ge (AutomorphicTensorProduct.fd hle u) 1 with h0 | h2
    · have h00 : AutomorphicTensorProduct.fd hle u = 0 := by omega
      rw [h00, pow_zero] at hn
      exact absurd (Ideal.absNorm_eq_one_iff.1 hn) u.isPrime.ne_top
    · rcases h2.eq_or_lt with e | e
      · exact e.symm
      · have := Nat.pow_lt_pow_right h1 e
        rw [pow_one] at this
        omega
  let _ := (AutomorphicRepresentationsGL.incl hle).toAlgebra
  have : IsScalarTower (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have d := CharactersWithLocalConditions.dict (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) k P
  have e1 : (P.under (𝓞 k)).ramificationIdx (𝓞 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k)) = 1 :=
    d.1.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]; exact (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le k).1 h P hP)
  have i1 : (P.under (𝓞 k)).inertiaDeg (𝓞 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k)) = 1 := by
    rw [hPu, ← BaseChangeAndInduction.Q.fd_eq hle u]; exact f1
  have sp := d.2.1 ⟨e1, i1⟩
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal] at sp
  apply (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff k P).2 sp
  have pu : placeUnderMaximalIdeal₃ k P = u := HeightOneSpectrum.ext hPu
  rw [pu, cv_eq_cPl_apply, hu]

end UnitarySimilitudeShimura.ImaginaryQuadraticFields₂

namespace UnitarySimilitudeShimura
theorem unr_of {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] (h : AutomorphicTensorProduct.IsUnramifiedCMField k) : Unr k := ImaginaryQuadraticFields₂.unr_of h
end UnitarySimilitudeShimura
end
end
