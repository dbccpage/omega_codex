import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part24
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Cyclotomic.FrobeniusPowers

noncomputable section
open NumberField
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb residueFieldSize₂)
open AbsoluteGrothendieck.FrobeniusInertiaGalois
theorem card_eq_prime_of_forall_pow_eq_self {k : Type} [Field k] [Finite k] {p : ℕ} (pp : p.Prime) (z : (p : k) = 0) (h : ∀ x : k, x ^ p = x) : Nat.card k = p := by
  classical
  have := Fintype.ofFinite k
  have := Fact.mk pp
  have := (CharP.charP_iff_prime_eq_zero (R := k) pp).2 z
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff k p _).1 (Nat.cast_card_eq_zero k)))
  rw [← FiniteField.X_pow_card_sub_X_natDegree_eq k pp.one_lt]
  exact Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ) fun x _ => (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k pp.one_lt)).2 (by simp [h])
theorem secondReduction_of_hypothesis (xa : XA) : CH := by
  intro F _ σ S B
  obtain ⟨⟨ν, su, r⟩, -⟩ := xa F
  have := FourPuncturedLine.isAlgClosure_algebraicClosure_rat ℂ
  have : IsAlgClosure F Qb := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  have : FiniteDimensional F (IntermediateField.adjoin F (S : Set Qb)) := IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  obtain ⟨p, hp, j, s, t, n, l, w, e⟩ := exists_conj_frobenius_zpow_eq_on F Qb (IntermediateField.normalClosure F (IntermediateField.adjoin F (S : Set Qb)) Qb) (ν σ) B
  obtain ⟨φ, rfl⟩ := su s
  obtain ⟨τ, rfl⟩ := su t
  have p1 : ‖(p : PadicAlgCl p)‖ < 1 := by simpa using (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  obtain ⟨V, v1, v2⟩ : ∃ V : ValuationSubring Qb, (∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) ∧ ∀ x, V.valuation x < 1 ↔ ‖j x‖ < 1 :=
    ⟨(NormedField.valuation.comap j).valuationSubring, fun x => Iff.rfl, fun x => (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.symm⟩
  let i := j.comp (algebraMap F Qb)
  let v : HilbertEigenformVarieties.FinitePrime₅ F := ⟨primeOfEmbedding₂ i, primeOfEmbedding_isPrime i, primeOfEmbedding_ne_bot i hp.out p1⟩
  have q : residueFieldSize₂ v = p := by
    have := v.isMaximal
    let _ := Ideal.Quotient.field v.asIdeal
    have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    refine card_eq_prime_of_forall_pow_eq_self (k := 𝓞 F ⧸ v.asIdeal) hp.out ((map_natCast (Ideal.Quotient.mk _) p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (natCast_mem_primeOfEmbedding i p1))) fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := w _ (norm_embedding_ringOfIntegers_le_one i x)
    rw [(ν φ).commutes] at this
    exact (Ideal.Quotient.eq.2 (show x - x ^ p ∈ primeOfEmbedding₂ i from by simpa [mem_primeOfEmbedding_iff₂, i] using this)).symm
  have k : ∀ x, ‖j (ν φ x)‖ ≤ max ‖j (ν φ x - x ^ p)‖ (‖j x‖ ^ p) := fun x => by
    simpa using IsUltrametricDist.norm_add_le_max (j (ν φ x - x ^ p)) (j x ^ p)
  refine ⟨v, V, φ, τ, n, l.trans_eq q.symm, fun x => (v2 _).symm, fun x => ⟨ν φ x, r φ x, ?_, fun a => (v2 _).2 (by rw [q]; exact w x ((v1 x).1 a))⟩, fun a b c d f => ?_, fun x a => ?_⟩
  · rw [v1, v1]
    refine ⟨fun a => (k x).trans (max_le (w x a).le (pow_le_one₀ (norm_nonneg _) a)), fun a => not_lt.1 fun b => ?_⟩
    have c : ‖j x⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ b
    have d := (k x⁻¹).trans_lt (max_lt (w _ c.le) (pow_lt_one₀ (norm_nonneg _) c hp.out.ne_zero))
    rw [map_inv₀, map_inv₀, norm_inv] at d
    refine d.not_ge ((one_le_inv₀ (norm_pos_iff.2 ?_)).2 a)
    rintro h
    rw [map_eq_zero, map_eq_zero] at h
    norm_num [h] at b
  · obtain ⟨x, y, h⟩ := ((Nat.coprime_of_lt_prime c (d.trans_lt l) hp.out).pow_right b).cast (R := 𝓞 F)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ add_mem (Ideal.mul_mem_left _ _ (natCast_mem_primeOfEmbedding i p1)) (Ideal.mul_mem_left _ _ f)))
  · have := e x (IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ a))
    rw [← map_inv, ← map_inv, ← map_zpow, ← map_mul, ← map_mul, ← map_mul] at this
    exact (r _ x).symm.trans (congrArg _ this)
theorem secondReduction_holds : CH := secondReduction_of_hypothesis xa_holds
end ProPGrothendieck.GrothendieckReductions.S
