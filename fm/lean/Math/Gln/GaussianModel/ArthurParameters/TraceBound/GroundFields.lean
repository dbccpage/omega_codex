import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.WittDisc
import Gln.GaussianModel.ArthurParameters.Arithmetic.Completion
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Bound
open RamanujanBound Ambient NumberField IsDedekindDomain HeightOneSpectrum WithZero
variable {E : Type} [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)} {p : ℕ} [prime : Fact p.Prime] (m : (p : 𝓞 E) ∈ v.asIdeal)

instance countable_closure : Countable (AlgebraicClosure (ZMod p)) :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

instance locallyFinite_closure : Formal.IsLocallyFinite (AlgebraicClosure (ZMod p)) p := ⟨fun a => by
  let K := IntermediateField.adjoin (ZMod p) {a}
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) a)
  have : Finite K := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite K
  obtain ⟨n, -, e⟩ := FiniteField.card K p
  exact ⟨n, n.2, e ▸ congr($(FiniteField.pow_card (⟨a, IntermediateField.mem_adjoin_simple_self _ a⟩ : K)).1)⟩⟩

abbrev localField : Local :=
  haveI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero ((Cusp.residues_eq v).trans_ne (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  haveI : CharZero (v.adicCompletion E) := charZero_of_injective_algebraMap (algebraMap E _).injective
  { p, O := v.adicCompletionIntegers E, K := v.adicCompletion E, padic := (Arithmetic.exists_algebra m).choose, moduleFinite := (Arithmetic.exists_algebra m).choose_spec }

theorem nonempty_algebra (F : Local) (e : F.p = p) : Nonempty (Algebra F.𝔽 (AlgebraicClosure (ZMod p))) := by
  subst e
  let := ZMod.algebra F.𝔽 F.p
  exact ⟨(IsAlgClosed.lift (R := ZMod F.p) (S := F.𝔽) (M := AlgebraicClosure (ZMod F.p))).toAlgebra⟩

abbrev ground : Ground where
  F₀ := (exists_ramified (localField m)).choose
  F := localField m
  ramified := (exists_ramified (localField m)).choose_spec.choose
  k := AlgebraicClosure (ZMod p)
  algebra := (nonempty_algebra _ (exists_ramified (localField m)).choose_spec.choose.p_eq).some

theorem ground_p : (ground m).p = p := (ground m).ramified.p_eq

theorem ground_q : (ground m).q = v.asIdeal.absNorm := (ground m).ramified.q_eq.trans (Cusp.residues_eq v)

theorem locallyFinite_ground : Formal.IsLocallyFinite (ground m).k (ground m).p := (ground_p m).symm ▸ locallyFinite_closure (p := p)

theorem valued_of_irreducible {t : v.adicCompletionIntegers E} (h : Irreducible t) : Valued.v t.1 = exp (-1 : ℤ) := by
  have unit {x : v.adicCompletionIntegers E} : ¬IsUnit x ↔ Valued.v x.1 < 1 := by rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, LE.le.lt_iff_ne x.2]
  obtain ⟨π, e⟩ := v.valuedAdicCompletion_surjective E (exp (-1))
  have lt : Valued.v π < 1 := e ▸ by decide
  obtain ⟨c, q⟩ := Ideal.mem_span_singleton.1 (h.maximalIdeal_eq.le ((unit (x := ⟨π, lt.le⟩)).2 lt))
  have le : exp (-1 : ℤ) ≤ Valued.v t.1 := by rw [← e, show π = t.1 * c.1 from congr($q.1), map_mul]; exact mul_le_of_le_one_right' c.2
  have lt := unit.1 h.not_isUnit
  suffices ∀ x : ℤᵐ⁰, exp (-1) ≤ x → x < 1 → x = exp (-1) from this _ le lt
  intro x le lt
  obtain ⟨n, rfl⟩ : ∃ n, exp n = x := ⟨_, exp_log (exp_pos.trans_le le).ne'⟩
  rw [← exp_zero, exp_lt_exp] at lt
  rw [exp_le_exp] at le
  exact congrArg exp (by omega)

theorem ground_r : (ground m).r = v.asIdeal.ramificationIdx ℤ := by
  obtain ⟨c, e⟩ : Associated ((localField m).ϖ ^ (ground m).r) (p : v.adicCompletionIntegers E) := (exists_ramified (localField m)).choose_spec.choose_spec
  have ne : (p : ℤ) ≠ 0 := mod_cast prime.1.ne_zero
  let u : HeightOneSpectrum ℤ := ⟨.span {(p : ℤ)}, inferInstance, by simpa using ne⟩
  have : v.asIdeal.LiesOver u.asIdeal := ⟨u.isMaximal.eq_of_le Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))⟩
  have A := u.intValuation_liesOver v p
  rw [u.intValuation_singleton ne rfl, Ideal.ramificationIdx'_eq_ramificationIdx _ _ u.ne_bot, ← v.valuation_of_algebraMap (K := E),
    ← valuedAdicCompletion_eq_valuation'] at A
  have B : Valued.v (algebraMap E (v.adicCompletion E) (algebraMap (𝓞 E) E (algebraMap ℤ _ p))) = exp (-1 : ℤ) ^ (ground m).r := by
    simpa [valued_of_irreducible (irreducible_unif _), adicCompletionIntegers.isUnit_iff_valued_eq_one.1 c.isUnit] using congr(Valued.v $e.symm.1)
  simpa [← exp_nsmul] using (A.trans B).symm

end ArthurParameters.Bound
