import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.Lemmas.Part06
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters


noncomputable section

namespace ProPGrothendieck.HyperbolicCurves
open NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem tt_holds_atEveryPrime : TTAtEveryPrime := by
  intro p _ U b hp
  refine ⟨fun i h i0 => ?_, fun a h => ?_⟩
  · by_contra n
    simp only [coe_padicInt_unit_zpow₂] at h
    obtain ⟨G, o, -, k⟩ := CharacterOnH2FromWeights.inertiaStableLineFixed_holds_atEveryPrime p hp (U.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ => (padicCyclotomicChar σ.1 ^ i : ℤ_[p]ˣ)) b (U.isOpen.preimage continuous_subtype_val) n
      fun σ m => h σ m
    obtain ⟨t, ot, e⟩ := isOpen_induced_iff.1 o
    have h1 : t ∈ nhds (1 : padicAbsGaloisGroup p) := ot.mem_nhds (show (1 : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' t from e ▸ G.one_mem)
    obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h1
    obtain ⟨M, hM⟩ := tb_holds₃_atEveryPrime p hp ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
    obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun (f := fun x : ℤ_[p] => ∑ j ∈ Finset.range i.natAbs, x ^ j) (g := fun _ => 0) (by fun_prop) continuous_const) 1
      (by simpa using i0)
    obtain ⟨g, m, ne, s, -⟩ := hM ε e0
    have h2 : (⟨g, m.2⟩ : padicInertiaSubgroup p) ∈ (G : Set (padicInertiaSubgroup p)) := e ▸ hE m.1
    have q := geom_sum_mul (padicCyclotomicChar g : ℤ_[p]) i.natAbs
    rw [← Units.val_pow_eq_pow_val, pow_natAbs_eq_one.2 (Units.ext (k _ h2)), Units.val_one, sub_self, mul_eq_zero, sub_eq_zero] at q
    exact q.elim (he (mem_ball_iff_norm.2 s)) fun q => ne (Units.ext q)
  · have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {a}) := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
    obtain ⟨M, hM⟩ := tb_holds₃_atEveryPrime p hp (U ⊓ ⟨(IntermediateField.adjoin ℚ_[p] {a}).fixingSubgroup, IntermediateField.fixingSubgroup_isOpen _⟩)
    have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨g, m, ne, s, -, sl⟩ := hM ((p : ℝ)⁻¹ ^ 2) (by positivity)
    obtain ⟨x, x1, x2⟩ := (ex_holds₂_atEveryPrime p ℚ_[p] hp norm_one.le).2 (padicCyclotomicChar g : ℤ_[p]) s.le
    replace x1 := x1.trans_lt inv_prime_pow_two_lt_inv_prime
    obtain ⟨x, rfl⟩ : ∃ l : ℤ_[p], l = x := ⟨⟨x, x1.le.trans real_inv_prime_lt_one.le⟩, rfl⟩
    have e := h g m.1.1 x x1 ((exp_zC_eq_zC_iff_atEveryPrime ex_holds₂_atEveryPrime hp x1).2 x2)
    have mu : ∀ y z : ℂ_[p], g • (y * z) = g • y * g • z := fun y z => smul_mul' g y z
    have f : g • b = b := sl b ⟨trivial, fun σ n => sub_eq_zero.1 ((h σ n.1.1.1 0 (by simp [(Fact.out : p.Prime).pos]) (by rw [show padicCyclotomicChar σ = 1 from n.2]; simp)).trans (by simp))⟩ (show g • (g • b - b) = g • b - b by
      rw [e, mu, galois_smul_zC, padicAbsGalois_smul_coe, show g a = a from m.1.2 ⟨a, IntermediateField.mem_adjoin_simple_self _ a⟩])
    rw [f, sub_self, eq_comm, mul_eq_zero] at e
    refine e.elim (fun e => UniformSpace.Completion.coe_injective _ e) fun e => (ne (Units.ext (Subtype.ext ?_))).elim
    rw [← norm_eq_zero, norm_zC₂, norm_eq_zero] at e
    rw [← x2, e, PadicInt.coe_zero, exp_zero]
    rfl

end ProPGrothendieck.HyperbolicCurves
