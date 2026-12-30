import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Convergence
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

instance ck (k : Type) [Field k] [NumberField k] : Countable k := by
  have h := Algebraic.countable ℚ k
  have e : {x : k | IsAlgebraic ℚ x} = Set.univ := Set.eq_univ_of_forall fun x => Algebra.IsAlgebraic.isAlgebraic x
  rw [e] at h
  exact Set.countable_univ_iff.1 h

instance cPl (k : Type) [Field k] [NumberField k] : Countable (Pl k) := by
  have h0 : Countable (𝓞 k) := Function.Injective.countable (f := fun x : 𝓞 k => (x : k)) RingOfIntegers.coe_injective
  have h1 : Countable (Ideal (𝓞 k)) := by
    refine Function.Surjective.countable (f := fun s : Finset (𝓞 k) => Ideal.span (s : Set (𝓞 k))) ?_
    intro I
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
    exact ⟨s, hs⟩
  exact Function.Injective.countable (f := fun v : Pl k => v.asIdeal) fun a b h => HeightOneSpectrum.ext h

variable {k : Type} [Field k] [NumberField k]

theorem nrm_mul_inv (a : (Ad k)ˣ) (v : Pl k) : ‖pv v a.val‖ * ‖pv v (a⁻¹).val‖ = 1 := by
  rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]

theorem nrm_inv (a : (Ad k)ˣ) (v : Pl k) : ‖pv v (a⁻¹).val‖ = ‖pv v a.val‖⁻¹ :=
  eq_inv_of_mul_eq_one_right (nrm_mul_inv a v)

theorem ord (hb : AdeleComponentProperties k) (hq : ∀ v : Pl k, 2 ≤ q v) (a : (Ad k)ˣ) :
    ∃ n : Pl k →₀ ℤ, ∀ v, ‖pv v a.val‖ = q v ^ (-n v) := by
  have hex : ∀ v : Pl k, ∃ j : ℤ, ‖pv v a.val‖ = q v ^ (-j) := by
    intro v
    have hx : pv v a.val ≠ 0 := by
      intro h; have := nrm_mul_inv a v; rw [h, norm_zero, zero_mul] at this; exact zero_ne_one this
    have hv : Valued.v (pv v a.val) ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    refine ⟨-WithZero.log (Valued.v (pv v a.val)), ((hb.nrm v _).2.1 _).1 ?_⟩
    rw [neg_neg, WithZero.exp_log hv]
  choose J hJ using hex
  have hfin : (Function.support J).Finite := by
    have h2 := (hb.ae a.val).and (hb.ae (a⁻¹).val)
    refine (Filter.eventually_cofinite.1 h2).subset ?_
    intro v hv
    simp only [Function.mem_support] at hv
    simp only [Set.mem_ofPred_eq]
    intro ⟨h1, h3⟩
    apply hv
    have e := nrm_mul_inv a v
    have h0 : ‖pv v a.val‖ = 1 := by
      have := norm_nonneg (pv v a.val); have := norm_nonneg (pv v (a⁻¹).val)
      exact le_antisymm h1 (by nlinarith)
    rw [hJ v] at h0
    have := zpow_right_injective₀ (by linarith [hq v] : (0:ℝ) < q v) (by linarith [hq v] : q v ≠ 1)
      (h0.trans (zpow_zero _).symm)
    simpa using this
  exact ⟨Finsupp.ofSupportFinite J hfin, fun v => by rw [Finsupp.ofSupportFinite_coe]; exact hJ v⟩
