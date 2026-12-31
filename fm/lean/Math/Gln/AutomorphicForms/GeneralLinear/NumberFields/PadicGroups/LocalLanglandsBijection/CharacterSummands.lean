import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.DegreeAndFrobenius
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace ParameterAdditivity
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.UnitaryCharacterTheory BoundedParameterInverseRoots

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {φ ψ χ δ : Γ → ℂ} {d : ℕ}

theorem eq_zero (h : Eff φ) (e : φ 1 = 0) : φ = 0 := by
  obtain ⟨d, h⟩ := h
  obtain rfl : d = 0 := by exact_mod_cast h.map_one.symm.trans e
  exact eq_zero_of_isChar h

theorem summand_iff (a : Irred δ) (b : Eff φ) : Eff (φ - δ) ↔ ip δ φ ≠ 0 := by
  rw [← Nat.one_le_iff_ne_zero, le_innerProduct_iff_effective_sub a b, one_smul]

theorem eff_sub (a : Eff φ) (b : Eff ψ) (h : ∀ δ, Irred δ → ip δ ψ ≤ ip δ φ) : Eff (φ - ψ) := by
  obtain ⟨s, i, rfl⟩ := split a
  obtain ⟨s', i', rfl⟩ := split b
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 (show s' ≤ s from Multiset.le_iff_count.2 fun δ => by
    by_cases e : δ ∈ s'
    · rw [← ip_sum_eq_count (i' δ e) i, ← ip_sum_eq_count (i' δ e) i']; exact h δ (i' δ e)
    · simp [e])
  simpa using eff_sum fun χ m => (i χ (Multiset.mem_add.2 (.inr m))).1

theorem finite_summands (a : Eff φ) : {δ | Irred δ ∧ ip δ φ ≠ 0}.Finite := by
  obtain ⟨s, i, rfl⟩ := split a
  exact s.finite_toSet.subset fun δ h => by simpa [ip_sum_eq_count h.1 i] using h.2
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m m' : ℕ} {φ ψ δ : CompletionLanglandsSubgroup t → ℂ}

theorem countable_common [AdeleTopologyProperties K] (hp : PlaceOf t v) (a : Eff φ) (b : Eff ψ) : {y : ℝ | ∃ δ, Irred δ ∧ ip δ (nu (y * I) * φ) ≠ 0 ∧ ip δ ψ ≠ 0}.Countable := by
  have one (δ δ' : CompletionLanglandsSubgroup t → ℂ) (h : Irred δ) : {y : ℝ | nu (y * I) * δ = δ'}.Countable := by
    obtain ⟨d, hd⟩ := h.1
    obtain ⟨e, he⟩ := eff_zero (Γ := CompletionLanglandsSubgroup t)
    obtain ⟨g₀, m₀, e₀⟩ := (Pairs.s_degrees K p t v hp).2
    obtain ⟨g, dg, hg⟩ : ∃ g : CompletionLanglandsSubgroup t, 0 < WeilGroup.deg g.1.1 ∧ δ g ≠ 0 := by
      by_contra! z
      exact ne_zero h (s_pos p _ _ _ _ _ hd he ⟨g₀, m₀, by rw [e₀]; exact_mod_cast primeDegreeK_pos v⟩ z)
    have inj : Function.Injective fun y : ℝ => -(y * I) * WeilGroup.deg g.1.1 * Real.log (p : ℕ) := fun y y' e => by
      have l : (Real.log (p : ℕ) : ℂ) ≠ 0 := ofReal_ne_zero.2 log_pos.ne'
      simpa [l, dg.ne', -Complex.natCast_log] using e
    refine (((Set.countable_singleton (δ' g / δ g)).preimage_cexp).preimage_of_injOn inj.injOn).mono fun y hy => ?_
    exact eq_div_of_mul_eq hg (congrFun hy g)
  refine ((finite_summands a).countable.biUnion fun δ h => (finite_summands b).countable.biUnion fun δ' _ => one δ δ' h.1).mono ?_
  rintro y ⟨δ, h, h1, h2⟩
  have e : (((-y : ℝ) : ℂ) * I) = -(y * I) := by simp
  simp only [Set.mem_iUnion]
  refine ⟨nu ((-y : ℝ) * I) * δ, ⟨irred_twist _ h, ?_⟩, δ, ⟨h, h2⟩, ?_⟩
  · rwa [← ip_nu_imaginary_mul y, e, nu_mul_neg]
  · exact e ▸ nu_mul_neg _ δ

theorem order_mul {c c' : ℂ} (h : c ≠ 0) (h' : c' ≠ 0) : order v (c * c') = order v c + order v c' := by
  rw [order, norm_mul, Real.logb_mul (norm_ne_zero_iff.2 h) (norm_ne_zero_iff.2 h'), neg_add]; rfl

theorem exponent_ne {π : Adm v n} {L : Place v} {k c} (h : π.Exponent L k c) : c ≠ 0 := h.2.choose_spec.choose_spec.1

end ParameterAdditivity

end GeneralLinearForms.LocalBijection
