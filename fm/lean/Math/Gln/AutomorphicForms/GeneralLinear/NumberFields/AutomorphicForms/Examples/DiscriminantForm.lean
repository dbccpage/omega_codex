import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.EigenformParameter
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Theorem

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open scoped Classical

namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top GeneralLinearForms.SatakeSystemBackground

theorem one_lt_placeNorm₂ {K : Type} [Field K] [NumberField K] (v : Pl K) : 1 < nm v := by
  have := (numberFieldPlaces_residueCard_holds K).1 v
  rw [q] at this; exact_mod_cast this

theorem chi_one (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by rw [Subsingleton.elim x 1, map_one]

theorem discriminant_form (h6 : ClassicalAdelicEigenformStep) (h9 : St_tau) : ∃ φ, IsAdelisation (1 : DirichletCharacter ℂ 1) normalisedTau (11 / 2) 12 ModularForm.discriminant φ := by
  obtain ⟨⟨f, e, h⟩, -⟩ := h9
  obtain ⟨φ, h⟩ := h6.holomorphic 1 one_pos 1 12 f tau h
  refine ⟨φ, ?_⟩
  convert h using 1
  · exact funext fun p => by rw [normalisedTau, ← zpow_natCast]; rfl
  · norm_num
  · exact e.symm

theorem IsAdelisation.sat_delta {s k f φ} (h : IsAdelisation (1 : DirichletCharacter ℂ 1) normalisedTau s k f φ) (v : Pl ℚ) : Sat v φ (delta v) :=
  (h.sat v _ fun d => (one_lt_placeNorm₂ v).ne' (Nat.dvd_one.1 d)).2 (by rw [chi_one, delta])

theorem tau_zero (h9 : St_tau) : tau 0 = 0 := by
  have := h9.2.2 2 0 Nat.prime_two
  rw [h9.2.1] at this
  simp only [mul_zero, dvd_zero, ite_true, Nat.zero_div, Nat.cast_ofNat] at this
  linear_combination (-1 / 2073 : ℂ) * this

theorem s_forms (h2 : St_one ℚ) (h6 : ClassicalAdelicEigenformStep) (h7 : St_sharp ℚ) (h8 : St_const ℚ) (h9 : St_tau) : St_forms where
  discriminant := discriminant_form h6 h9
  generic := by
    obtain ⟨⟨f, -, h⟩, -⟩ := id h9
    have e : tau = fun p : ℕ => ((√(p : ℝ) : ℝ) : ℂ) ^ 11 * normalisedTau p := funext fun p => by
      rcases p.eq_zero_or_pos with rfl | hp
      · simp [tau_zero h9]
      · have : rt p ≠ 0 := by simpa [rt] using hp.ne'
        rw [normalisedTau, mul_div_cancel₀ _ (pow_ne_zero _ this)]
    have := FiniteCoverTheory.Rational.dictionary.holomorphic 1 one_pos 1 11 f tau h
    rw [e] at this
    obtain ⟨g, a, -, b⟩ := ClassicalNewforms.RationalAutomorphy.form_of one_pos this
    have s (v : Pl ℚ) : Finset.univ.val.map ![g.α v, g.β v] = FiniteCoverTheory.Statement.satake g v := by simp [FiniteCoverTheory.Statement.satake, Fin.univ_succ]
    let π : ModelCorollaries.Statement.CuspFormAnyRank ℚ := ⟨2, two_pos, g.φ, (Ideal.finite_factors g.level_ne_bot).toFinset, fun v => ![g.α v, g.β v],
      Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact adelic_analysis_box_statement adelic_analysis_strong_approximation adelicAnalysis_average_holds adelicAnalysis_cusp_holds (h2 g).1,
      fun v hv => Main.SatakeParameterComparison.hasSatake (by rw [s]; exact (h2 g).2 v (by simpa using hv))⟩
    have p : π.params = FiniteCoverTheory.Statement.satake g := funext s
    refine ⟨π, ?_, p ▸ b rfl⟩
    filter_upwards [a] with v a
    rw [p, a, ClassicalNewforms.sys, ClassicalNewforms.roots, chi_one]
    refine Multiset.filter_eq_self.2 fun z hz z0 => ?_
    have := prod_two (normalisedTau (nm v)) 1
    rw [Multiset.prod_eq_zero (show 0 ∈ two (normalisedTau (nm v)) 1 from z0 ▸ hz)] at this
    exact zero_ne_one this
  weightOne := by
    obtain ⟨χ, f, a, e, h⟩ := FiniteCoverTheory.Rational.examples.eta
    obtain ⟨φ, h⟩ := h6.holomorphic 144 (by norm_num) χ 1 f a h
    refine ⟨χ, fun p => a p / rt p ^ (1 - 1 : ℤ), φ, ?_⟩
    convert h using 1
    · norm_num
    · exact (funext e).symm
  maass := by
    obtain ⟨μ, f, a, h⟩ := FiniteCoverTheory.Rational.examples.maass
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 - μ) two_pos
    obtain ⟨⟨φ, h⟩, m⟩ := h6.maass 1 one_pos 1 s f a (by rwa [hs, sub_sub_cancel])
    exact ⟨a, s, f, φ, h, m⟩
  every K _ _ n hn := by
    obtain ⟨E⟩ := Grand.Cusp.eigenformsExist K n
    obtain ⟨f, p⟩ := (LanglandsGroupStatements.s_eig K).2 n hn (Link.ofReleaseK E)
    have := (numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (Link.ofReleaseK E).S
    obtain ⟨g, e, i, -, l⟩ := s_ExactTransfers_St_rep K f
    exact ⟨g, by rw [e, ← (p v hv).1]; simp [LanglandsGroupStatements.EigenformK.params], i, fun τ => (l τ).1⟩
  sharp v := by
    obtain ⟨φ, h⟩ := discriminant_form h6 h9
    have s := h.sat_delta v
    obtain ⟨α, β, -, -, e⟩ := exists_two (normalisedTau (nm v)) 1
    rw [delta, e] at s
    obtain ⟨ψ, c, u⟩ := h7 v φ α β h.cusp s
    refine ⟨ψ, _, c, u, ?_⟩
    rw [norm_mul, (GeneralLinearForms.main.1.2 ℚ).1 ⟨2, two_pos, φ, h.cusp⟩ v _ s α (by simp), mul_one, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), q]
  constant v τ := ⟨h8.2.1, (h8.2.2.1 v).1, h8.2.2.2.1 τ, (h8.2.2.1 v).2, fun _ _ => h8.2.2.2.2 _⟩

end GeneralLinearForms.Examples₂
