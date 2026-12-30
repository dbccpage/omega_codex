import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDenominators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k]

theorem same_trans (hU : SatakeUniqueness.SatakeParametersUnique₂) {f g h : Form k} (h1 : Same f g) (h2 : Same f h) : Same g h :=
  (h1.and h2).mono fun u ⟨⟨a, a1, a2⟩, b, b1, b2⟩ => ⟨a, a2, by rw [hU k f u a b a1 b1]; exact b2⟩

theorem same_n (hq : NumberFieldPlaces.St_q1) {f g : Form k} (h : Same f g) : f.n = g.n := by
  haveI : Infinite (Pl k) := (hq k).2.1
  obtain ⟨u, a, h1, h2⟩ := h.exists
  rw [← h1.1, h2.1]

theorem hasRationalZetaIntegral_of_same [IsTotallyReal k] [AdeleTopologyProperties k] (hq : NumberFieldPlaces.St_q1) (hU : SatakeUniqueness.SatakeParametersUnique₂) (v : Pl k) (f g : Form k) (o : ℂ → ℤ) (h : Same f g) (hg : HasRationalZetaIntegral v g o) : HasRationalZetaIntegral v f o := by
  have hn := same_n hq h
  obtain ⟨n, pos, φf, cf⟩ := f
  obtain ⟨n', pos', φg, cg⟩ := g
  simp only at hn
  subst hn
  intro μ hμ
  obtain ⟨P, Q, hP, hQ, hform, hall⟩ := @hg μ hμ
  refine ⟨P, Q, hP, hQ, hform, fun φ hφ => hall φ ?_⟩
  obtain ⟨hc, hs, hl⟩ := hφ
  exact ⟨hc, same_trans hU h hs, hl⟩

theorem exA [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) (o : ℂ → ℤ) (ho : HasRationalZetaIntegral v f o) :
    ∃ A : Multiset ℂ, (0 : ℂ) ∉ A ∧ ∀ z ≠ 0, (A.count z : ℤ) = max (o z) 0 := by
  obtain ⟨P, Q, _, hQ, hform, _⟩ := ho μ
  set F : Finset ℂ := ((Q.roots.toFinset).image (·⁻¹)).filter fun z => z ≠ 0 ∧ 0 < o z with hF
  refine ⟨∑ z ∈ F, Multiset.replicate (o z).toNat z, ?_, fun w hw => ?_⟩
  · intro h0
    obtain ⟨z, hz, h1⟩ := Multiset.mem_sum.1 h0
    have := Multiset.eq_of_mem_replicate h1
    exact (Finset.mem_filter.1 hz).2.1 this.symm
  · rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_ite_eq' F w]
    by_cases hpos : 0 < o w
    · have hwF : w ∈ F := by
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w⁻¹, ?_, inv_inv w⟩, hw, hpos⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
        refine (Polynomial.rootMultiplicity_pos hQ).1 ?_
        have := hform w hw
        have a1 : (0 : ℤ) ≤ (P.rootMultiplicity w⁻¹ : ℤ) := Int.natCast_nonneg _
        omega
      rw [if_pos hwF, Int.toNat_of_nonneg hpos.le, max_eq_left hpos.le]
    · have hwF : w ∉ F := fun h => hpos (Finset.mem_filter.1 h).2.2
      rw [if_neg hwF, max_eq_right (not_lt.1 hpos)]; rfl

theorem diff_eul (v : Pl k) (hq : 0 < q v) (A : Multiset ℂ) : Differentiable ℂ fun s => eulerFactorPolynomial A (qs v s) := by
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqsd : Differentiable ℂ (qs v) := by
    unfold qs; exact (differentiable_id.neg).const_cpow (Or.inl hqc)
  unfold eulerFactorPolynomial
  induction A using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((differentiable_const _).sub ((differentiable_const _).mul hqsd)).mul ih

theorem main : NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → LocalZetaFunction.EigenformClassNonempty → LocalZetaFunction.OrdersUnique → WhittakerRays.St_o0 → WhittakerRays.St_o1 → WhittakerRays.St_o2 → WhittakerExponentBound.GodementJacquetDenominatorExists := by
  intro hq hU hclne hguni h0 h1 h2 k _ _ _ _ v μ _ ι hι
  have hq0 : 0 < q v := by have := (hq k).1 v; linarith
  have hex : ∀ f : Form k, ∃ (o : ℂ → ℤ) (A : Multiset ℂ), Eigen f → HasRationalZetaIntegral v f o ∧ (0 : ℂ) ∉ A ∧ ∀ z ≠ 0, (A.count z : ℤ) = max (o z) 0 := by
    intro f
    by_cases hE : Eigen f
    · obtain ⟨o, ho⟩ := h0 k v f hE
      obtain ⟨A, hA⟩ := exA v μ f o ho
      exact ⟨o, A, fun _ => ⟨ho, hA⟩⟩
    · exact ⟨fun _ => 0, 0, fun h => absurd h hE⟩
  choose o A hoA using hex
  refine ⟨fun f s => eulerFactorPolynomial (A f) (qs v s), ⟨fun f => diff_eul v hq0 (A f), fun f g hfg => ?_, fun f hf Ψ hΨ => ?_⟩, fun f s hE hz => ?_⟩
  · have hEf : Eigen f := hfg.mono fun u ⟨a, h, _⟩ => ⟨a, h⟩
    have hEg : Eigen g := hfg.mono fun u ⟨a, _, h⟩ => ⟨a, h⟩
    obtain ⟨hof, hAf0, hAf⟩ := hoA f hEf
    obtain ⟨hog, hAg0, hAg⟩ := hoA g hEg
    obtain ⟨φ, hφ⟩ := hclne k f hEf
    have hoo := hguni k v f (o f) (o g) φ hφ hof (hasRationalZetaIntegral_of_same hq hU v f g _ hfg hog)
    have : A f = A g := by
      ext z
      by_cases hz : z = 0
      · subst hz; rw [Multiset.count_eq_zero_of_notMem hAf0, Multiset.count_eq_zero_of_notMem hAg0]
      · have a1 := hAf z hz
        have a2 := hAg z hz
        rw [hoo z hz] at a1
        omega
    beta_reduce
    rw [this]
  · obtain ⟨hof, _, hAf⟩ := hoA f hf.1
    have hCl : InCuspidalClass f f.φ := ⟨f.cusp, hf.1.mono fun u ⟨a, h⟩ => ⟨a, h, h⟩, hf.2.1⟩
    rw [hι f.n]
    exact h2 k v μ f (o f) hof (A f) (fun z hz => by rw [hAf z hz]; exact le_max_left _ _) f.φ hCl Ψ hΨ
  · obtain ⟨hof, hA0, hAf⟩ := hoA f hE
    unfold eulerFactorPolynomial at hz
    obtain ⟨z, hzA, hz1⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hz)
    have hz0 : z ≠ 0 := fun h => hA0 (h ▸ hzA)
    have hzX : z * qs v s = 1 := (sub_eq_zero.1 hz1).symm
    have hzeq : (qs v s)⁻¹ = z := (eq_inv_of_mul_eq_one_left hzX).symm
    rw [hzeq]
    refine ((h1 k v f (o f) hE hof z hz0).1).1 ?_
    have a1 := hAf z hz0
    have a2 : 0 < (A f).count z := Multiset.count_pos.2 hzA
    by_contra hneg
    rw [max_eq_right (not_lt.1 hneg)] at a1
    omega

end GeneralLinearForms.Proofs₂.GodementJacquetDenominators
