import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Curl.WeightZeroDirections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.PrescribedDifferences

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

local notation "ab" => Abelianization.of

section
variable {F : Type} [Group F] {V : Subgroup F} {g : ℕ}
def groupAlgebraRelatorCoordinate (p : ℕ) [Fact p.Prime] (α β : Fin g → V) (r : Fin g × Bool) : MonoidAlgebra ℂ_[p] (Abelianization V) :=
  if r.2 then groupAlgebraGeneratorDifference p α β (r.1, false) else -groupAlgebraGeneratorDifference p α β (r.1, true)

theorem R_span (α β : Fin g → V) : Ideal.span (Set.range (groupAlgebraGeneratorDifference p α β)) ≤ Ideal.span (Set.range (groupAlgebraRelatorCoordinate p α β)) :=
  Ideal.span_le.2 (by
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact Ideal.subset_span ⟨(i, true), rfl⟩
    · exact (neg_mem_iff (H := Ideal.span _)).1 (Ideal.subset_span ⟨(i, false), rfl⟩))

theorem translationAction_groupAlgebraRelatorCoordinate (α β : Fin g → V) (r : Fin g × Bool) {m : Abelianization V → ℂ_[p]} {M : F → ℂ_[p]}
    (h : ∀ v : V, m (ab v) = M v) (w : V) : translationAction _ _ (groupAlgebraRelatorCoordinate p α β r) m (ab w) = rho α β r M w := by
  obtain ⟨i, _ | _⟩ := r <;>
  simp [groupAlgebraRelatorCoordinate, groupAlgebraGeneratorDifference, rho, surfaceGenerator, -MonoidAlgebra.of_apply, translationAction_of, ← map_mul, h]
end

theorem fox_eq_sum_rho_of_kernel_invariant {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {V : Subgroup F} {g : ℕ} (α β : Fin g → V)
    (M : Fin g × Bool → F → ℂ_[p]) (hM : ∀ r, ∀ z ∈ AbelianisationKernel p V, ∀ y ∈ V, M r (z * y) = M r y) {w : F} (hw : w ∈ V) :
    foxRelatorSum₂ α β M w = ∑ r, rho α β r (M r) w := by
  have hc : ∀ i, cm (α i : F) (β i) ∈ AbelianisationKernel p V := fun i => commutator_mem_abelianisationKernel p (α i).2 (β i).2
  have hP : ∀ n, pf α β n ∈ AbelianisationKernel p V := fun n => by
    refine List.prod_induction (· ∈ AbelianisationKernel p V) (fun _ _ => mul_mem_abelianisationKernel p) ⟨one_mem _, fun φ hφ => padicHom_map_one₂ p hφ⟩
      fun z hz => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hz)
    exact hc i
  have h1 : ∀ r, ∀ z ∈ AbelianisationKernel p V, ∀ a ∈ V, M r (w * z * a) = M r (w * a) := fun r z hz a ha => by
    rw [← hM r _ (conj_mem_abelianisationKernel p hz hw) (w * a) (V.mul_mem hw ha)]
    simp [mul_assoc]
  rw [foxRelatorSum₂, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a1 := h1 (i, false) _ (hP i) 1 (one_mem _)
  have a2 := h1 (i, true) _ (hP i) _ (α i).2
  have a3 := h1 (i, false) _ (mul_mem_abelianisationKernel p (hP i) (hc i)) _ (β i).2
  have a4 := h1 (i, true) _ (mul_mem_abelianisationKernel p (hP i) (hc i)) 1 (one_mem _)
  rw [show w * (pf α β i * cm (α i : F) (β i)) * β i = w * pf α β i * α i * β i * (α i : F)⁻¹ by rw [cm]; group] at a3
  simp only [mul_one, ← mul_assoc] at a1 a4
  simp only [Fintype.sum_bool, rho, if_true, Bool.false_eq_true, if_false]
  linear_combination a1 + a2 - a3 - a4

theorem relatorKillerIsCurl_holds₂ (p : ℕ) [Fact p.Prime] : RelatorKillerIsCurl p := by
  intro B c V hO g α β hG h2 j b f hf
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  obtain ⟨X, hX, hI⟩ := exists_weightZero_directions_integrable hC hO hG j
  obtain ⟨hV, hVo, hN⟩ := hO
  choose m hm hm' using fun r => exists_descend_abelianBidegreePolynomials (hf.1.2.2 (gn α β r))
  have lo : IsLowerSet (TotalAndWeightOneDegreeBelow (j + 1) b) := fun a b h ha =>
    ⟨lt_of_le_of_lt (add_le_add h.1 h.2) ha.1, lt_of_le_of_lt h.2 ha.2⟩
  obtain ⟨φ, h1, h3⟩ := exists_antisymm_of_divergence_eq_zero (translationAction ℂ_[p] (Abelianization V)).toRingHom (groupAlgebraRelatorCoordinate p α β) (abelianBidegreePolynomials c.ρ V (TotalAndWeightOneDegreeBelow j b))
    (abelianBidegreePolynomials c.ρ V (TotalAndWeightOneDegreeBelow (j + 1) b)) (translationAction_mem_abelianBidegreePolynomials hC hV hVo lo) (by
      rintro ⟨i, _ | _⟩ n hn
      · show translationAction _ _ (-_) n ∈ _
        rw [map_neg]
        exact neg_mem (translationAction_sub_one_lowers_degree hC hV hVo j b _ n hn)
      · exact translationAction_sub_one_lowers_degree hC hV hVo j b _ n hn)
    (R_span α β (hX ⟨0, by omega⟩)) (R_span α β (hX ⟨1, by omega⟩))
    (fun n hn => by
      obtain ⟨n', a1, a2, -⟩ := hI ⟨0, by omega⟩ j b le_rfl n hn
      exact ⟨n', a1, a2⟩)
    (fun n hn h0 => by
      obtain ⟨n', a1, a2, a3⟩ := hI ⟨1, by omega⟩ j b le_rfl n hn
      exact ⟨n', a1, a3 _ (by simp) h0, a2⟩) m hm (funext_abelianization fun w => by
      rw [Finset.sum_apply]
      refine (Finset.sum_congr rfl fun r _ =>
        translationAction_groupAlgebraRelatorCoordinate α β r (M := fun y => f (y * gn α β r) - f y) (hm' r) w).trans ?_
      rw [← fox_eq_sum_rho_of_kernel_invariant α β _ (fun r z hz y _ => by
          rw [mul_assoc, map_mul_of_mem_abelianisationKernel p c.ρ hf.1 hz, map_mul_of_mem_abelianisationKernel p c.ρ hf.1 hz]; ring) w.2,
        GeneratorDifferences.fox_eq_sub_of_generator_differences α β _ f (fun r w => by ring), hf.2 _ _ hG.rl, sub_self]
      rfl)
  refine ⟨fun r s => extendByZeroLinear p V fun v => φ r s (ab v), fun r s => ⟨?_, ?_⟩, fun r w hw => ?_⟩
  · have e : (fun v : V => extendByZeroLinear p V (fun v => φ r s (ab v)) v) = fun v => φ r s (ab v) := 
      funext fun v => xt_one_apply_coe (fun v => φ r s (ab v)) v
    rw [e]
    exact (h1 r s).1
  · beta_reduce
    rw [← map_neg, (h1 r s).2]; rfl
  · refine (hm' r ⟨w, hw⟩).symm.trans ?_
    rw [h3 r, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => translationAction_groupAlgebraRelatorCoordinate α β s (fun v => (xt_one_apply_coe (fun v => φ r s (ab v)) v).symm) ⟨w, hw⟩

end
end AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
