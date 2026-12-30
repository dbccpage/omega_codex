import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology

theorem k2_ci {M : Type} [Monoid M] {a b f : M} (h1 : a * b = 1) (h2 : b * a = 1) (c : Commute f a) : Commute f b := by
  show f * b = b * f
  calc f * b = b * (a * f) * b := by rw [← mul_assoc, h2, one_mul]
    _ = b * (f * a) * b := by rw [c.eq]
    _ = b * f := by rw [mul_assoc, mul_assoc, h1, mul_one]

theorem commute_conj_of_commute_conj_inv {M : Type} [Monoid M] {a b f A : M} (h1 : a * b = 1) (c : Commute f (b * (A * a))) : Commute (a * f * b) A := by
  show a * f * b * A = A * (a * f * b)
  calc a * f * b * A = a * (f * (b * (A * a))) * b := by simp only [mul_assoc, h1, mul_one]
    _ = a * (b * (A * a) * f) * b := by rw [c.eq]
    _ = a * b * A * (a * f * b) := by simp only [mul_assoc]
    _ = A * (a * f * b) := by rw [h1, one_mul]

section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E]
  {α : E →* MulAut Q} {O : Subgroup Q} {o : IsOpen (O : Set Q)} {ψ : O →* ℂ_[p]}

variable (α ψ) in
def commutantNearOne : Subalgebra ℂ_[p] (Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ)) where
  carrier := {f | ∀ᶠ e in 𝓝 (1 : E), SurfaceElementCondition α f e}
  mul_mem' a b := (a.and b).mono fun _ h c A hc hA => (h.1 c A hc hA).mul_left (h.2 c A hc hA)
  add_mem' a b := (a.and b).mono fun _ h c A hc hA => (h.1 c A hc hA).add_left (h.2 c A hc hA)
  algebraMap_mem' r := Eventually.of_forall fun _ _ A _ _ => Algebra.commute_algebraMap_left r A

variable (cα : Continuous fun z : E × Q => α z.1 z.2) (hψ : ∀ (s : k2N p α O o) y, ψ (inducedActionHom s y) = ψ y)

def k2A (s : k2N p α O o) : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ) := (k2_on (inducedActionHom s) (continuous_inducedActionHom cα s) (hψ s)).choose
theorem inducedEnd_compatible (s : k2N p α O o) : IsActionOnCohomology ψ (inducedActionHom s) (k2A cα hψ s) := (k2_on (inducedActionHom s) (continuous_inducedActionHom cα s) (hψ s)).choose_spec
theorem inducedEnd_mul (s t : k2N p α O o) : k2A cα hψ (s * t) = k2A cα hψ t * k2A cα hψ s :=
  gi_uniq (inducedEnd_compatible cα hψ (s * t)) ((inducedActionHom_mul s t).symm ▸ gi_mul (inducedEnd_compatible cα hψ s) (inducedEnd_compatible cα hψ t))
theorem inducedEnd_one : k2A cα hψ 1 = 1 := gi_uniq (inducedEnd_compatible cα hψ 1) (by rw [inducedActionHom_one]; exact gi_one)
def k2T : k2N p α O o →* Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ) where
  toFun s := k2A cα hψ s⁻¹
  map_one' := by rw [inv_one, inducedEnd_one]
  map_mul' s t := by rw [mul_inv_rev, inducedEnd_mul]

theorem inducedEndInv_compatible (s : k2N p α O o) : IsActionOnCohomology ψ (inducedActionHom s⁻¹) (k2T cα hψ s) := inducedEnd_compatible cα hψ s⁻¹
theorem cohomologyOperator_inv_induced_by_action (s : k2N p α O o) : IsActionOnCohomology ψ (inducedActionHom s) (k2T cα hψ s⁻¹) := by
  have := inducedEndInv_compatible cα hψ s⁻¹
  rwa [inv_inv] at this
theorem cohomologyOperator_mul_inv (s : k2N p α O o) : k2T cα hψ s * k2T cα hψ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem cohomologyOperator_inv_mul (s : k2N p α O o) : k2T cα hψ s⁻¹ * k2T cα hψ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem k2_cm {f : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ)} (s : k2N p α O o) : SurfaceElementCondition α f s.1 ↔ Commute f (k2T cα hψ s) := by
  constructor
  · intro c
    exact k2_ci (cohomologyOperator_inv_mul cα hψ s) (cohomologyOperator_mul_inv cα hψ s) (c _ _ (fun _ => rfl) (cohomologyOperator_inv_induced_by_action cα hψ s))
  · intro c k A hk hA
    obtain rfl := eq_inducedActionHom_of_val s hk
    rw [gi_uniq hA (cohomologyOperator_inv_induced_by_action cα hψ s)]
    exact k2_ci (cohomologyOperator_mul_inv cα hψ s) (cohomologyOperator_inv_mul cα hψ s) c

theorem cohomologyOperator_conj_mem_commutantNearOne [IsTopologicalGroup E] {f : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ)} (hf : f ∈ commutantNearOne α ψ) (u : k2N p α O o) : k2T cα hψ u * f * k2T cα hψ u⁻¹ ∈ commutantNearOne α ψ := by
  have t : Tendsto (fun e : E => u.1⁻¹ * e * u.1) (𝓝 1) (𝓝 1) := by
    have c : Continuous fun e : E => u.1⁻¹ * e * u.1 := by fun_prop
    simpa using c.tendsto 1
  refine (t.eventually hf).mono fun e he c A hc hA => ?_
  refine commute_conj_of_commute_conj_inv (cohomologyOperator_mul_inv cα hψ u) (he _ _ (fun y => ?_) (gi_mul (gi_mul (inducedEndInv_compatible cα hψ u) hA) (cohomologyOperator_inv_induced_by_action cα hψ u)))
  simp [inducedActionHom_val, hc, map_mul]

theorem exists_finiteIndex_commute_commutantNearOne [Pf E] [FiniteDimensional ℂ_[p] (IR.TwistedFirstCohomology ψ)] : ∃ U : Subgroup (k2N p α O o), U.index ≠ 0 ∧ ∀ f ∈ commutantNearOne α ψ, ∀ u ∈ U, Commute f (k2T cα hψ u) := by
  obtain ⟨t, ht⟩ : (Subalgebra.toSubmodule (commutantNearOne α ψ)).FG := IsNoetherian.noetherian _
  have ev : ∀ᶠ e in 𝓝 (1 : E), ∀ f ∈ t, SurfaceElementCondition α f e := (Filter.eventually_all_finset t).2 fun f hf =>
    (show f ∈ Subalgebra.toSubmodule (commutantNearOne α ψ) from ht ▸ Submodule.subset_span hf)
  obtain ⟨S, hS, oS, oneS⟩ := mem_nhds_iff.1 ev
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oS oneS
  have : Finite (E ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen'
  have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H.toSubgroup.subgroupOf _, Subgroup.FiniteIndex.index_ne_zero, fun f hf u hu => ?_⟩
  have all : ∀ g ∈ t, SurfaceElementCondition α g u.1 := hS (hH hu)
  have m : f ∈ Submodule.span ℂ_[p] (t : Set (Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ))) := ht ▸ hf
  clear hf
  induction m using Submodule.span_induction with
  | mem g hg => exact (k2_cm cα hψ u).1 (all g hg)
  | zero => exact Commute.zero_left _
  | add a b _ _ ha hb => exact ha.add_left hb
  | smul r a _ ha => exact ha.smul_left r
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
