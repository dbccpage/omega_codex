import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Liouville
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Layout.Sums

open Finset Tensor Real Classical TopologicalSpace Gaussian Layout
open Function (update)
open Fintype (card)

noncomputable section

namespace Tensor

namespace Partitions

variable {Θ : Type} {κ : Partitions Plane Θ} [κ.HasFiniteSupport]
  {k k' : Plane → NonemptyCompacts Plane}

variable (κ) in
theorem finite_setOf_not_rel : {q | ¬∀ s t, κ q s t}.Finite := HasFiniteSupport.eventually_rel

variable (κ k) in
def spread : Layout Θ where
  support := ⟨⟨insert 0 (⋃ q ∈ {q | ¬∀ s t, κ q s t}, ↑({q} + k q)),
    .insert (κ.finite_setOf_not_rel.isCompact_biUnion fun q _ => ({q} + k q).isCompact) 0⟩, by simp⟩
  partitionAt p := ⟨fun s t => ∀ q, p - q ∈ k q → κ q s t, fun _ _ _ => Setoid.refl' ..,
    fun h q hq => Setoid.symm' _ (h q hq), fun h h' q hq => Setoid.trans' _ (h q hq) (h' q hq)⟩
  partitionAt_of_notMem hp s t q hq :=
    not_not.1 (hp <| .inr <| Set.mem_biUnion · ⟨q, rfl, _, hq, add_sub_cancel ..⟩) s t

@[simp] theorem partitionAt_spread {p : Plane} {s t : Θ} :
    (κ.spread k).partitionAt p s t ↔ ∀ q, p - q ∈ k q → κ q s t := .rfl

theorem meanRefines_spread {θ θ' : ℝ} (add_eq : θ + θ' = 1) :
    MeanRefines (κ.spread k) (κ.spread k') (κ.spread (θ • k + θ' • k')) θ θ' := by
  intro p s t known q hq
  obtain ⟨x, hx, x', hx', eq⟩ := NonemptyCompacts.mem_smul_add_smul.1 hq
  have copied {k x} (hx : x ∈ k q) : (κ.spread k).partitionAt (q + x) ≤ κ q :=
    fun _ _ same => same q (by simpa)
  have centre : θ • (q + x) + θ' • (q + x') = p := by
    linear_combination (norm := module) add_eq • q + eq
  exact known _ _ _ centre (copied hx) (copied hx')

end Partitions

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O} {𝒱 : WeightedValuedPoints O}
  {T T' : WeightedSamples O Plane} {P P' : ℝ} {q : Plane}

namespace WeightedSamples

variable (T F 𝒱 P) in
def HasLogBound : Prop :=
  ∃ (u : 𝒱.ι → ℝ) (h : ℝ), ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h = P ∧ LogMassLE T.weight h ∧
    ∀ i, (𝒱.valuedPoint i).IsApproximated (classOf T.partitions T.weight, u i) F.logBounds

theorem HasLogBound.kron (hT : T.HasLogBound F 𝒱 P) (hT' : T'.HasLogBound F 𝒱 P') :
    (T.kron T').HasLogBound F 𝒱 (P + P') := by
  obtain ⟨u, h, rfl, mass, cost⟩ := hT
  obtain ⟨u', h', rfl, mass', cost'⟩ := hT'
  refine ⟨u + u', h + h', ?_, mass.kron mass', fun i => (cost i).add (cost' i) (by simp)⟩
  simp [mul_add, sum_add_distrib, add_add_add_comm]

theorem HasLogBound.exists_shares (price : T.HasLogBound F 𝒱 P) {M : Type} [Fintype M] [Nonempty M]
    {c : T.Ω → M} (knows : T.partitions q ≤ .ker c) :
    ∃ a : M → ℝ, (∀ i, (card M : ℝ)⁻¹ ≤ a i) ∧ ∑ i, a i ≤ 2 ∧ ∀ i, HasLogBound F 𝒱
      { T with weight ω := if i = c ω then T.weight ω else 0 } (P + 𝒱.massCoeff * log (a i)) := by
  obtain ⟨u, h, rfl, mass, cost⟩ := price
  let part (i ω) := if i = c ω then T.weight ω else 0
  let a (i) := (∑ ω, ‖part i ω‖) / exp h + (card M : ℝ)⁻¹
  have pos (i) : 0 < a i := by positivity
  refine ⟨a, fun _ => le_add_of_nonneg_left
    (by positivity), ?sum, fun i => ⟨u, log (a i) + h, by ring, ?mass, fun j => ?cost⟩⟩
  case sum =>
    have total : ∑ i, ∑ ω, ‖part i ω‖ ≤ exp h := by
      rw [sum_comm]
      simpa [part, apply_ite norm] using! mass
    simpa [a, sum_add_distrib, ← sum_div, ← one_add_one_eq_two, div_le_one, exp_pos] using total
  case mass =>
    rw [LogMassLE, exp_add, exp_log (pos i), ← div_le_iff₀ (exp_pos h)]
    exact le_add_of_nonneg_right (by positivity)
  case cost =>
    have simulated : { T with weight := part i } ≤ T :=
      IsSimulatedBy.ite (knows.trans fun _ _ => congrArg (i = ·))
    exact rel_mono (cost j) ((𝒱.valuedPoint j).isSimulatedBy_comp simulated) le_rfl

theorem HasLogBound.push_add (price : T.HasLogBound F 𝒱 P) (c : Plane) :
    HasLogBound F 𝒱 ⟨T.partitions.push (· + c), T.weight⟩ P := by
  obtain ⟨u, h, total, mass, cost⟩ := price
  have invariant (z) (hz : z ∈ F.logBounds) : (.push (· + c) z.1, z.2) ∈ F.logBounds := by
    simpa [F.comap_add_const] using hz
  exact ⟨u, h, total, mass, fun i => (cost i).push invariant⟩

theorem hasLogBound_single (U : Type) [Fintype U] [Nonempty U] (q : Plane) :
    HasLogBound F 𝒱 ⟨.single U q, 1⟩ (𝒱.massCoeff * log (card U)) :=
  ⟨0, log (card U), by simp, by simp [LogMassLE, le_exp_log],
    fun _ => .of_mem (F.obeys.le_exp (single_rel_scalar_one (by simp) q) (by simp))⟩

end WeightedSamples

end Tensor

namespace Gaussian.Layout

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O} {𝒱 : WeightedValuedPoints O}
  {Q : Set Plane} {k : Plane → NonemptyCompacts Plane} {q : Plane}

variable (F 𝒱 Q k) in
def SpreadSizeLE : Prop :=
  ∀ T : WeightedSamples O Plane, (∀ q ∉ Q, ∀ s t, T.partitions q s t) →
    ∀ P, T.HasLogBound F 𝒱 P → (T.partitions.spread k).size F T.weight ≤ exp P

theorem spreadSizeLE_zero (hF : F.ObeysLiouville) : SpreadSizeLE F 𝒱 Q 0 := by
  rintro T - _ ⟨u, h, rfl, mass, cost⟩
  have adelic : (classOf T.partitions T.weight, ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h) ∈
      𝒱.adelicLogBounds F.logBounds := ⟨h, ⟨T, rfl, mass⟩, u, cost, rfl⟩
  refine ciSup_le fun _ => .trans (F.obeys.monotone ?_) (hF 𝒱 adelic :)
  exact IsSimulatedBy.of_eq (fun _ _ => rfl) fun _ _ _ _ _ known =>
    Partitions.restrict_apply.2 fun _ _ same => sub_eq_zero.1 same ▸ known

theorem SpreadSizeLE.ghzRateOn_le [F.IsHomogeneous] (keeps : SpreadSizeLE F 𝒱 Q k) (hq : q ∈ Q) :
    F.ghzRateOn (k q) ≤ 𝒱.massCoeff := by
  have le := calc exp (F.ghzRateOn (k q) * log (card Bool))
    _ = (constOn (k q + {q}) ⊥).size F (1 : Bool → O) := by simp [size_constOn]
    _ ≤ ((Partitions.single Bool q).spread k).size F 1 :=
        size_le_of_partitionAt F fun _ _ _ known ⟨a, ha, _, rfl, eq⟩ => by
          simpa using known q (by simpa [← eq])
    _ ≤ exp (𝒱.massCoeff * log (card Bool)) :=
        keeps ⟨.single Bool q, 1⟩ (by simp +contextual [ne_of_mem_of_not_mem hq]) _
          (WeightedSamples.hasLogBound_single ..)
  exact le_of_mul_le_mul_right (exp_le_exp.1 le) (log_pos (by simp))

section Enlarging

variable {Ω : Type} [Fintype Ω] {κ : Partitions Plane Ω} [κ.HasFiniteSupport] {μ : Ω → O}
  {S B : NonemptyCompacts Plane}

abbrev classAt (κ : Partitions Plane Ω) (q : Plane) (s : Ω) : Option (Quotient (κ q)) :=
  some (.mk _ s)

theorem size_spread_update_le (new : ∀ p, p - q ∈ S → p - q ∈ k q ∨ p ∈ B) :
    (κ.spread (update k q S)).size F μ ≤
      ((κ.spread k).refineByFibres (classAt κ q) B).size F μ := by
  refine size_le_of_partitionAt F fun p s t ⟨old, told⟩ q' copied => ?_
  obtain rfl | ne := eq_or_ne q' q
  · obtain before | hp := new p (by rwa [Function.update_self] at copied)
    · exact old _ before
    · exact Quotient.exact (Option.some.inj (told hp))
  · exact old q' (by rwa [Function.update_of_ne ne] at copied)

variable [F.IsHomogeneous]

theorem size_spread_piecewise_le {k'} (le : k ≤ k') (J : Finset Plane) :
    (κ.spread (J.piecewise k' k)).size F μ ≤ (κ.spread k).size F μ * exp (∑ q ∈ J,
      (F.ghzRateOn (k' q) - F.ghzRateOn (k q)) * log (card (Option (Quotient (κ q))))) := by
  induction J using Finset.induction with
  | empty => simp
  | insert q J new ih =>
    let L := κ.spread (J.piecewise k' k)
    have knows : ∀ p ∈ k q + {q}, L.partitionAt p ≤ .ker (classAt κ q) := by
      rintro _ ⟨x, hx, _, rfl, rfl⟩ s t same
      exact congrArg some (Quotient.sound (same _ (by simpa [new])))
    calc _ = (κ.spread (update (J.piecewise k' k) q (k' q))).size F μ := by rw [piecewise_insert]
      _ ≤ (L.refineByFibres (classAt κ q) (k' q + {q})).size F μ :=
          size_spread_update_le fun p hp => .inr ⟨_, hp, q, rfl, sub_add_cancel ..⟩
      _ ≤ L.size F μ * exp ((F.ghzRateOn (k' q) - F.ghzRateOn (k q)) *
            log (card (Option (Quotient (κ q))))) := by
          simpa using size_refineByFibres_le_mul_exp_sub F knows (add_le_add_left (le q) _)
      _ ≤ _ := by grw [ih, sum_insert new, add_comm, exp_add, mul_assoc]

end Enlarging

variable [F.IsHomogeneous]

theorem isClosed_spreadSizeLE : IsClosed {k | SpreadSizeLE F 𝒱 Q k} := by
  refine isClosed_of_closure_subset fun k near T on P price => ?_
  let J := T.partitions.finite_setOf_not_rel.toFinset
  let b (k' : Plane → NonemptyCompacts Plane) := exp P * exp (∑ q ∈ J, (F.ghzRateOn (k' q ⊔ k q) -
    F.ghzRateOn (k' q)) * log (card (Option (Quotient (T.partitions q)))))
  have bound (k') (keeps : SpreadSizeLE F 𝒱 Q k') :
      (T.partitions.spread k).size F T.weight ≤ b k' :=
    calc _ ≤ (T.partitions.spread (J.piecewise (k' ⊔ k) k')).size F T.weight :=
          size_le_of_partitionAt F fun p s t known q hq => by_contra fun apart =>
            have leg : q ∈ J := by simpa [J] using ⟨s, t, apart⟩
            apart (known q (by simp [leg, hq]))
      _ ≤ b k' := by grw [size_spread_piecewise_le le_sup_left, keeps T on P price]; rfl
  have closed : IsClosed {k' | (T.partitions.spread k).size F T.weight ≤ b k'} :=
    isClosed_le continuous_const (by fun_prop)
  calc (T.partitions.spread k).size F T.weight
    _ ≤ b k := closure_minimal (fun k' => bound k') closed near
    _ = exp P := by simp [b]

end Gaussian.Layout
