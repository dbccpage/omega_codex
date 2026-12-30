import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Spreading.Basic

open Finset Tensor Real TopologicalSpace
open Fintype (card)

noncomputable section

namespace Gaussian

open Layout Classical

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O}

variable (F) in
structure PointedSpread : Type 1 where
  {𝒱 : WeightedValuedPoints O}
  {Q : Set Plane}
  {k : Plane → NonemptyCompacts Plane}
  keeps : SpreadSizeLE F 𝒱 Q k
  {point : Plane}
  point_mem : point ∈ Q
  {region : NonemptyCompacts Plane}
  convex : Convex ℝ (region : Set Plane)
  zero_mem : 0 ∈ region
  inside : ∀ q ∈ Q, {q} + k q ≤ region
  wide : 𝒱.massCoeff < F.ghzRateOn region

namespace PointedSpread

variable (𝒩 : PointedSpread F) (S : NonemptyCompacts Plane) (c : ℝ)

abbrev copies : NonemptyCompacts Plane := {𝒩.point} + 𝒩.k 𝒩.point

structure Message : Type 1 extends WeightedSamples O Plane where
  {Value : Type}
  [fintypeValue : Fintype Value]
  [nonempty : Nonempty Value]
  {P : ℝ}
  on : ∀ q ∉ 𝒩.Q, ∀ s t, partitions q s t
  hasLogBound : toWeightedSamples.HasLogBound F 𝒩.𝒱 P
  value : Ω → Value
  knows : partitions 𝒩.point ≤ .ker value

attribute [instance] Message.fintypeValue Message.nonempty

variable {𝒩}

namespace Message

variable (σ σ' : 𝒩.Message)

abbrev logCard : ℝ := log (card σ.Value)

abbrev spread : Layout σ.Ω := σ.partitions.spread 𝒩.k

theorem places_le : σ.spread.support ≤ 𝒩.region :=
  Set.insert_subset 𝒩.zero_mem
    (Set.iUnion₂_subset fun q leg => 𝒩.inside q (not_imp_comm.1 (σ.on q) leg))

theorem knows_value : ∀ p ∈ 𝒩.copies, σ.spread.partitionAt p ≤ .ker σ.value := by
  rintro _ ⟨_, rfl, x, hx, rfl⟩ s t same
  exact σ.knows (same _ (by simpa))

abbrev told : Layout σ.Ω := σ.spread.refineByFibres σ.value S

abbrev prod : 𝒩.Message where
  toWeightedSamples := σ.kron σ'.toWeightedSamples
  on q outside _ _ := ⟨σ.on q outside .., σ'.on q outside ..⟩
  hasLogBound := σ.hasLogBound.kron σ'.hasLogBound
  value := Prod.map σ.value σ'.value
  knows _ _ same := Prod.ext (σ.knows same.1) (σ'.knows same.2)

variable (𝒩) in
abbrev label (U : Type) [Fintype U] [Nonempty U] : 𝒩.Message where
  toWeightedSamples := ⟨.single U 𝒩.point, 1⟩
  on := by simp +contextual [ne_of_mem_of_not_mem 𝒩.point_mem]
  hasLogBound := WeightedSamples.hasLogBound_single ..
  value := id
  knows _ _ same := by simpa using same

theorem partitionAt_spread_label {U : Type} [Fintype U] [Nonempty U] {p} {u u' : U} :
    (label 𝒩 U).spread.partitionAt p u u' ↔ (p ∈ 𝒩.copies → u = u') := by
  simp [← SetLike.mem_coe, neg_add_eq_sub, forall_comm (α := _ ∈ _), -Prod.forall]

abbrev map {M : Type} [Fintype M] [Nonempty M] (f : σ.Value → M) : 𝒩.Message :=
  { σ with
    Value := M
    fintypeValue := ‹_›
    nonempty := ‹_›
    value := f ∘ σ.value
    knows := σ.knows.trans fun _ _ => congrArg f }

theorem exists_pow (n : ℕ) : ∃ σ' : 𝒩.Message, σ'.P = n * σ.P ∧ σ'.logCard = n * σ.logCard ∧
    (σ'.told S).size F σ'.weight = (σ.told S).size F σ.weight ^ n := by
  induction n with
  | zero => exact ⟨label 𝒩 Unit, by simp, by simp [logCard], by simp [size]⟩
  | succ n ih =>
    obtain ⟨σ', price, values, sizes⟩ := ih
    refine ⟨σ'.prod
      σ, by simp [price, add_one_mul], by simp [logCard, log_mul, values, add_one_mul], ?_⟩
    rw [pow_succ, ← sizes, ← size_prod]
    exact size_congr F (by simp [Setoid.ker_def, imp_and, forall_and, and_and_and_comm])

end Message

open Message

variable (𝒩) in
def HasExponent : Prop := ∀ σ : 𝒩.Message, (σ.told S).size F σ.weight ≤ exp (σ.P + c * σ.logCard)

variable (𝒩) in
abbrev IsTight : Prop := 𝒩.HasExponent S (F.ghzRateOn S - 𝒩.𝒱.massCoeff)

variable {S c}

theorem HasExponent.of_le_add (x : ℝ)
    (le : ∀ σ : 𝒩.Message, (σ.told S).size F σ.weight ≤ exp (σ.P + c * σ.logCard + x)) :
    𝒩.HasExponent S c := fun σ => by
  refine le_of_forall_pow_le_pow_mul_exp (c := x) (d := 0) (exp_nonneg _) fun n => ?_
  obtain ⟨σ', price, values, sizes⟩ := σ.exists_pow S n
  simpa [price, values, sizes, ← exp_nat_mul, ← exp_add, mul_add, mul_left_comm c] using le σ'

theorem IsTight.le_ghzRateOn (tight : 𝒩.IsTight S) : 𝒩.𝒱.massCoeff ≤ F.ghzRateOn S := by
  simpa [size, logCard, log_pos] using tight ((label 𝒩 Unit).map fun _ => true)

variable [F.IsHomogeneous]

omit [F.IsHomogeneous] in
theorem isTight_region : 𝒩.IsTight 𝒩.region := by
  set E := 𝒩.region
  set V := F.ghzRateOn E
  have V_pos : 0 < V := 𝒩.𝒱.massCoeff_nonneg.trans_lt 𝒩.wide
  refine .of_le_add (log 2 * V) fun σ => ?_
  set b := σ.P + (V - 𝒩.𝒱.massCoeff) * σ.logCard
  obtain ⟨a, large, sum_le, price⟩ := σ.hasLogBound.exists_shares σ.knows
  have pos (i) : 0 < a i := (large i).trans_lt' (by positivity)
  have log_ge (i) : -σ.logCard ≤ log (a i) := log_inv _ ▸ log_le_log (by positivity) (large i)
  let ν (i ω) := if i = σ.value ω then σ.weight ω else 0
  have part_le (i) : (σ.told E).size F (ν i) ≤ exp b * a i ^ V :=
    calc (σ.told E).size F (ν i) ≤ σ.spread.size F (ν i) :=
          size_le_of_isSimulatedBy F <| .of_eq (fun _ _ => rfl) fun _ _ hs _ ht known =>
            ⟨known, fun _ => (ite_ne_right_iff.1 hs).1.symm.trans (ite_ne_right_iff.1 ht).1⟩
      _ ≤ exp (σ.P + 𝒩.𝒱.massCoeff * log (a i)) := 𝒩.keeps { σ with weight := ν i } σ.on _ (price i)
      _ ≤ _ := by
          rw [rpow_def_of_pos (pos i), ← exp_add, exp_le_exp]
          linear_combination mul_le_mul_of_nonneg_left (log_ge i) (sub_pos.2 𝒩.wide).le
  calc _ = (σ.told E).size F (∑ i, ν i) := by simp [ν, sum_fn]
    _ ≤ (∑ i, (σ.told E).size F (ν i) ^ V⁻¹) ^ V := by
        simpa [E, V, sup_eq_right.2 σ.places_le] using
          size_sum_le F (L := σ.told E) (by simpa [E, sup_eq_right.2 σ.places_le]) ν
    _ ≤ (∑ i, (exp b * a i ^ V) ^ V⁻¹) ^ V :=
        rpow_le_rpow (sum_nonneg fun _ _ => by bound)
          (sum_le_sum fun i _ => rpow_le_rpow (size_nonneg ..) (part_le i) (by positivity)) V_pos.le
    _ = exp b * (∑ i, a i) ^ V := by
        simp [mul_rpow, ← mul_sum, rpow_nonneg, exp_nonneg, (pos _).le, sum_nonneg, V_pos.ne']
    _ ≤ _ := by
        grw [sum_le, rpow_def_of_pos two_pos, ← exp_add]
        exact sum_nonneg fun i _ => (pos i).le

theorem isClosed_isTight : IsClosed {S | 𝒩.IsTight S} := by
  refine isClosed_of_closure_subset fun S near σ => ?_
  let b (T) := exp (σ.P + (F.ghzRateOn (T ⊔ S) - 𝒩.𝒱.massCoeff) * σ.logCard)
  have closed : IsClosed {T | (σ.told S).size F σ.weight ≤ b T} :=
    isClosed_le continuous_const (by fun_prop)
  suffices {T | 𝒩.IsTight T} ⊆ _ by simpa [b] using closure_minimal this closed near
  intro T tight
  calc (σ.told S).size F σ.weight
    _ ≤ ((σ.told T).refineByFibres σ.value (T ⊔ S)).size F σ.weight :=
        size_le_of_partitionAt F fun _ _ _ ⟨⟨old, _⟩, new⟩ => ⟨old, (new <| .inr ·)⟩
    _ ≤ (σ.told T).size F σ.weight * exp ((F.ghzRateOn (T ⊔ S) - F.ghzRateOn T) * σ.logCard) :=
        size_refineByFibres_le_mul_exp_sub F (fun _ hp _ _ same => same.2 hp) le_sup_left
    _ ≤ b T := by
        grw [tight σ, ← exp_add]
        exact le_of_eq (congrArg exp (by ring))

end PointedSpread

end Gaussian
