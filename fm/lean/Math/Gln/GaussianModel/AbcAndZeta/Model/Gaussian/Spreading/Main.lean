import Gln.ForMathlib.Analysis.Normed.MarkovKakutani
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Spreading.Contraction
later_mathlib

open Tensor Partitions Real Classical Metric TopologicalSpace NonemptyCompacts
open Function (update)

noncomputable section

namespace Gaussian.Layout

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O} {𝒱 : WeightedValuedPoints O}
  {Q : Set Plane} [F.IsCurved] [F.IsHomogeneous]

variable (F 𝒱 Q) in
def spreadsOfFullRate : Set (Plane → NonemptyCompacts Plane) :=
  {k | (∀ q, 0 ≤ k q ∧ F.ghzRateOn (k q) ≤ 𝒱.massCoeff) ∧ SpreadSizeLE F 𝒱 Q k ∧
    ∀ q ∈ Q, F.ghzRateOn (k q) = 𝒱.massCoeff}

variable (hF : F.ObeysLiouville)

variable (F) in
theorem isCompact_forall_ghzRateOn_le (l : ℝ) :
    IsCompact {k : Plane → NonemptyCompacts Plane | ∀ q, 0 ≤ k q ∧ F.ghzRateOn (k q) ≤ l} := by
  obtain ⟨c, pos, normed⟩ := F.exists_mul_norm_le
  refine isCompact_pi_infinite fun _ => .of_isClosed_subset
    (isCompact_subsets_of_isCompact (isCompact_closedBall 0 (l / c)))
    (isClosed_Ici.inter (isClosed_le F.continuous_ghzRateOn continuous_const)) ?_
  intro S ⟨zero, rate⟩ p hp
  have short : F.norm p ≤ l := by
    simpa [F.ghzRateOn_pair] using
      (F.ghzRateOn_mono (S := {0, p}) (Set.pair_subset (zero rfl) hp)).trans rate
  simpa [le_div_iff₀' pos] using (normed p).trans short

theorem isCompact_spreadsOfFullRate : IsCompact (spreadsOfFullRate F 𝒱 Q) := by
  have full : IsClosed {k : Plane → NonemptyCompacts Plane | ∀ q ∈ Q,
      F.ghzRateOn (k q) = 𝒱.massCoeff} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun q _ => isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_forall_ghzRateOn_le F _).inter_right
    ((isClosed_spreadSizeLE (F := F)).inter full)

include hF

theorem spreadsOfFullRate_nonempty_of_finite (hQ : Q.Finite) :
    (spreadsOfFullRate F 𝒱 Q).Nonempty := by
  have compact := (isCompact_forall_ghzRateOn_le F 𝒱.massCoeff).inter_right
    (isClosed_spreadSizeLE (F := F) (𝒱 := 𝒱) (Q := Q))
  obtain ⟨k : Plane → _, -, ⟨bounded, keeps⟩, maximal⟩ := compact.exists_le_minimal (α := _ᵒᵈ)
    ⟨fun q => ⟨le_rfl, (spreadSizeLE_zero hF).ghzRateOn_le (Set.mem_univ q)⟩, spreadSizeLE_zero hF⟩
  refine ⟨k, bounded, keeps, fun q hq => (bounded q).2.eq_of_not_lt fun narrow => ?_⟩
  obtain ⟨a, new, larger⟩ := SpreadSizeLE.exists_update keeps hQ hq narrow
  set k' := update k q (k q ⊔ {a})
  have le : ∀ q', k q' ≤ k' q' := le_update_self_iff.2 le_sup_left
  have rate (q') : F.ghzRateOn (k' q') ≤ 𝒱.massCoeff := by
    obtain rfl | ne := eq_or_ne q' q
    · exact larger.ghzRateOn_le hq
    · simpa [k', ne] using (bounded q').2
  have ge : ∀ q', k' q' ≤ k q' :=
    maximal ⟨fun q' => ⟨(bounded q').1.trans (le q'), rate q'⟩, larger⟩ le
  exact new (ge q (by simp [k', ← SetLike.mem_coe]))

theorem spreadsOfFullRate_univ_nonempty : (spreadsOfFullRate F 𝒱 .univ).Nonempty := by
  let C (Q : Finset Plane) := spreadsOfFullRate F 𝒱 Q
  have anti : Antitone C := fun Q Q' le k ⟨bounded, keeps, full⟩ =>
    ⟨bounded, fun T on => keeps T fun q out => on q (mt (le ·) out), fun q hq => full q (le hq)⟩
  have compact (Q) : IsCompact (C Q) := isCompact_spreadsOfFullRate
  obtain ⟨k, all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    anti.directed_ge (spreadsOfFullRate_nonempty_of_finite hF ·.finite_toSet) compact
    (compact · |>.isClosed)
  choose bounded keeps full using Set.mem_iInter.1 all
  exact ⟨k, bounded ∅, fun T _ => keeps T.partitions.finite_setOf_not_rel.toFinset T (by simp),
    fun q _ => full {q} q (by simp)⟩

variable (𝒱) in
theorem exists_spreadSizeLE : ∃ Λ : NonemptyCompacts Plane, F.ghzRateOn Λ = 𝒱.massCoeff ∧
    ∀ (T : WeightedSamples O Plane) P, T.HasLogBound F 𝒱 P →
      (T.partitions.spread fun _ => Λ).size F T.weight ≤ exp P := by
  let C := spreadsOfFullRate F 𝒱 .univ
  have convex : Convex ℝ C := by
    intro k ⟨bounded, keeps, full⟩ k' ⟨bounded', keeps', full'⟩ θ θ' hθ hθ' sum
    have rate (q) : F.ghzRateOn ((θ • k + θ' • k') q) = 𝒱.massCoeff := by
      simp [F.ghzRateOn_smul_add_smul hθ hθ', full, full', ← add_mul, sum]
    refine ⟨fun q => ⟨?zero, (rate q).le⟩, fun T on P price => ?keeps, fun q _ => rate q⟩
    case zero => exact Set.singleton_subset_iff.2 (mem_smul_add_smul.2
      ⟨0, (bounded q).1 rfl, 0, (bounded' q).1 rfl, by simp⟩)
    case keeps =>
      calc _ ≤ _ := size_le_rpow_mul_rpow F hθ hθ' sum (meanRefines_spread sum)
        _ ≤ exp P ^ θ * exp P ^ θ' := by grw [keeps T on P price, keeps' T on P price] <;> bound
        _ = exp P := by rw [← rpow_add (exp_pos P), sum, rpow_one]
  let S (b : Plane) : (Plane → NonemptyCompacts Plane) →+[ℝ] Plane → NonemptyCompacts Plane :=
    { toFun k q := k (q + b)
      map_smul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  have maps (b) : C.MapsTo (S b) C := by
    intro k ⟨bounded, keeps, full⟩
    refine ⟨fun q => bounded _, fun T _ P price => ?_, fun q _ => full _ trivial⟩
    calc _ ≤ ((T.partitions.push (· + b)).spread k).size F T.weight :=
          size_le_of_add F b fun p s t known q hq => push_apply.1 (known (q + b) (by simpa)) q rfl
      _ ≤ exp P := keeps ⟨T.partitions.push (· + b), T.weight⟩ (by simp) P (price.push_add b)
  have comm (a b k) : S a (S b k) = S b (S a k) := funext fun q => congrArg k (add_right_comm ..)
  have continuous (b) : Continuous (S b) := continuous_pi fun q => continuous_apply (q + b)
  obtain ⟨k, ⟨-, keeps, full⟩, fixed : ∀ b, (fun q => k (q + b)) = k⟩ :=
    isCompact_spreadsOfFullRate.exists_forall_apply_eq_of_commute convex
      (spreadsOfFullRate_univ_nonempty hF) S maps (fun a b k _ => comm a b k) continuous
      fun k => funext fun q => (k q).zero_smul
  have constant : k = fun _ => k 0 := funext fun q => by simpa using congrFun (fixed q) 0
  exact ⟨k 0, full 0 trivial, fun T => constant ▸ keeps T (by simp)⟩

end Gaussian.Layout
