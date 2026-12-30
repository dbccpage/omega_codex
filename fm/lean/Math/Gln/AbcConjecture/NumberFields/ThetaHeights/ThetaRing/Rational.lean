module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Expansion
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Moment

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

theorem modularRational {M : ℕ} (hM : 0 < M) : ModularRational g M := by
  intro ι F hF hK
  set K := IntermediateField.adjoin ℚ {levelRoot M}
  have hsm : ∀ (k : K) (x : BaseRing g), k • x = (k : ℂ) • x := fun _ _ => rfl
  have hser : ∀ i, IsThetaSeries (levelField M) M (F i) := fun i =>
    isThetaSeries_of_mem_momentAlgebra hM (modularRing_le_momentAlgebra g M (hF i))
  have hcoeff : ∀ i d m, seriesCoeff M d m (F i) ∈ K := fun i d m => (hser i).seriesCoeff_mem hM d m
  rw [linearIndependent_iff'] at hK ⊢
  intro s c hc
  let b := Module.Free.chooseBasis K ℂ
  have key : ∀ j, ∀ i ∈ s, b.repr (c i) j = 0 := by
    intro j
    apply hK s (fun i => b.repr (c i) j)
    simp only [hsm]
    have hth : IsThetaSeries ⊤ M (∑ i ∈ s, ((b.repr (c i) j : K) : ℂ) • F i) := by
      refine Finset.sum_induction _ (IsThetaSeries ⊤ M) (fun _ _ => IsThetaSeries.add) ?_ ?_
      · simpa using isThetaSeries_algebraMap (g := g) (L := ⊤) M (Subfield.zero_mem _)
      · intro i _
        exact ((hser i).mono le_top).smul (Subfield.mem_top _)
    refine hth.eq_zero_of_seriesCoeff hM fun d m => ?_
    have h0 := congrArg (seriesCoeff M d m) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    let a : ι → K := fun i => ⟨seriesCoeff M d m (F i), hcoeff i d m⟩
    have h1 : ∑ i ∈ s, a i • c i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    have h2 := congrArg (fun z => b.repr z j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    have h3 : ∑ i ∈ s, (a i : ℂ) * ((b.repr (c i) j : K) : ℂ) = 0 := by
      have := congrArg (fun z : K => (z : ℂ)) h2
      push_cast at this
      exact this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  intro i hi
  exact (b.repr.map_eq_zero_iff).1 (Finsupp.ext fun j => key j i hi)

end AbcNumberFields.ThetaHeights
