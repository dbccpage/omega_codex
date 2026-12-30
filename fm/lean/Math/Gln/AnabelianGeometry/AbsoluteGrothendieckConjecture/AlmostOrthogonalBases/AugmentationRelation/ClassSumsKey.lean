import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AugmentationRelation.LinearTerm

namespace AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def classRepModSmallNorm (b : padicRationalSpace p S.h) : padicRationalSpace p S.h :=
  Quotient.out (QuotientAddGroup.mk b : padicRationalSpace p S.h ⧸ smallNormSubgroup S)

theorem classRepModSmallNorm_sub (b : padicRationalSpace p S.h) : b - classRepModSmallNorm S b ∈ S.T := by
  have h : (QuotientAddGroup.mk (classRepModSmallNorm S b) : padicRationalSpace p S.h ⧸ smallNormSubgroup S) =
      QuotientAddGroup.mk b := Quotient.out_eq' _
  rw [QuotientAddGroup.eq] at h
  have h' : b - classRepModSmallNorm S b = -classRepModSmallNorm S b + b := by abel
  rw [h']
  exact h

theorem classRepModSmallNorm_eq {b b' : padicRationalSpace p S.h} (h : b - b' ∈ S.T) :
    classRepModSmallNorm S b = classRepModSmallNorm S b' := by
  unfold classRepModSmallNorm
  congr 1
  rw [QuotientAddGroup.eq]
  have h' : -b + b' = -(b - b') := by abel
  rw [h']
  exact neg_mem_small₂ S h

open Classical in
theorem norm_sum_scaledCoord_le_of_classSums_key {α : Type*} (u : Finset α) (b : α → padicRationalSpace p S.h) (c : α → Cp)
    {n m : ℕ} (hmn : m ≤ n) (hT : S.T ⊆ (S.lat m : Set (padicRationalSpace p S.h))) (j : Fin S.h)
    (hb : ∀ k ∈ u, b k ∈ S.lat n) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ k ∈ u, ‖c k‖ ≤ M)
    (h0 : ∀ x : padicRationalSpace p S.h, ∑ k ∈ u, (if b k - x ∈ S.T then c k else 0) = 0) :
    ‖∑ k ∈ u, c k * scaledCoord S n j (b k)‖ ≤ ((p : ℝ) ^ (n - m))⁻¹ * M := by
  classical
  set r := classRepModSmallNorm S with hr
  have hTn : ∀ t ∈ S.T, t ∈ S.lat n := fun t ht => S.lat_mono hmn (hT ht)
  have hsplit : ∀ k ∈ u, c k * scaledCoord S n j (b k) =
      c k * scaledCoord S n j (r (b k)) + c k * scaledCoord S n j (b k - r (b k)) := by
    intro k hk
    have h1 : b k - r (b k) ∈ S.lat n := hTn _ (classRepModSmallNorm_sub S (b k))
    have h2 : r (b k) ∈ S.lat n := by
      have : r (b k) = b k - (b k - r (b k)) := by abel
      rw [this]
      exact sub_mem (hb k hk) h1
    rw [← mul_add, ← scaledCoord_add S j h2 h1, add_sub_cancel]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hfirst : ∑ k ∈ u, c k * scaledCoord S n j (r (b k)) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => r (b k)) (t := u.image fun k => r (b k))
      (fun k hk => Finset.mem_image_of_mem _ hk)]
    refine Finset.sum_eq_zero fun y hy => ?_
    obtain ⟨k0, _, rfl⟩ := Finset.mem_image.1 hy
    have exists_place_above₆ : ∀ k ∈ u.filter (fun k => r (b k) = r (b k0)),
        c k * scaledCoord S n j (r (b k)) = c k * scaledCoord S n j (r (b k0)) := by
      intro k hk
      rw [(Finset.mem_filter.1 hk).2]
    rw [Finset.sum_congr rfl exists_place_above₆, ← Finset.sum_mul, Finset.sum_filter]
    have hiff : ∀ k ∈ u, (if r (b k) = r (b k0) then c k else 0) =
        (if b k - r (b k0) ∈ S.T then c k else 0) := by
      intro k _
      have hrr : r (r (b k0)) = r (b k0) := by
        refine classRepModSmallNorm_eq S ?_
        have := neg_mem_small₂ S (classRepModSmallNorm_sub S (b k0))
        rwa [neg_sub] at this
      by_cases h : r (b k) = r (b k0)
      · rw [if_pos h, if_pos]
        rw [← h]
        exact classRepModSmallNorm_sub S (b k)
      · rw [if_neg h, if_neg]
        intro h'
        exact h ((classRepModSmallNorm_eq S h').trans hrr)
    rw [Finset.sum_congr rfl hiff, h0, zero_mul]
  rw [hfirst, zero_add]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul (scaledCoord_small S hmn j (hT (classRepModSmallNorm_sub S (b k)))) (hc k hk)
    (norm_nonneg _) (by positivity)

end

end AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation
