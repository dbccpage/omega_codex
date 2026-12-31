import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InductiveStep.TopDegree
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem extendByZero_eq_zero_of_notMem (N : Subgroup F) (q y : F) (m : N → ℂ_[p]) (hq : q ∉ N) (hy : y ∈ N) :
    xt p N q m y = 0 := by
  have h' : y * q⁻¹ ∉ N := by
    intro h
    apply hq
    have : y⁻¹ * (y * q⁻¹) ∈ N := N.mul_mem (N.inv_mem hy) h
    simpa using N.inv_mem this
  simp [xt, h']

open Classical in
theorem extendByZero_mul_out_sub (N : Subgroup F) [hN : N.Normal] (q q' : F ⧸ N) (m : N → ℂ_[p])
    (hq' : q'.out ∉ N) (v : N) :
    xt p N q'.out m ((v : F) * q.out) - xt p N q'.out m v = if q' = q then m v else 0 := by
  rw [extendByZero_eq_zero_of_notMem p N _ _ m hq' v.2, sub_zero]
  by_cases h : q' = q
  · subst h
    rw [if_pos rfl]
    have hm : (v : F) * q'.out * q'.out⁻¹ ∈ N := by simp
    simp only [xt]
    rw [dif_pos hm]
    congr 1
    ext
    simp
  · rw [if_neg h]
    have hm : (v : F) * q.out * q'.out⁻¹ ∉ N := by
      intro hm
      apply h
      have h1 : q.out * q'.out⁻¹ ∈ N := by
        have := N.mul_mem (N.inv_mem v.2) hm
        simpa [mul_assoc] using this
      have h2 : q'.out⁻¹ * q.out ∈ N := hN.mem_comm h1
      exact (QuotientGroup.out_eq' q').symm.trans ((QuotientGroup.eq.2 h2).trans (QuotientGroup.out_eq' q))
    simp [xt, hm]

open Classical in
theorem difference_sum_extendByZero (N : Subgroup F) [N.Normal] {m : ℕ} (s : Finset (F ⧸ N)) (hs : ∀ q' ∈ s, q'.out ∉ N)
    (a : Fin m → F → ℂ_[p]) (M : Fin m → N → ℂ_[p]) (q : F ⧸ N) (hq : q ∈ s) :
    dy p N (∑ q' ∈ s, ∑ i, a i q'.out • xt p N q'.out (M i)) q.out = ∑ i, a i q.out • M i := by
  funext v
  have key : ∀ q' ∈ s, ∀ i, (a i q'.out • xt p N q'.out (M i)) ((v : F) * q.out) -
      (a i q'.out • xt p N q'.out (M i)) v = if q' = q then a i q.out * M i v else 0 := by
    intro q' hq' i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
      extendByZero_mul_out_sub p N q q' (M i) (hs q' hq') v]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  simp only [dy, Finset.sum_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun q' hq' => Finset.sum_congr rfl (fun i _ => key q' hq' i)),
    Finset.sum_comm]
  simp [Finset.sum_ite_eq', hq]

theorem translateDifference_sub_sub (N : Subgroup F) (f h g : F → ℂ_[p]) (y : F) :
    dy p N (f - h - g) y = dy p N f y - dy p N h y - dy p N g y := by
  funext v
  simp only [dy, Pi.sub_apply]
  ring

def step_res (V N : Subgroup F) (h : N ≤ V) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (N → ℂ_[p]) :=
  LinearMap.funLeft ℂ_[p] ℂ_[p] (fun v : N => (⟨v, h v.2⟩ : V))

theorem restrict_mem_bidegreeProductSpan (V N : Subgroup F) (hNV : N ≤ V) (D : Set (ℕ × ℕ))
    (hres : ∀ d, ∀ h ∈ Mon p ρ V d, (fun v : N => h ⟨v, hNV v.2⟩) ∈ Mon p ρ N d) :
    ∀ g ∈ BidegreeProductSpan p ρ V D, step_res p V N hNV g ∈ BidegreeProductSpan p ρ N D := by
  intro g hg
  have hle : BidegreeProductSpan p ρ V D ≤ (BidegreeProductSpan p ρ N D).comap (step_res p V N hNV) := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨d, hd, hg⟩
    exact step_mon_mem p ρ N hd (hres d g hg)
  exact hle hg

theorem restrict_translateDifference (V N : Subgroup F) (hNV : N ≤ V) (f : F → ℂ_[p]) (y : F) :
    step_res p V N hNV (dy p V f y) = dy p N f y := rfl

theorem SS_subset_of_subset (V : Subgroup F) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') :
    BidegreeFunctionals p ρ V D ⊆ BidegreeFunctionals p ρ V D' :=
  fun _ hf => ⟨hf.1, hf.2.1, fun y => bidegreeProductSpan_le_of_subset p ρ V h (hf.2.2 y)⟩

theorem step_lower_insert (D : Set (ℕ × ℕ)) (t : ℕ × ℕ) (hD : IsLowerSet D)
    (ht : ∀ d, d < t → d ∈ D) : IsLowerSet (insert t D) := by
  intro a b hba ha
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (ht b hlt)
  · exact Set.mem_insert_of_mem _ (hD hba ha)
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
