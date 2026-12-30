import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.LogOnDisc

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA
  MvPowerSeries Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem restriction_sum_mono_eq_sum_component (hk : D.RestrictionMapIdentities₂) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {N : ℕ} (a : Fin N → padicRationalSpace p S.h)
    (f : Fin N → S.PS) (h : ∀ i, a i ∈ S.lat n ∧ f i ∈ S.PolydiscTateAlgebra ⊤) :
    ∃ B : Finset (padicRationalSpace p S.h), (∀ b ∈ B, b ∈ S.lat n) ∧
      D.k n (∑ i, S.mono (a i) (f i)) =
        ∑ b ∈ B, subst (primePowLogFamily D n) (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) *
          D.ua ((p : ℚ_[p]) ^ n • b) ∧
      ∀ b ∈ B, componentOfRepresentative S b (∑ i, S.mono (a i) (f i)) ∈ S.PolydiscTateAlgebra ⊤ := by
  classical
  set H := AddSubgroup.closure S.T with hH
  have hHT : ∀ t, t ∈ H → t ∈ S.T := fun t ht => (mem_closure_T S).mp ht
  have hne : ∀ i, (Finset.univ.filter fun j => a j - a i ∈ H).Nonempty :=
    fun i => ⟨i, by simp [H.zero_mem]⟩
  let jm : Fin N → Fin N := fun i => (Finset.univ.filter fun j => a j - a i ∈ H).min' (hne i)
  have hjm : ∀ i, a (jm i) - a i ∈ H := fun i => by
    have := Finset.min'_mem _ (hne i)
    simpa using this
  let bf : Fin N → padicRationalSpace p S.h := fun i => a (jm i)
  have key1 : ∀ i, a i - bf i ∈ H := fun i => by
    have := H.neg_mem (hjm i)
    rwa [neg_sub] at this
  have key2 : ∀ i i', a i - bf i' ∈ H ↔ bf i = bf i' := by
    intro i i'
    constructor
    · intro hii
      have hii' : a i - a i' ∈ H := by
        have h1 := H.add_mem hii (H.neg_mem (key1 i'))
        have : a i - bf i' + -(a i' - bf i') = a i - a i' := by abel
        rwa [this] at h1
      have hset : (Finset.univ.filter fun j => a j - a i ∈ H) =
          (Finset.univ.filter fun j => a j - a i' ∈ H) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          have := H.add_mem hj hii'
          have e : a j - a i + (a i - a i') = a j - a i' := by abel
          rwa [e] at this
        · intro hj
          have := H.sub_mem hj hii'
          have e : a j - a i' - (a i - a i') = a j - a i := by abel
          rwa [e] at this
      show a (jm i) = a (jm i')
      simp only [jm, hset]
    · intro he
      rw [← he]
      exact key1 i
  refine ⟨Finset.univ.image bf, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact (h (jm i)).1
  · have hx : (∑ i, S.mono (a i) (f i)) =
        Ideal.Quotient.mk _ (∑ i, AddMonoidAlgebra.single (a i) (f i)) := by
      rw [map_sum]; rfl
    have hpsi : ∀ b, componentOfRepresentative S b (∑ i, S.mono (a i) (f i)) =
        ∑ i, if a i - b ∈ H then f i * S.expLin (S.lin (a i - b)) else 0 := by
      intro b
      rw [hx, componentOfRepresentative_mk, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aedeca_psi_single]
    have hL : D.k n (∑ i, S.mono (a i) (f i)) =
        ∑ i, subst (primePowLogFamily D n) (f i * S.expLin (S.lin (a i - bf i))) *
          D.ua ((p : ℚ_[p]) ^ n • bf i) := by
      rw [restriction_eq_logRestrictionRingHom D n, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← restriction_eq_logRestrictionRingHom D n]
      have e : a i = bf i + (a i - bf i) := by abel
      rw [e, mono_add_T S (hHT _ (key1 i)), ← e,
        restriction_mono_eq_subst_mul D hk n]
    rw [hL]
    simp_rw [hpsi]
    have hR : ∀ b ∈ Finset.univ.image bf,
        subst (primePowLogFamily D n)
          (∑ i, if a i - b ∈ H then f i * S.expLin (S.lin (a i - b)) else 0) *
          D.ua ((p : ℚ_[p]) ^ n • b) =
        ∑ i, if bf i = b then subst (primePowLogFamily D n) (f i * S.expLin (S.lin (a i - b))) *
          D.ua ((p : ℚ_[p]) ^ n • b) else 0 := by
      intro b hb
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hb
      rw [← coe_substAlgHom (hasSubst_primePowLogFamily D n), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hc : a i - bf i0 ∈ H
      · rw [if_pos hc, if_pos ((key2 i i0).mp hc)]
      · rw [if_neg hc, if_neg (fun he => hc ((key2 i i0).mpr he)), map_zero, zero_mul]
    rw [Finset.sum_congr rfl hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq (Finset.univ.image bf) (bf i), if_pos (Finset.mem_image_of_mem bf
      (Finset.mem_univ i))]
  · intro b _
    have hx : (∑ i, S.mono (a i) (f i)) =
        Ideal.Quotient.mk _ (∑ i, AddMonoidAlgebra.single (a i) (f i)) := by
      rw [map_sum]; rfl
    rw [hx, componentOfRepresentative_mk, map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [aedeca_psi_single]
    split_ifs with hc
    · exact Subring.mul_mem _ (h i).2 (exp_OP S (hHT _ hc))
    · exact Subring.zero_mem _

end

end AbsoluteGrothendieck.TiltCurvesLeaf
