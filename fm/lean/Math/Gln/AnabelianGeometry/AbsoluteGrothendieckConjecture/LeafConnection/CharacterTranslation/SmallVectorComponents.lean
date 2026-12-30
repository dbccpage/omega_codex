import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.ExponentialSmallDisc
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.HolomorphicRing

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {R : Fin (m + 1) → ℝ}

theorem bracket_add₂ (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a b : Fin h → ℤ_[p]) :
    br β (a + b) = br β a * br β b := by
  unfold br
  rw [← expSeries_add]
  congr 1
  funext i
  exact hβ i a b

def tr_L (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hR : ∀ i, 0 < R i) : AddSubgroup (Fin h → ℤ_[p]) where
  carrier := {a | ∀ i, R i * ‖β i a‖ < expConvergenceRadius p}
  zero_mem' i := by
    have : β i 0 = 0 := (AddMonoidHom.mk' (β i) (hβ i)).map_zero
    rw [this, norm_zero, mul_zero]
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1
  add_mem' {a b} ha hb i := by
    rw [hβ]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (hR i).le) ?_
    rw [mul_max_of_nonneg _ _ (hR i).le]
    exact max_lt (ha i) (hb i)
  neg_mem' {a} ha i := by
    have : β i (-a) = -β i a := (AddMonoidHom.mk' (β i) (hβ i)).map_neg a
    rw [this, norm_neg]
    exact ha i

theorem DLe_sum_bracket_mul (hR : ∀ i, 0 < R i) {ι : Type} (S : Finset ι) (u : ι → Fin h → ℤ_[p]) (f : ι → PS m CC)
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i ∈ S, HasGaussNormLe R (f i) K) :
    DLe β Set.univ R (∑ i ∈ S, br β (u i) * f i) K := by
  classical
  refine ⟨S.image u, fun a => ∑ i ∈ S with u i = a, f i, fun _ _ => trivial, ?_, fun a _ =>
    gaussLe_sum (fun i => (hR i).le) _ _ hK fun i hi => hf i (mem_filter.1 hi).1⟩
  rw [← sum_fiberwise_of_maps_to (g := u) (t := S.image u) fun i hi => mem_image_of_mem u hi]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

def tr_IndAt (p : ℕ) (CC : Type) [NontriviallyNormedField CC] {m : ℕ} (R : Fin (m + 1) → ℝ) : Prop :=
  (∀ y : Fin (m + 1) → CC, (∀ i, R i * ‖y i‖ < expConvergenceRadius p) → HasGaussNormLe R (ex y) 1) ∧
    ∀ (ι : Type) (T : Finset ι) (y : ι → Fin (m + 1) → CC) (g : ι → PS m CC),
      (∀ a ∈ T, MvPowerSeries.IsRestricted R (g a)) →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ i, expConvergenceRadius p < R i * ‖y a i - y b i‖) →
      ∑ a ∈ T, ex (y a) * g a = 0 → ∀ a ∈ T, g a = 0

theorem tr_restr_sum {ι : Type} (S : Finset ι) (f : ι → PS m CC)
    (hf : ∀ i ∈ S, ∃ K, HasGaussNormLe R (f i) K) : MvPowerSeries.IsRestricted R (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (gaussLe_zero (CC := CC) R le_rfl).1
  | insert a S ha ih =>
    rw [sum_insert ha]
    obtain ⟨K, hK⟩ := hf a (mem_insert_self _ _)
    exact MvPowerSeries.isRestricted.add R hK.1 (ih fun i hi => hf i (mem_insert_of_mem hi))

open Classical in
theorem tr_comp_zero (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hR : ∀ i, 0 < R i) (hG : Gen β R)
    (hI : tr_IndAt p CC R) {ι : Type} (S : Finset ι) (v : ι → Fin h → ℤ_[p]) (f : ι → PS m CC)
    (hf : ∀ i ∈ S, ∃ K, HasGaussNormLe R (f i) K) (h0 : ∑ i ∈ S, br β (v i) * f i = 0) (a0 : Fin h → ℤ_[p]) :
    ∑ i ∈ S with v i - a0 ∈ tr_L hβ hR, br β (v i - a0) * f i = 0 := by
  set L := tr_L hβ hR
  let π : (Fin h → ℤ_[p]) → (Fin h → ℤ_[p]) ⧸ L := QuotientAddGroup.mk
  have hπ : ∀ a b, π a = π b ↔ a - b ∈ L := fun a b => QuotientAddGroup.eq_iff_sub_mem
  have hout : ∀ q, π q.out = q := fun q => Quotient.out_eq q
  have key := hI.2 _ (insert (π a0) (S.image fun i => π (v i))) (fun q i => β i q.out)
    (fun q => ∑ i ∈ S with π (v i) = q, br β (v i - q.out) * f i) (fun q _ => ?_) (fun q _ q' _ hne => ?_) ?_
    (π a0) (mem_insert_self _ _)
  · have h1 : ∀ i, br β (v i - a0) = br β ((π a0).out - a0) * br β (v i - (π a0).out) := fun i => by
      rw [← bracket_add₂ hβ]; congr 1; abel
    simp only [h1, mul_assoc, ← mul_sum, ← hπ]
    rw [key, mul_zero]
  · refine tr_restr_sum _ _ fun i hi => ?_
    obtain ⟨hi, hq⟩ := mem_filter.1 hi
    obtain ⟨K, hK⟩ := hf i hi
    exact ⟨_, gaussLe_mul (fun i => (hR i).le) (hI.1 _ ((hπ _ _).1 (hq.trans (hout q).symm))) hK⟩
  · have h1 : ¬ (q.out - q'.out ∈ L) := fun h => hne (by rw [← hout q, ← hout q']; exact (hπ _ _).2 h)
    obtain ⟨i, hi⟩ := not_forall.1 h1
    have h2 : β i (q.out - q'.out) = β i q.out - β i q'.out := (AddMonoidHom.mk' (β i) (hβ i)).map_sub _ _
    exact ⟨i, h2 ▸ lt_of_le_of_ne (not_lt.1 hi) ((hG i).2.2 _).symm⟩
  · rw [← h0, ← sum_fiberwise_of_maps_to (g := fun i => π (v i)) (t := insert (π a0) (S.image fun i => π (v i)))
      fun i hi => mem_insert_of_mem (mem_image_of_mem _ hi)]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    congr 1
    exact (bracket_add₂ hβ q.out _).symm.trans (by rw [add_sub_cancel])

open Classical in
theorem tr_comp_le (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hR : ∀ i, 0 < R i) (hG : Gen β R)
    (hI : tr_IndAt p CC R) {ι : Type} (S : Finset ι) (v : ι → Fin h → ℤ_[p]) (x : ι → CC) {K : ℝ} (hK : 0 ≤ K)
    (hD : DLe β Set.univ R (∑ i ∈ S, MvPowerSeries.C (x i) * br β (v i)) K) (a0 : Fin h → ℤ_[p]) :
    HasGaussNormLe R (∑ i ∈ S with v i - a0 ∈ tr_L hβ hR, MvPowerSeries.C (x i) * br β (v i - a0)) K := by
  obtain ⟨T, f, -, he, hf⟩ := hD
  have h0 := tr_comp_zero hβ hR hG hI (S.disjSum T) (Sum.elim v id)
    (Sum.elim (fun i => MvPowerSeries.C (x i)) fun a => -f a) ?_ ?_ a0
  · rw [sum_filter, sum_disjSum] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, id, ← sum_filter, mul_neg, sum_neg_distrib] at h0
    have h1 : ∑ i ∈ S with v i - a0 ∈ tr_L hβ hR, MvPowerSeries.C (x i) * br β (v i - a0) =
        ∑ a ∈ T with a - a0 ∈ tr_L hβ hR, br β (a - a0) * f a := by
      rw [sum_filter]
      simp only [mul_comm (MvPowerSeries.C _)]
      exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h0)
    rw [h1]
    refine gaussLe_sum (fun i => (hR i).le) _ _ hK fun a ha => ?_
    obtain ⟨ha, hq⟩ := mem_filter.1 ha
    simpa [br] using gaussLe_mul (fun i => (hR i).le) (hI.1 _ hq) (hf a ha)
  · rintro (i | a) hi
    · exact ⟨_, gaussLe_C _⟩
    · exact ⟨_, gaussLe_neg (hf a (inr_mem_disjSum.1 hi))⟩
  · rw [sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, id, mul_neg, sum_neg_distrib, ← he]
    simp only [mul_comm (br β _)]
    exact add_neg_cancel _

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
