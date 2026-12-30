import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.SemilinearBounded
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {A' : Set (Fin h → ℤ_[p])} {r : Fin (m + 1) → ℝ}

theorem bracket_mul_bracket [CharZero CC] (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a b : Fin h → ℤ_[p]) :
    br β a * br β b = br β (a + b) := by
  rw [br, br, br, expSeries_mul_expSeries]
  congr 1
  funext i
  rw [Pi.add_apply, hβ]

theorem bracket_zero_eq_one (hβ0 : ∀ i, β i 0 = 0) : br β 0 = (1 : PS m CC) := by
  rw [br, show (fun i => β i 0) = 0 from funext hβ0, expSeries_zero_eq_one]

theorem DLe_mono_bound₂ {f : PS m CC} {K K' : ℝ} (hf : DLe β A' r f K) (hK : K ≤ K') : DLe β A' r f K' := by
  obtain ⟨T, g, hT, e, hg⟩ := hf
  exact ⟨T, g, hT, e, fun a ha => gaussLe_mono (hg a ha) hK⟩

theorem DLe_zero_series {K : ℝ} : DLe β A' r (0 : PS m CC) K := ⟨∅, fun _ => 0, by simp, by simp, by simp⟩

theorem DLe_neg_series {f : PS m CC} {K : ℝ} (hf : DLe β A' r f K) : DLe β A' r (-f) K := by
  obtain ⟨T, g, hT, rfl, hg⟩ := hf
  exact ⟨T, fun a => -g a, hT, by simp [Finset.sum_neg_distrib, mul_neg], fun a ha => gaussLe_neg (hg a ha)⟩

theorem DLe_bracket_mul {a : Fin h → ℤ_[p]} (ha : a ∈ A') {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    DLe β A' r (br β a * g) K := ⟨{a}, fun _ => g, by simpa using ha, by simp, by simpa using hg⟩

theorem DLe_of_Le_of_zero_mem (hβ0 : ∀ i, β i 0 = 0) (h0 : (0 : Fin h → ℤ_[p]) ∈ A') {g : PS m CC} {K : ℝ}
    (hg : HasGaussNormLe r g K) : DLe β A' r g K := by
  have := DLe_bracket_mul (β := β) h0 hg
  rwa [bracket_zero_eq_one hβ0, one_mul] at this

theorem DLe_add_max [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {f g : PS m CC} {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hf : DLe β A' r f K) (hg : DLe β A' r g L) :
    DLe β A' r (f + g) (max K L) := by
  classical
  obtain ⟨T, u, hT, rfl, hu⟩ := hf
  obtain ⟨T', v, hT', rfl, hv⟩ := hg
  refine ⟨T ∪ T', fun a => (if a ∈ T then u a else 0) + (if a ∈ T' then v a else 0), ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    exacts [hT a h, hT' a h]
  · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]
  · intro a _
    refine gaussLe_add hr ?_ ?_
    · split_ifs with h
      exacts [hu a h, gaussLe_zero r hK]
    · split_ifs with h
      exacts [hv a h, gaussLe_zero r hL]

theorem DLe_sub_max [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {f g : PS m CC} {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hf : DLe β A' r f K) (hg : DLe β A' r g L) :
    DLe β A' r (f - g) (max K L) := by
  rw [sub_eq_add_neg]
  exact DLe_add_max hr hK hL hf (DLe_neg_series hg)

theorem DLe_mul_bound [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hA : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A')
    {f g : PS m CC} {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hf : DLe β A' r f K) (hg : DLe β A' r g L) :
    DLe β A' r (f * g) (K * L) := by
  classical
  obtain ⟨T, u, hT, rfl, hu⟩ := hf
  obtain ⟨T', v, hT', rfl, hv⟩ := hg
  refine ⟨(T ×ˢ T').image (fun x => x.1 + x.2),
    fun c => ∑ x ∈ (T ×ˢ T').filter (fun x => x.1 + x.2 = c), u x.1 * v x.2, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product] at hx
    exact hA _ (hT _ hx.1) _ (hT' _ hx.2)
  · rw [Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (g := fun x => x.1 + x.2)
        (t := (T ×ˢ T').image (fun x => x.1 + x.2)) (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.mp hx).2, ← bracket_mul_bracket hβ]
    ring
  · intro c _
    refine gaussLe_sum hr _ _ (mul_nonneg hK hL) fun x hx => ?_
    have hx' := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    exact gaussLe_mul hr (hu _ hx'.1) (hv _ hx'.2)

theorem HLe_of_DLe_same_forms {f : PS m CC} {K : ℝ} (hf : DLe β A' r f K) : HLe β r f K := by
  classical
  obtain ⟨T, g, -, rfl, hg⟩ := hf
  refine ⟨T.image (fun a _ => a), fun b => g (b 0), ?_, ?_⟩
  · rw [Finset.sum_image fun a _ b _ e => congrFun e 0]
    rfl
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hg a ha

theorem mem_Hl_of_mem_characterSumFunctions {f : PS m CC} (hf : f ∈ CharacterSumFunctions β A' r) : f ∈ HolomorphicFunctions β r :=
  let ⟨K, hK⟩ := hf; ⟨K, HLe_of_DLe_same_forms hK⟩

theorem DLe_max_zero {f : PS m CC} {K : ℝ} (hf : DLe β A' r f K) :
    DLe β A' r f (max K 0) := DLe_mono_bound₂ hf (le_max_left _ _)

def characterSumSubring₂ [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    (A : AddSubgroup (Fin h → ℤ_[p])) : Subring (PS m CC) where
  carrier := CharacterSumFunctions β (A : Set (Fin h → ℤ_[p])) r
  mul_mem' := by
    rintro f g ⟨K, hK⟩ ⟨L, hL⟩
    exact ⟨_, DLe_mul_bound hr hβ (fun a ha b hb => A.add_mem ha hb) (le_max_right K 0) (le_max_right L 0)
      (DLe_mono_bound₂ hK (le_max_left K 0)) (DLe_mono_bound₂ hL (le_max_left L 0))⟩
  one_mem' := ⟨1, DLe_of_Le_of_zero_mem (additiveForm_apply_zero hβ) A.zero_mem (by simpa using gaussLe_C (r := r) (1 : CC))⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨L, hL⟩
    exact ⟨_, DLe_add_max hr (le_max_right K 0) (le_max_right L 0)
      (DLe_mono_bound₂ hK (le_max_left K 0)) (DLe_mono_bound₂ hL (le_max_left L 0))⟩
  zero_mem' := ⟨0, DLe_zero_series⟩
  neg_mem' := by
    rintro f ⟨K, hK⟩
    exact ⟨K, DLe_neg_series hK⟩

theorem mem_characterSumSubring_iff [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (A : AddSubgroup (Fin h → ℤ_[p])) (f : PS m CC) :
    f ∈ characterSumSubring₂ hr hβ A ↔ f ∈ CharacterSumFunctions β (A : Set (Fin h → ℤ_[p])) r := Iff.rfl

theorem C_mem_characterSumFunctions₂ (hβ0 : ∀ i, β i 0 = 0) (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (c : CC) :
    (C c : PS m CC) ∈ CharacterSumFunctions β A' r := ⟨_, DLe_of_Le_of_zero_mem hβ0 h0 (gaussLe_C c)⟩

theorem bracket_mem_characterSumFunctions {a : Fin h → ℤ_[p]} (ha : a ∈ A') : br β a ∈ CharacterSumFunctions β A' r :=
  ⟨1, by
    have := DLe_bracket_mul (β := β) (r := r) ha (by simpa using gaussLe_C (r := r) (1 : CC))
    rwa [mul_one] at this⟩

theorem groupRing_le_characterSumSubring [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (A : AddSubgroup (Fin h → ℤ_[p])) (F : Set CC) :
    GroupRingImage₂ β F (A : Set (Fin h → ℤ_[p])) ≤ characterSumSubring₂ (r := r) hr hβ A := by
  rw [GroupRingImage₂, Subring.closure_le]
  rintro x (⟨c, -, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact C_mem_characterSumFunctions₂ (additiveForm_apply_zero hβ) A.zero_mem c
  · exact bracket_mem_characterSumFunctions ha

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
