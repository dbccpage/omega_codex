import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.EmbeddingAgreement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def HasApproxImageCoeffs {r : ℕ} {O S₀ S₁ K K' : Type} [NormedCommRing O] [NormedField S₀] [NormedField S₁] [NormedCommRing K]
    [NormedCommRing K'] {D : PolarGapData r O} (C : PolarGapLaurentChart D S₀ K) (C' : PolarGapLaurentChart D S₁ K') (s : S₀ → S₁) (δ : ℝ) (u : K) (u' : K') : Prop :=
  ∀ j i, ‖C'.co u' j i - s (C.co u j i)‖ ≤ δ

section MQ
variable {S₀ S₁ : Type} [NormedField S₀] [IsUltrametricDist S₀] [NormedField S₁] [IsUltrametricDist S₁] {s : S₀ → S₁} {ρ : ℝ}

theorem norm_approximateHom_sum_sub_sum_le (hs : IsApproximateHom s ρ) {ι : Type} (T : Finset ι) (g : ι → S₀) (hg : ∀ i ∈ T, ‖g i‖ ≤ 1) (hρ : 0 ≤ ρ) :
    ‖s (∑ i ∈ T, g i) - ∑ i ∈ T, s (g i)‖ ≤ ρ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sub_zero]; exact ((hs.2 0 0 (by simp) (by simp)).1).trans (by simp [hρ])
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hT : ‖∑ i ∈ T, g i‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h1 := (hs.2 (g a) (∑ i ∈ T, g i) (hg a (Finset.mem_insert_self a T)) hT).2.1
    have e : s (g a + ∑ i ∈ T, g i) - (s (g a) + ∑ i ∈ T, s (g i)) =
        (s (g a + ∑ i ∈ T, g i) - s (g a) - s (∑ i ∈ T, g i)) + (s (∑ i ∈ T, g i) - ∑ i ∈ T, s (g i)) := by ring
    rw [e]
    exact norm_add_le_of_norm_le_ultrametric h1 (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
end MQ

section MQ2
variable {r : ℕ} {O S₀ S₁ K K' : Type} [NormedCommRing O] [NormedField S₀] [IsUltrametricDist S₀] [NormedField S₁]
  [IsUltrametricDist S₁] [NormedCommRing K] [NormedCommRing K'] {D : PolarGapData r O} (C : PolarGapLaurentChart D S₀ K) (C' : PolarGapLaurentChart D S₁ K')
  {s : S₀ → S₁} {ρ : ℝ}

theorem hasApproxImageCoeffs_mul (hs : IsApproximateHom s ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {δ : ℝ} (hρδ : ρ ≤ δ) {u v : K} {u' v' : K'} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu' : ‖u'‖ ≤ 1) (h1 : HasApproxImageCoeffs C C' s δ u u') (h2 : HasApproxImageCoeffs C C' s δ v v') :
    HasApproxImageCoeffs C C' s δ (u * v) (u' * v') := by
  intro j n
  have b : ∀ x : K, ‖x‖ ≤ 1 → ∀ j i, ‖C.co x j i‖ ≤ 1 := fun x hx => (C.nr x 1 zero_le_one).1 hx
  have b' : ∀ x : K', ‖x‖ ≤ 1 → ∀ j i, ‖C'.co x j i‖ ≤ 1 := fun x hx => (C'.nr x 1 zero_le_one).1 hx
  have hm := C.mu u v j n
  have hm' := C'.mu u' v' j n
  have hAn : ‖C.co (u * v) j n‖ ≤ 1 := b _ ((norm_mul_le _ _).trans (mul_le_one₀ hu (norm_nonneg _) hv)) j n
  obtain ⟨T, hT1, hT2⟩ : ∃ T : Finset ℤ, ‖C.co (u * v) j n - ∑ i ∈ T, C.co u j i * C.co v j (n - i)‖ ≤ ρ ∧
      ‖C'.co (u' * v') j n - ∑ i ∈ T, C'.co u' j i * C'.co v' j (n - i)‖ ≤ ρ := by
    have hm1 : Tendsto (fun T : Finset ℤ => ∑ i ∈ T, C.co u j i * C.co v j (n - i)) atTop (nhds (C.co (u * v) j n)) := hm
    have hm2 : Tendsto (fun T : Finset ℤ => ∑ i ∈ T, C'.co u' j i * C'.co v' j (n - i)) atTop (nhds (C'.co (u' * v') j n)) := hm'
    have e1 : ∀ᶠ T in atTop, ‖C.co (u * v) j n - ∑ i ∈ T, C.co u j i * C.co v j (n - i)‖ ≤ ρ := by
      have h3 := ((tendsto_const_nhds (x := C.co (u * v) j n)).sub hm1).norm
      rw [sub_self, norm_zero] at h3
      exact h3.eventually (ge_mem_nhds hρ0)
    have e2 : ∀ᶠ T in atTop, ‖C'.co (u' * v') j n - ∑ i ∈ T, C'.co u' j i * C'.co v' j (n - i)‖ ≤ ρ := by
      have h3 := ((tendsto_const_nhds (x := C'.co (u' * v') j n)).sub hm2).norm
      rw [sub_self, norm_zero] at h3
      exact h3.eventually (ge_mem_nhds hρ0)
    exact (e1.and e2).exists
  have hg : ∀ i, ‖C.co u j i * C.co v j (n - i)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (b u hu j i) (norm_nonneg _) (b v hv j _)
  have hSum : ‖∑ i ∈ T, C.co u j i * C.co v j (n - i)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hg i
  have t1 : ‖∑ i ∈ T, C'.co u' j i * C'.co v' j (n - i) - ∑ i ∈ T, s (C.co u j i * C.co v j (n - i))‖ ≤ δ := by
    rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hρ0.le.trans hρδ) fun i _ => ?_
    have e : C'.co u' j i * C'.co v' j (n - i) - s (C.co u j i * C.co v j (n - i)) =
        C'.co u' j i * (C'.co v' j (n - i) - s (C.co v j (n - i))) + ((C'.co u' j i - s (C.co u j i)) * s (C.co v j (n - i)) +
          -(s (C.co u j i * C.co v j (n - i)) - s (C.co u j i) * s (C.co v j (n - i)))) := by ring
    rw [e]
    refine norm_add_le_of_norm_le_ultrametric ?_ (norm_add_le_of_norm_le_ultrametric ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b' u' hu' j i)).trans (h2 j (n - i))
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (approximateHom_norm_le_one hs hρ1 (b v hv j _))).trans (h1 j i)
    · rw [norm_neg]; exact ((hs.2 _ _ (b u hu j i) (b v hv j _)).2.2).trans hρδ
  have t2 : ‖∑ i ∈ T, s (C.co u j i * C.co v j (n - i)) - s (∑ i ∈ T, C.co u j i * C.co v j (n - i))‖ ≤ ρ := by
    rw [norm_sub_rev]; exact norm_approximateHom_sum_sub_sum_le hs T _ (fun i _ => hg i) hρ0.le
  have t3 : ‖s (∑ i ∈ T, C.co u j i * C.co v j (n - i)) - s (C.co (u * v) j n)‖ ≤ ρ := by
    have hd : ‖∑ i ∈ T, C.co u j i * C.co v j (n - i) - C.co (u * v) j n‖ ≤ ρ := by rw [norm_sub_rev]; exact hT1
    exact (approximateHom_norm_sub_le_max hs hAn (hd.trans hρ1)).trans (max_le hd le_rfl)
  have e : C'.co (u' * v') j n - s (C.co (u * v) j n) =
      (C'.co (u' * v') j n - ∑ i ∈ T, C'.co u' j i * C'.co v' j (n - i)) +
      ((∑ i ∈ T, C'.co u' j i * C'.co v' j (n - i) - ∑ i ∈ T, s (C.co u j i * C.co v j (n - i))) +
      ((∑ i ∈ T, s (C.co u j i * C.co v j (n - i)) - s (∑ i ∈ T, C.co u j i * C.co v j (n - i))) +
      (s (∑ i ∈ T, C.co u j i * C.co v j (n - i)) - s (C.co (u * v) j n)))) := by ring
  rw [e]
  exact norm_add_le_of_norm_le_ultrametric (hT2.trans hρδ) (norm_add_le_of_norm_le_ultrametric t1 (norm_add_le_of_norm_le_ultrametric (t2.trans hρδ) (t3.trans hρδ)))
end MQ2

section MQ3
variable {r : ℕ} {O S₀ S₁ K K' : Type} [NormedCommRing O] [NormedField S₀] [IsUltrametricDist S₀] [NormedField S₁]
  [IsUltrametricDist S₁] [NormedCommRing K] [NormedCommRing K'] {D : PolarGapData r O} (C : PolarGapLaurentChart D S₀ K) (C' : PolarGapLaurentChart D S₁ K')
  {s : S₀ → S₁} {ρ : ℝ}

theorem norm_approximateHom_zero_le (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) : ‖s 0‖ ≤ ρ :=
  ((hs.2 0 0 (by simp) (by simp)).1).trans (by simp [hρ0])

theorem hasApproxImageCoeffs_one (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) {δ : ℝ} (hρδ : ρ ≤ δ) : HasApproxImageCoeffs C C' s δ 1 1 := by
  intro j i
  rw [laurent_coeff_one₃ C'.toLr, laurent_coeff_one₃ C.toLr]
  split_ifs
  · rw [norm_sub_rev]; exact hs.1.trans hρδ
  · rw [zero_sub, norm_neg]; exact (norm_approximateHom_zero_le hs hρ0).trans hρδ

theorem hasApproxImageCoeffs_const (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) {δ : ℝ} (hρδ : ρ ≤ δ) {a : S₀} {a' : S₁} (h : ‖a' - s a‖ ≤ δ) :
    HasApproxImageCoeffs C C' s δ (C.c a) (C'.c a') := by
  intro j i
  rw [C.cs, C'.cs]
  split_ifs
  · exact h
  · rw [zero_sub, norm_neg]; exact (norm_approximateHom_zero_le hs hρ0).trans hρδ

theorem hasApproxImageCoeffs_add (hs : IsApproximateHom s ρ) {δ : ℝ} (hρδ : ρ ≤ δ) {u v : K} {u' v' : K'} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h1 : HasApproxImageCoeffs C C' s δ u u') (h2 : HasApproxImageCoeffs C C' s δ v v') : HasApproxImageCoeffs C C' s δ (u + v) (u' + v') := by
  intro j i
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  have hb := (C.nr u 1 zero_le_one).1 hu j i
  have hb2 := (C.nr v 1 zero_le_one).1 hv j i
  have e : C'.co u' j i + C'.co v' j i - s (C.co u j i + C.co v j i) = (C'.co u' j i - s (C.co u j i)) +
      ((C'.co v' j i - s (C.co v j i)) + -(s (C.co u j i + C.co v j i) - s (C.co u j i) - s (C.co v j i))) := by ring
  rw [e]
  exact norm_add_le_of_norm_le_ultrametric (h1 j i) (norm_add_le_of_norm_le_ultrametric (h2 j i) (by rw [norm_neg]; exact ((hs.2 _ _ hb hb2).2.1).trans hρδ))

theorem hasApproxImageCoeffs_sub (hs : IsApproximateHom s ρ) {δ : ℝ} (hρδ : ρ ≤ δ) {u v : K} {u' v' : K'} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h1 : HasApproxImageCoeffs C C' s δ u u') (h2 : HasApproxImageCoeffs C C' s δ v v') : HasApproxImageCoeffs C C' s δ (u - v) (u' - v') := by
  intro j i
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  have hb := (C.nr u 1 zero_le_one).1 hu j i
  have hb2 := (C.nr v 1 zero_le_one).1 hv j i
  have hab : ‖C.co u j i - C.co v j i‖ ≤ 1 := norm_sub_le_of_norm_le_of_norm_le₃ hb hb2
  have h3 := (hs.2 (C.co u j i - C.co v j i) (C.co v j i) hab hb2).2.1
  rw [sub_add_cancel] at h3
  have e : C'.co u' j i - C'.co v' j i - s (C.co u j i - C.co v j i) = (C'.co u' j i - s (C.co u j i)) +
      (-(C'.co v' j i - s (C.co v j i)) + (s (C.co u j i) - s (C.co u j i - C.co v j i) - s (C.co v j i))) := by ring
  rw [e]
  exact norm_add_le_of_norm_le_ultrametric (h1 j i) (norm_add_le_of_norm_le_ultrametric (by rw [norm_neg]; exact h2 j i) (h3.trans hρδ))

theorem exists_hasApproxImageCoeffs (hs : IsApproximateHom s ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {x : K} (hx : ‖x‖ ≤ 1) :
    ∃ x' : K', ‖x'‖ ≤ 1 ∧ HasApproxImageCoeffs C C' s ρ x x' := by
  have hc1 := (C.nr x 1 zero_le_one).1 hx
  have hb : ∀ j i, ‖(if ‖C.co x j i‖ ≤ ρ then 0 else s (C.co x j i))‖ ≤ 1 := fun j i => by
    split_ifs
    · simp
    · exact approximateHom_norm_le_one hs hρ1 (hc1 j i)
  obtain ⟨x', hx'⟩ : ∃ y, C'.co y = fun j i => if ‖C.co x j i‖ ≤ ρ then 0 else s (C.co x j i) := by
    refine (C'.rg _).2 ⟨⟨1, hb⟩, fun j => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    have ht := ((C.rg (C.co x)).1 ⟨_, rfl⟩).2 j
    have h3 := ht.norm
    rw [norm_zero] at h3
    exact (h3.eventually (ge_mem_nhds hρ0)).mono fun i hi => by simp only; rw [if_pos hi]
  refine ⟨x', (C'.nr _ 1 zero_le_one).2 fun j i => by rw [hx']; exact hb j i, fun j i => ?_⟩
  rw [hx']
  simp only
  split_ifs with h
  · rw [zero_sub, norm_neg]; exact ((hs.2 _ 0 (hc1 j i) (by simp)).1).trans (max_le h le_rfl)
  · rw [sub_self, norm_zero]; exact hρ0.le
end MQ3

end PadicSections.G.LocalCurveModels
