import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem exists_continuousOn_factor_of_ker_le {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Monoid B]
    [TopologicalSpace B] [T2Space B] (S : Subgroup A) (hS : IsCompact (S : Set A)) (f h : A → B)
    (hf : ContinuousOn f S) (hh : ContinuousOn h S) (hfm : ∀ a ∈ S, ∀ b ∈ S, f (a * b) = f a * f b)
    (hhm : ∀ a ∈ S, ∀ b ∈ S, h (a * b) = h a * h b) (hf1 : f 1 = 1) (hk : ∀ a ∈ S, f a = 1 → h a = 1) :
    ∃ φ : B → B, ContinuousOn φ (f '' S) ∧ ∀ a ∈ S, φ (f a) = h a := by
  have h1 : h 1 = 1 := hk 1 S.one_mem hf1
  have hwd : ∀ a ∈ (S : Set A), ∀ b ∈ (S : Set A), f a = f b → h a = h b := by
    intro a ha b hb hab
    have hbi : b⁻¹ ∈ S := S.inv_mem hb
    have e1 : f b⁻¹ * f b = 1 := by rw [← hfm _ hbi _ hb, inv_mul_cancel, hf1]
    have e2 : h b * h b⁻¹ = 1 := by rw [← hhm _ hb _ hbi, mul_inv_cancel, h1]
    have e3 : f (b⁻¹ * a) = 1 := by rw [hfm _ hbi _ ha, hab, e1]
    have e4 : h b⁻¹ * h a = 1 := by rw [← hhm _ hbi _ ha]; exact hk _ (S.mul_mem hbi ha) e3
    calc h a = (h b * h b⁻¹) * h a := by rw [e2, one_mul]
      _ = h b * (h b⁻¹ * h a) := mul_assoc _ _ _
      _ = h b := by rw [e4, mul_one]
  let φ : B → B := fun y => if hy : ∃ a, a ∈ (S : Set A) ∧ f a = y then h hy.choose else y
  have hφ : ∀ a ∈ (S : Set A), φ (f a) = h a := by
    intro a ha
    have hy : ∃ a', a' ∈ (S : Set A) ∧ f a' = f a := ⟨a, ha, rfl⟩
    simp only [φ, dif_pos hy]
    exact hwd _ hy.choose_spec.1 _ ha hy.choose_spec.2
  refine ⟨φ, ?_, hφ⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, hut⟩ := (continuousOn_iff_isClosed.1 hh) t ht
  have hc : IsCompact (u ∩ (S : Set A)) := hS.inter_left hu
  refine ⟨f '' (u ∩ (S : Set A)), (hc.image_of_continuousOn (hf.mono Set.inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy1, a, ha, rfl⟩
    have hat : a ∈ h ⁻¹' t ∩ (S : Set A) := ⟨by simpa [Set.mem_preimage, hφ a ha] using hy1, ha⟩
    rw [hut] at hat
    exact ⟨⟨a, hat, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨b, hb, rfl⟩, -⟩
    have hbt : b ∈ h ⁻¹' t ∩ (S : Set A) := by rw [hut]; exact hb
    refine ⟨?_, b, hb.2, rfl⟩
    show φ (f b) ∈ t
    rw [hφ b hb.2]; exact hbt.1

end PadicSections.GrothendieckTeichmullerTheory.R
