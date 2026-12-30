import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.IndependenceBaseChange
noncomputable section
open Classical Module
namespace PadicSections.G.LocalCurveModels

theorem seriesMapBaseChange_indep {κ F B L : Type} [Field κ] [Field F] [Field B] [Field L] [Algebra κ F] [Algebra κ B] [Algebra B L] [Algebra F L]
    (hlin : ∀ s : Finset F, LinearIndependent κ (fun x : s => (x : F)) → LinearIndependent B (fun x : s => algebraMap F L x))
    {ι : Type} {v : ι → F} (hv : LinearIndependent κ v) : LinearIndependent B (fun i => algebraMap F L (v i)) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro t
  let T : Finset F := t.image v
  have hT : LinearIndependent κ (fun x : T => (x : F)) := by
    have hsub : (T : Set F) ⊆ Set.range v := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, rfl⟩
    exact (hv.linearIndepOn_id.mono hsub).linearIndependent
  have hTB := hlin T hT
  let φ : t → T := fun i => ⟨v i.1, Finset.mem_image_of_mem v i.2⟩
  have hφ : Function.Injective φ := fun i i' h => Subtype.ext (hv.injective (congrArg Subtype.val h))
  exact hTB.comp φ hφ

theorem seriesMapBaseChange_map_smul {κ B : Type} [Field κ] [Field B] [Algebra κ B] (c : κ) (p : PowerSeries κ) :
    PowerSeries.map (algebraMap κ B) (c • p) = algebraMap κ B c • PowerSeries.map (algebraMap κ B) p := by
  ext n
  simp [map_mul, Algebra.smul_def]

theorem series_map_base_change_holds : SeriesMapBaseChange := by
  intro κ F B L _ _ _ _ _ _ _ _ hc hlin O σ hσ
  let e := Basis.ofVectorSpace κ O
  let v : Basis.ofVectorSpaceIndex κ O → L := fun i => algebraMap F L (e i : F)
  have hsm : ∀ (c : κ) (x : F), algebraMap F L (c • x) = algebraMap κ B c • algebraMap F L x := by
    intro c x; rw [Algebra.smul_def, map_mul, hc, Algebra.smul_def]
  have hev : LinearIndependent κ (fun i => (e i : F)) :=
    e.linearIndependent.map' O.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hv : LinearIndependent B v := seriesMapBaseChange_indep hlin hev
  have hexp : ∀ y : O, algebraMap F L (y : F) = ∑ i ∈ (e.repr y).support, algebraMap κ B (e.repr y i) • v i := by
    intro y
    conv_lhs => rw [← e.linearCombination_repr y]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [show (((∑ i ∈ (e.repr y).support, e.repr y i • e i : O)) : F) = ∑ i ∈ (e.repr y).support, e.repr y i • (e i : F) by
      simp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hsm _ _
  have hspan : Submodule.span B (Set.range v) = Submodule.span B (algebraMap F L '' (O : Set F)) := by
    apply le_antisymm
    · apply Submodule.span_mono; rintro _ ⟨i, rfl⟩; exact ⟨_, (e i).2, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩
      rw [show y = ((⟨y, hy⟩ : O) : F) from rfl, hexp]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let Ψ : (Basis.ofVectorSpaceIndex κ O →₀ B) →ₗ[B] PowerSeries B :=
    Finsupp.linearCombination B (fun i => PowerSeries.map (algebraMap κ B) (σ (e i)))
  let sL : Submodule.span B (Set.range v) →ₗ[B] PowerSeries B := Ψ ∘ₗ hv.repr
  let s : L → PowerSeries B := fun h => if hh : h ∈ Submodule.span B (Set.range v) then sL ⟨h, hh⟩ else 0
  have hsL : ∀ h (hh : h ∈ Submodule.span B (Set.range v)), s h = sL ⟨h, hh⟩ := fun h hh => dif_pos hh
  have hsv : ∀ i, sL ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ = PowerSeries.map (algebraMap κ B) (σ (e i)) := by
    intro i
    simp only [sL, LinearMap.coe_comp, Function.comp_apply]
    rw [hv.repr_eq_single i _ rfl]
    simp [Ψ]
  have hmapsum : ∀ y : O, s (algebraMap F L (y : F)) = PowerSeries.map (algebraMap κ B) (σ y) := by
    intro y
    have hmem : algebraMap F L (y : F) ∈ Submodule.span B (Set.range v) := hspan ▸ Submodule.subset_span ⟨_, y.2, rfl⟩
    rw [hsL _ hmem]
    have hsub : (⟨algebraMap F L (y : F), hmem⟩ : Submodule.span B (Set.range v)) =
        ∑ i ∈ (e.repr y).support, algebraMap κ B (e.repr y i) • (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span B (Set.range v)) := by
      apply Subtype.ext
      show algebraMap F L (y : F) = _
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact hexp y
    rw [hsub, map_sum]
    simp only [map_smul, hsv]
    conv_rhs => rw [← e.linearCombination_repr y]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, seriesMapBaseChange_map_smul]
  have hs0 : s 0 = 0 := by rw [hsL 0 (Submodule.zero_mem _)]; exact sL.map_zero
  have hadd : ∀ h ∈ Submodule.span B (Set.range v), ∀ h' ∈ Submodule.span B (Set.range v), s (h + h') = s h + s h' := by
    intro h hh h' hh'; rw [hsL _ (Submodule.add_mem _ hh hh'), hsL _ hh, hsL _ hh', ← map_add]; rfl
  have hsmul : ∀ (c : B), ∀ h ∈ Submodule.span B (Set.range v), s (c • h) = c • s h := by
    intro c h hh; rw [hsL _ (Submodule.smul_mem _ c hh), hsL _ hh, ← map_smul]; rfl
  have hvv : ∀ i k, v i * v k = algebraMap F L ((e i * e k : O) : F) := fun i k => by simp [v, map_mul]
  have hsvi : ∀ i, s (v i) = PowerSeries.map (algebraMap κ B) (σ (e i)) := fun i => hmapsum (e i)
  have hcl : ∀ h ∈ Submodule.span B (Set.range v), ∀ h' ∈ Submodule.span B (Set.range v), h * h' ∈ Submodule.span B (Set.range v) := by
    intro h hh h' hh'
    have hle : Submodule.span B (Set.range v) * Submodule.span B (Set.range v) ≤ Submodule.span B (Set.range v) := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      show v i * v k ∈ Submodule.span B (Set.range v)
      rw [hvv, hspan]
      exact Submodule.subset_span ⟨_, (e i * e k).2, rfl⟩
    exact hle (Submodule.mul_mem_mul hh hh')
  have hvmem : ∀ i, v i ∈ Submodule.span B (Set.range v) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hmul1 : ∀ i, ∀ h' ∈ Submodule.span B (Set.range v), s (v i * h') = s (v i) * s h' := by
    intro i h' hh'
    induction hh' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [hvv, hmapsum, hsvi, hsvi, map_mul, map_mul]
    | zero => rw [mul_zero, hs0, mul_zero]
    | add y y' hy hy' ihy ihy' =>
      rw [mul_add, hadd _ (hcl _ (hvmem i) _ hy) _ (hcl _ (hvmem i) _ hy'), ihy, ihy', hadd _ hy _ hy', mul_add]
    | smul c y hy ihy =>
      rw [mul_smul_comm, hsmul _ _ (hcl _ (hvmem i) _ hy), ihy, hsmul _ _ hy, mul_smul_comm]
  have hmul : ∀ h ∈ Submodule.span B (Set.range v), ∀ h' ∈ Submodule.span B (Set.range v), s (h * h') = s h * s h' := by
    intro h hh h' hh'
    induction hh using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hmul1 i h' hh'
    | zero => rw [zero_mul, hs0, zero_mul]
    | add y y' hy hy' ihy ihy' =>
      rw [add_mul, hadd _ (hcl _ hy _ hh') _ (hcl _ hy' _ hh'), ihy, ihy', hadd _ hy _ hy', add_mul]
    | smul c y hy ihy =>
      rw [smul_mul_assoc, hsmul _ _ (hcl _ hy _ hh'), ihy, hsmul _ _ hy, smul_mul_assoc]
  have hli : LinearIndependent B (fun i => PowerSeries.map (algebraMap κ B) (σ (e i))) :=
    linearIndependent_powerSeries_map_algebraMap (e.linearIndependent.map' σ.toLinearMap (LinearMap.ker_eq_bot.2 hσ))
  have hinj : ∀ h ∈ Submodule.span B (Set.range v), s h = 0 → h = 0 := by
    intro h hh h0
    rw [hsL _ hh] at h0
    have h1 : hv.repr ⟨h, hh⟩ = 0 := hli (by simpa [sL, Ψ] using h0)
    have h2 := hv.linearCombination_repr ⟨h, hh⟩
    rw [h1, map_zero] at h2
    exact h2.symm
  refine ⟨s, hmapsum, fun h hh h' hh' => ?_, fun c h hh => ?_, fun h hh => ?_⟩
  · rw [← hspan] at hh hh'; exact ⟨hadd h hh h' hh', hmul h hh h' hh'⟩
  · rw [← hspan] at hh; exact hsmul c h hh
  · rw [← hspan] at hh; exact hinj h hh
end PadicSections.G.LocalCurveModels
