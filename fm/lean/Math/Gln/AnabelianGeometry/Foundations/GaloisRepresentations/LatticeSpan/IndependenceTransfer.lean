import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem linearIndependence_image_of_ker_eq_on_span {l : ℕ} [Fact l.Prime] {H H' : Type} [AddCommGroup H] [Module ℚ_[l] H] [AddCommGroup H']
    [Module ℚ_[l] H'] (L : AddSubgroup H) (f : H →ₗ[ℚ_[l]] H') (g : H →ₗ[ℚ_[l]] H) (hId : PreservesLinearIndependence l L)
    (hg : ∀ j ∈ L, g j ∈ L) (hfg : ∀ j ∈ Submodule.span ℚ_[l] (L : Set H), f j = 0 ↔ g j = 0) :
    PreservesLinearIndependence l (AddSubgroup.closure {x | ∃ j ∈ L, x = f j}) := by
  have hcl : ∀ z ∈ AddSubgroup.closure {x | ∃ j ∈ L, x = f j}, ∃ y ∈ L, z = f y := by
    intro z hz
    have hle : AddSubgroup.closure {x | ∃ j ∈ L, x = f j} ≤ L.map f.toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro w ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hle hz
    exact ⟨y, hy, hyz.symm⟩
  intro n x hxL hxli
  choose y hy hxy using fun i => hcl (x i) (hxL i)
  have hsum : ∀ c : Fin n → ℤ, ∑ i, c i • y i ∈ L := fun c =>
    AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hy i) _
  have hspan : ∀ c : Fin n → ℚ_[l], ∑ i, c i • y i ∈ Submodule.span ℚ_[l] (L : Set H) := fun c =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hy i))
  have hwZ : LinearIndependent ℤ fun i => g (y i) := by
    rw [Fintype.linearIndependent_iff] at hxli ⊢
    intro c hc
    have h1 : g (∑ i, c i • y i) = 0 := by
      rw [map_sum]; simpa [map_zsmul] using hc
    have h2 : f (∑ i, ((c i : ℤ) : ℚ_[l]) • y i) = 0 := by
      have e : (∑ i, ((c i : ℤ) : ℚ_[l]) • y i) = ∑ i, c i • y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Int.cast_smul_eq_zsmul ℚ_[l] (c i) (y i)
      rw [e]
      refine (hfg _ ?_).2 h1
      rw [← e]; exact hspan _
    refine hxli c ?_
    have e2 : ∑ i, c i • x i = f (∑ i, ((c i : ℤ) : ℚ_[l]) • y i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hxy i, Int.cast_smul_eq_zsmul]
    rw [e2, h2]
  have hwQ := hId n (fun i => g (y i)) (fun i => hg _ (hy i)) hwZ
  rw [Fintype.linearIndependent_iff] at hwQ ⊢
  intro c hc
  have h1 : f (∑ i, c i • y i) = 0 := by
    rw [map_sum]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hxy i]
  have h2 := (hfg _ (hspan c)).1 h1
  refine hwQ c ?_
  rw [← h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

end PadicSections.G.LocalCurveModels
