import Gln.AnabelianGeometry.TeichmullerForms.Prym.Projector
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CoverBasic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SeriesBasic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open Moduli Series Polynomial Module

variable {G : Type} [Group G] [Fintype G] {Λ : Subgroup G} {n g : ℕ} {A : Type} [CommRing A]
  {W : Cover G n A} {Δ : A[X]} {a : G → ℤ} {u : Series G n A}

theorem smul_mem_differentials (γ : G) (h : u ∈ W.differentials 1) : γ • u ∈ W.differentials 1 := by
  rw [Cover.differentials, pow_one] at h ⊢
  refine ⟨fun w hw => ?_, fun i j hj => ?_⟩
  · rw [← residue_group_smul γ⁻¹, smul_mul', inv_smul_smul]
    exact h.1 _ (W.smul_mem _ _ hw)
  · rw [Series.coeff_smul]
    exact h.2 _ j hj

def groupSum (a : G → ℤ) : Series G n A →ₗ[A] Series G n A := ∑ γ, a γ • DistribSMul.toLinearMap A _ γ

theorem groupSum_apply (a : G → ℤ) (u : Series G n A) : groupSum a u = ∑ γ, a γ • γ • u := by
  simp only [groupSum, LinearMap.sum_apply, LinearMap.smul_apply, DistribSMul.toLinearMap_apply]

theorem map_groupSum (t : A →+* ℂ) : Series.map t (groupSum a u) = groupSum a (Series.map t u) := by
  simp only [groupSum_apply, map_sum, map_zsmul, map_group_smul]

variable [Algebra ℚ A]

theorem groupSum_mem (ha : IsProjector Λ a) (h : u ∈ W.differentials 1) :
    groupSum a u ∈ prymDifferentials Λ W := by
  rw [groupSum_apply]
  exact ⟨Submodule.sum_mem _ fun γ _ => zsmul_mem (smul_mem_differentials γ h) _, ha.sum_mem A u⟩

theorem groupSum_eq (ha : IsProjector Λ a) (h : u ∈ prymDifferentials Λ W) :
    groupSum a u = (Nat.card G : A) • u := by
  rw [groupSum_apply, (ha.mem_iff A _ u).1 h.2, Nat.cast_smul_eq_nsmul]

theorem map_mem_differentials (hW : W.IsStable g Δ) (t : A →+* ℂ) (h : u ∈ W.differentials 1) :
    Series.map t u ∈ (W.map t).differentials 1 :=
  (hW.differentials_one t).2.2.eq_span ▸ Submodule.subset_span ⟨u, h, rfl⟩

theorem map_mem_prymDifferentials (hW : W.IsStable g Δ) (t : A →+* ℂ) (h : u ∈ prymDifferentials Λ W) :
    Series.map t u ∈ prymDifferentials Λ (W.map t) :=
  ⟨map_mem_differentials hW t h.1, (mem_prymPart Λ).2 fun γ hγ => by
    simpa only [map_sum, map_group_smul, map_zero] using congrArg (Series.map t) ((mem_prymPart Λ).1 h.2 γ hγ)⟩

theorem span_map_prymDifferentials (hW : W.IsStable g Δ) (ha : IsProjector Λ a) (t : A →+* ℂ) :
    .span ℂ (Series.map t '' prymDifferentials Λ W) = prymDifferentials Λ (W.map t) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact map_mem_prymDifferentials hW t hu
  have : (W.map t).differentials 1 ≤
      (Submodule.span ℂ (Series.map t '' prymDifferentials Λ W)).comap (groupSum a) := by
    rw [(hW.differentials_one t).2.2.eq_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.subset_span ⟨_, groupSum_mem ha hu, map_groupSum t⟩
  have := this hv.1
  rwa [Submodule.mem_comap, groupSum_eq ha hv, Submodule.smul_mem_iff _ (by simp)] at this

theorem finite_differentials {W : Cover G n ℂ} {Δ : ℂ[X]} (hW : W.IsStable g Δ) :
    FiniteDimensional ℂ (W.differentials 1) := (hW.differentials_one (.id ℂ)).1

theorem finite_prymDifferentials {W : Cover G n ℂ} {Δ : ℂ[X]} (hW : W.IsStable g Δ) :
    FiniteDimensional ℂ (prymDifferentials Λ W) :=
  have := finite_differentials hW
  Submodule.finiteDimensional_of_le inf_le_left

theorem exists_eq_finrank (hW : W.IsStable g Δ) (ha : IsProjector Λ a) :
    ∃ r : A, ∀ t : A →+* ℂ, t r = Nat.card G * finrank ℂ (prymDifferentials Λ (W.map t)) := by
  classical
  obtain ⟨h₁, h₂, -⟩ := hW.differentials_one (.id A)
  obtain ⟨k, f, l, -, -, hl⟩ := Module.Finite.exists_comp_eq_id_of_projective A (W.differentials 1)
  let m (i : Fin k) := f fun j => if i = j then 1 else 0
  have hm (u : W.differentials 1) : ∑ i, l u i • m i = u :=
    (f.pi_apply_eq_sum_univ _).symm.trans (LinearMap.congr_fun hl u)
  refine ⟨∑ i, l ⟨_, (groupSum_mem ha (m i).2).1⟩ i, fun t => ?_⟩
  have := finite_prymDifferentials (Λ := Λ) (hW.map t)
  have (i : Fin k) : ∃ l' : Series G n ℂ →ₗ[ℂ] ℂ, ∀ u : W.differentials 1, l' (Series.map t u.1) = t (l u i) := by
    obtain ⟨l₁, h⟩ := (hW.differentials_one t).2.2.exists_extension
      (t.toSemilinearMap.comp (LinearMap.proj i ∘ₗ l))
    obtain ⟨l', rfl⟩ := l₁.exists_extend
    exact ⟨l', fun u => h u (map_mem_differentials hW t u.2)⟩
  choose l' hl' using this
  have key (v) (hv : v ∈ (W.map t).differentials 1) :
      (∑ i, (l' i).smulRight (Series.map t (m i).1)) v = LinearMap.id (R := ℂ) v := by
    rw [(hW.differentials_one t).2.2.eq_span] at hv
    refine LinearMap.eqOn_span ?_ hv
    rintro _ ⟨u, hu, rfl⟩
    have := congrArg (fun u : W.differentials 1 => Series.map t u.1) (hm ⟨u, hu⟩)
    simpa [map_const_smul, ← hl'] using this
  let P := prymDifferentials Λ (W.map t)
  have : ∑ i, (l' i ∘ₗ P.subtype).smulRight (⟨_, map_mem_prymDifferentials hW t (groupSum_mem ha (m i).2)⟩ : P) =
      (Nat.card G : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simpa [map_groupSum, groupSum_eq ha v.2] using congrArg (groupSum a) (key v v.2.1)
  have := congrArg (LinearMap.trace ℂ P) this
  simpa [← hl'] using this

end MainClauses.AnabelianReciprocity.Forms.Prym.Families
