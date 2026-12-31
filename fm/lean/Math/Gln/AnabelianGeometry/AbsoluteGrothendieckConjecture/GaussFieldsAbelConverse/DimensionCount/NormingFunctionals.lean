import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

open AbsoluteGrothendieck.GaussFieldAbelConverse

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem exists_orthonormal_family_of_norming_functionals (CC : Type) [NormedField CC] [IsUltrametricDist CC] (C : Subfield CC) :
    ∀ (n : ℕ) (V : Submodule C CC), FiniteDimensional C V → Module.finrank C V = n →
    (∀ z : V, ∃ l : V →ₗ[C] C, (∀ w : V, ‖((l w : C) : CC)‖ ≤ ‖(w : CC)‖) ∧
      ‖((l z : C) : CC)‖ = ‖(z : CC)‖) →
    ∃ b : Fin n → CC, (∀ i, b i ∈ V ∧ ‖b i‖ = 1) ∧
      ∀ (a : Fin n → C) (i : Fin n), ‖(a i : CC)‖ ≤ ‖∑ j, (a j : CC) * b j‖ := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _
    exact ⟨Fin.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ n ih =>
    intro V hfd hn hyp
    obtain ⟨z, hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := C) (M := V)).mp (by omega)
    obtain ⟨l, hl1, hl2⟩ := hyp z
    have hzc : (z : CC) ≠ 0 := fun h => hz (Subtype.ext h)
    have hlz : l z ≠ 0 := by
      intro h
      rw [h] at hl2
      simp at hl2
      exact hzc (norm_eq_zero.mp hl2.symm)
    set z' : V := (l z)⁻¹ • z with hz'
    have hlz' : l z' = 1 := by
      rw [hz', map_smul, smul_eq_mul, inv_mul_cancel₀ hlz]
    have hz'c : (z' : CC) = ((l z)⁻¹ : C) * (z : CC) := rfl
    have hnz' : ‖(z' : CC)‖ = 1 := by
      rw [hz'c, norm_mul, ← hl2, Subfield.coe_inv, norm_inv]
      exact inv_mul_cancel₀ (by simpa using (norm_pos_iff.mpr hzc).ne' ∘ (hl2 ▸ ·))
    set W : Submodule C CC := (LinearMap.ker l).map V.subtype with hW
    have hWV : W ≤ V := by
      rintro x ⟨y, -, rfl⟩
      exact y.2
    have hsurj : LinearMap.range l = ⊤ := by
      refine eq_top_iff.mpr fun c _ => ⟨c • z', ?_⟩
      rw [map_smul, hlz', smul_eq_mul, mul_one]
    have hker : Module.finrank C (LinearMap.ker l) = n := by
      have h := LinearMap.finrank_range_add_finrank_ker l
      rw [hsurj, finrank_top, Module.finrank_self] at h
      omega
    have hWn : Module.finrank C W = n := by
      rw [← hker]
      exact (Submodule.equivMapOfInjective V.subtype Subtype.val_injective
        (LinearMap.ker l)).finrank_eq.symm
    have hWfd : FiniteDimensional C W := Module.Finite.map (LinearMap.ker l) V.subtype
    have hypW : ∀ z1 : W, ∃ l1 : W →ₗ[C] C, (∀ w : W, ‖((l1 w : C) : CC)‖ ≤ ‖(w : CC)‖) ∧
        ‖((l1 z1 : C) : CC)‖ = ‖(z1 : CC)‖ := by
      intro z1
      obtain ⟨l0, h01, h02⟩ := hyp ⟨z1, hWV z1.2⟩
      exact ⟨l0.comp (Submodule.inclusion hWV), fun w => h01 _, h02⟩
    obtain ⟨b', hb'1, hb'2⟩ := ih W hWfd hWn hypW
    refine ⟨Fin.cons (z' : CC) b', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨z'.2, hnz'⟩
      · simp only [Fin.cons_succ]
        exact ⟨hWV (hb'1 j).1, (hb'1 j).2⟩
    · intro a i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      set w : CC := ∑ j : Fin n, (a j.succ : CC) * b' j with hw
      have hwW : w ∈ W := by
        refine Submodule.sum_mem _ fun j _ => ?_
        have := W.smul_mem (a j.succ) (hb'1 j).1
        rwa [Subfield.smul_def, smul_eq_mul] at this
      obtain ⟨v, hv, hvw⟩ := Submodule.mem_map.mp hwW
      have hlv : l v = 0 := hv
      have hxc : ((a 0 • z' + v : V) : CC) = (a 0 : CC) * z' + w := by
        rw [Submodule.coe_add, Submodule.coe_smul, Subfield.smul_def, smul_eq_mul]
        rw [Submodule.subtype_apply] at hvw
        rw [hvw]
      have hlx : l (a 0 • z' + v) = a 0 := by
        rw [map_add, map_smul, hlz', hlv, smul_eq_mul, mul_one, add_zero]
      have h0 : ‖(a 0 : CC)‖ ≤ ‖(a 0 : CC) * z' + w‖ := by
        have := hl1 (a 0 • z' + v)
        rwa [hxc, hlx] at this
      have hw' : ‖w‖ ≤ ‖(a 0 : CC) * z' + w‖ := by
        have h := IsUltrametricDist.norm_add_le_max ((a 0 : CC) * z' + w) (-((a 0 : CC) * z'))
        rw [← sub_eq_add_neg, add_sub_cancel_left, norm_neg, norm_mul, hnz', mul_one] at h
        exact h.trans (max_le le_rfl h0)
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · exact (hb'2 (fun j => a j.succ) j).trans hw'

theorem orthonormalBasisOfNormingFunctionals_holds : OrthonormalBasisOfNormingFunctionals := by
  intro CC _ _ C V hfd hyp
  exact exists_orthonormal_family_of_norming_functionals CC C _ V hfd rfl hyp

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
