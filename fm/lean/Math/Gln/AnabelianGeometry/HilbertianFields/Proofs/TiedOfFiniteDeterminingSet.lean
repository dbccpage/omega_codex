import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.tied_of_finite_determining_set : HilbertianFields.TiedOfFiniteDeterminingSet := by
  intro G E _ _ M B hB S horb ⟨b, hbB, x0, hx0, hbx⟩ _ H
  have hL : (⋃ y ∈ (S : Set E), MulAction.orbit G y).Finite := S.finite_toSet.biUnion fun y _ => horb y
  refine ⟨{x0}, hL.toFinset, by simpa using hx0, fun x hx a ha hg => ?_⟩
  have ha' : ∀ y ∈ S, ∀ g : G, a • g • y = g • y := fun y hy g =>
    ha _ (hL.mem_toFinset.2 (Set.mem_biUnion (Finset.mem_coe.2 hy) (MulAction.mem_orbit y g)))
  have key : ∀ y : E, a • b • y = b • y → (a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b) • y = a⁻¹ • y := by
    intro y hy
    rw [inv_inv, mul_smul, mul_smul, mul_smul, hy, inv_smul_smul]
  have hf : a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b ∈ B := B.mul_mem (hB.conj_mem _ (B.inv_mem hbB) a⁻¹) hbB
  have h1 := H _ hf (fun y hy => by
    have h2 := ha' y hy 1
    rw [one_smul] at h2
    rw [key y (ha' y hy b), inv_smul_eq_iff, h2]) x hx
  rw [key x (hg b ⟨x0, by simp, hbx⟩), inv_smul_eq_iff] at h1
  exact h1.symm
