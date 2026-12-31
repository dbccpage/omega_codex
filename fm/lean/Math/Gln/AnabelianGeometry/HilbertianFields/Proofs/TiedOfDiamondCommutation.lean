import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.tiedOfDiamondCommutation_of_finiteDeterminingSet (hF : HilbertianFields.TiedOfFiniteDeterminingSet) : HilbertianFields.TiedOfDiamondCommutation := by
  intro G E _ _ M B hB c horb hmv ⟨y0, hy0, hc⟩ H
  classical
  by_cases hb : ∃ b ∈ B, (∃ x ∈ M, b • x ≠ x) ∧ ∃ z ∈ M, b • z ≠ c • z
  · obtain ⟨b, hbB, ⟨x0, hx0, hbx⟩, z, hz, hbz⟩ := hb
    have hL : (MulAction.orbit G y0 ∪ MulAction.orbit G z).Finite := (horb y0).union (horb z)
    have hinv : ∀ g : G, ∀ y ∈ MulAction.orbit G y0 ∪ MulAction.orbit G z,
        g • y ∈ MulAction.orbit G y0 ∪ MulAction.orbit G z := by
      rintro g y (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact Or.inl ⟨g * u, mul_smul g u y0⟩
      · exact Or.inr ⟨g * u, mul_smul g u z⟩
    refine ⟨{x0, y0, z}, hL.toFinset, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · intro x hx a ha hg
      have ha' : ∀ y ∈ MulAction.orbit G y0 ∪ MulAction.orbit G z, a • y = y :=
        fun y hy => ha y (hL.mem_toFinset.2 hy)
      have hfB : a * b * a⁻¹ * b⁻¹ ∈ B := B.mul_mem (hB.conj_mem b hbB a) (B.inv_mem hbB)
      have key : ∀ y : E, a • b⁻¹ • y = b⁻¹ • y → (a * b * a⁻¹ * b⁻¹) • y = a • y := by
        intro y hy
        have h1 : a⁻¹ • b⁻¹ • y = b⁻¹ • y := inv_smul_eq_iff.2 hy.symm
        rw [mul_smul, mul_smul, mul_smul, h1, smul_inv_smul]
      obtain ⟨w, hw, e⟩ := H _ hL hinv x hx _ hfB fun y hy => by
        rw [key y (ha' _ (hinv _ y hy)), ha' y hy]
      have hwy : w • y0 = y0 := hw y0 (Or.inl (MulAction.mem_orbit_self y0))
      have hwz : w • z = z := hw z (Or.inr (MulAction.mem_orbit_self z))
      have h1 : a • b⁻¹ • x = b⁻¹ • x := hg b⁻¹ ⟨x0, by simp, fun h => hbx (inv_smul_eq_iff.1 h).symm⟩
      have h2 := hg (b⁻¹ * (c * w)) ⟨z, by simp, fun h => hbz (by
        rw [mul_smul, mul_smul, hwz, inv_smul_eq_iff] at h; exact h.symm)⟩
      have h3 := hg (c * w) ⟨y0, by simp, by rw [mul_smul, hwy]; exact hc⟩
      rw [mul_smul] at h2
      rw [mul_smul _ (c * w), mul_smul (c * w), key _ h2, key _ h1, h3] at e
      exact (MulAction.injective (c * w) e).symm
  · refine hF G E M B {y0} horb hmv (by simpa using hy0) fun b hbB hfix x hx => ?_
    by_contra hne
    exact hb ⟨b, hbB, ⟨x, hx, hne⟩, y0, hy0, by rw [hfix y0 (by simp)]; exact fun h => hc h.symm⟩
