import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F}
  {G : CuspidalGraphOfGroups F k n}

theorem inv_conj_mem_cyc_of_mem_cyc_conj₂ {c f y : F} (h : c ∈ Cyc (f * y * f⁻¹)) : f⁻¹ * c * f ∈ Cyc y := by
  have h1 := conj_mem_cyc_conj_of_mem₂ f⁻¹ h
  rwa [show f⁻¹ * (f * y * f⁻¹) * f⁻¹⁻¹ = y by group, inv_inv] at h1

theorem inv_mul_mul_ne_one_of_ne_one {c f : F} (hc : c ≠ 1) : f⁻¹ * c * f ≠ 1 := fun h0 =>
  hc (by rw [show c = f * (f⁻¹ * c * f) * f⁻¹ by group, h0]; group)

theorem rig_node (hS : G.Str p x) (hR : G.Rig) {v : Fin (G.r + 1)} {c f : F} (hcv : c ∈ G.D v)
    (hc : c ≠ 1) (e : Fin k) (h : c ∈ Cyc (f * G.c e * f⁻¹)) :
    ∃ b : GraphFlag k n, G.vx b = v ∧ ∃ f' ∈ G.D v, c ∈ Cyc (f' * G.y b * f'⁻¹) := by
  have hmem : (f⁻¹)⁻¹ * (f⁻¹ * c * f) * f⁻¹ ∈ G.D v := by
    rwa [show (f⁻¹)⁻¹ * (f⁻¹ * c * f) * f⁻¹ = c by group]
  rcases hR.2.1 e v f⁻¹ (f⁻¹ * c * f) (inv_mul_mul_ne_one_of_ne_one hc) (inv_conj_mem_cyc_of_mem_cyc_conj₂ h) hmem with ⟨hv, hf⟩ | ⟨hv, hf⟩
  · refine ⟨Sum.inl (e, true), hv.symm, f, ?_, h⟩
    simpa using (G.D v).inv_mem hf
  · refine ⟨Sum.inl (e, false), hv.symm, f * G.t e, ?_, ?_⟩
    · have := (G.D v).inv_mem hf
      rwa [show ((G.t e)⁻¹ * f⁻¹)⁻¹ = f * G.t e by group] at this
    · have e1 := cyc_conj_eq_cyc_conj f (as_edge hS e)
      rw [← e1] at h
      rwa [show f * (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) * f⁻¹ =
        f * G.t e * G.y (Sum.inl (e, false)) * (f * G.t e)⁻¹ by group] at h

theorem rig_leg (hR : G.Rig) {v : Fin (G.r + 1)} {c f : F} (hcv : c ∈ G.D v)
    (hc : c ≠ 1) (j : Fin n) (h : c ∈ Cyc (f * G.y (Sum.inr j) * f⁻¹)) :
    ∃ b : GraphFlag k n, G.vx b = v ∧ ∃ f' ∈ G.D v, c ∈ Cyc (f' * G.y b * f'⁻¹) := by
  have hmem : (f⁻¹)⁻¹ * (f⁻¹ * c * f) * f⁻¹ ∈ G.D v := by
    rwa [show (f⁻¹)⁻¹ * (f⁻¹ * c * f) * f⁻¹ = c by group]
  obtain ⟨hv, hf⟩ := hR.2.2.2 j v f⁻¹ (f⁻¹ * c * f) (inv_mul_mul_ne_one_of_ne_one hc) (inv_conj_mem_cyc_of_mem_cyc_conj₂ h) hmem
  refine ⟨Sum.inr j, hv.symm, f, ?_, h⟩
  simpa using (G.D v).inv_mem hf

theorem cusp_D (hS : G.Str p x) {v : Fin (G.r + 1)} {b : GraphFlag k n} (hb : G.vx b = v) {c f : F}
    (hf : f ∈ G.D v) (h : c ∈ Cyc (f * G.y b * f⁻¹)) :
    ∃ j : Fin (G.nv v), ∃ t ∈ G.D v, c ∈ Cyc (t * (G.z v j : F) * t⁻¹) := by
  obtain ⟨-, -, hz⟩ := hS.1 v
  obtain ⟨d, hd, e1⟩ := hz ((G.ev v).symm ⟨b, hb⟩)
  simp only [Equiv.apply_symm_apply] at e1
  refine ⟨(G.ev v).symm ⟨b, hb⟩, f * d⁻¹, (G.D v).mul_mem hf ((G.D v).inv_mem hd), ?_⟩
  have e2 := cyc_conj_eq_cyc_conj (f * d⁻¹) e1
  rw [show f * d⁻¹ * (d * G.y b * d⁻¹) * (f * d⁻¹)⁻¹ = f * G.y b * f⁻¹ by group] at e2
  rwa [e2]
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
