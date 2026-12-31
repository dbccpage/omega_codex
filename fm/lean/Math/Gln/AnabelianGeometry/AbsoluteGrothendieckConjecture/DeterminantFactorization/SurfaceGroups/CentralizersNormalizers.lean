import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.SectionRetraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D]

theorem gr_gi_core (hP : ProP p D) {G : ℕ} {A B : Fin G → (⊤ : Subgroup D)}
    (hS : SurfSys p ⊤ G A B) (i : F →* D) (r : D →* F) (hi : Continuous i) (hr : Continuous r)
    (hri : ∀ z, r (i z) = z) (y : F) (hy : y ≠ 1) :
    (∀ k : ℕ, 0 < k → y ^ k ≠ 1) ∧ ∃ c : F, Subgroup.centralizer {y} = Cyc c ∧
      Subgroup.normalizer (Cyc y : Set F) = Cyc c ∧ ∀ c' : F, y ∈ Cyc c' → Cyc c' ≤ Cyc c := by
  obtain ⟨hTor, hComm, hMax, hNorm, hMeet, -, -⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p
  have hiy : i y ≠ 1 := fun h => hy (by rw [← hri y, h, map_one])
  obtain ⟨d, hyd, hd⟩ := hMax D G A B hP hS (i y) hiy
  have hlarge : ∀ c' : F, y ∈ Cyc c' → Cyc c' ≤ Cyc (r d) := by
    intro c' hc'
    have h1 : i y ∈ Cyc (i c') := grp_map_mem i hi hc'
    have hic' : i c' ≠ 1 := by
      intro h
      rw [h] at h1
      exact hiy (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.eq_one_of_mem_cyc_one₂ h1)
    obtain ⟨d', hcd', hd'⟩ := hMax D G A B hP hS (i c') hic'
    have h2 : i y ∈ Cyc d' := grp_le_of_mem hcd' h1
    have heq : Cyc d = Cyc (1 * d' * 1⁻¹) :=
      hMeet D G A B hP hS d d' 1 (i y) hd hd' hiy hyd (by simpa using h2)
    simp only [one_mul, inv_one, mul_one] at heq
    have h3 : i c' ∈ Cyc d := heq ▸ hcd'
    have h4 := grp_map_mem r hr h3
    rw [hri] at h4
    exact grp_le_of_mem h4
  have hyc : y ∈ Cyc (r d) := by
    have := grp_map_mem r hr hyd
    rwa [hri] at this
  have hcomm : ∀ z ∈ Cyc (r d), ∀ w ∈ Cyc (r d), z * w = w * z :=
    fun z hz w hw => grp_cyc_comm hz hw
  refine ⟨fun k hk hyk => hiy (hTor D G A B hP hS (i y) k hk (by rw [← map_pow, hyk, map_one])),
    r d, ?_, ?_, hlarge⟩
  · apply le_antisymm
    · intro t ht
      rw [Subgroup.mem_centralizer_iff] at ht
      have hty : y * t = t * y := ht y (Set.mem_singleton y)
      have hit : i t * i y = i y * i t := by rw [← map_mul, ← map_mul, hty]
      obtain ⟨e, hte, hye⟩ := hComm D G A B hP hS (i t) (i y) hit
      have h1 := grp_map_mem r hr hte
      have h2 := grp_map_mem r hr hye
      rw [hri] at h1 h2
      exact hlarge (r e) h2 h1
    · intro z hz
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      exact (hcomm z hz h hyc).symm
  · apply le_antisymm
    · intro t ht
      rw [Subgroup.mem_normalizer_iff] at ht
      have h0 : t⁻¹ * y * t ∈ Cyc y := by
        rw [ht]
        simpa [mul_assoc] using grp_self y
      have h1 : i (t⁻¹ * y * t) ∈ Cyc d := grp_le_of_mem hyd (grp_map_mem i hi h0)
      let T := i t
      let φ : D →* D := (MulAut.conj T).toMonoidHom
      have hφ : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
      have h2 : φ (i (t⁻¹ * y * t)) ∈ Cyc (φ d) := grp_map_mem φ hφ h1
      have h3 : φ (i (t⁻¹ * y * t)) = i y := by
        show T * i (t⁻¹ * y * t) * T⁻¹ = i y
        simp only [T, map_mul, map_inv]
        group
      have h4 : φ d = T * d * T⁻¹ := rfl
      rw [h3, h4] at h2
      have heq := hMeet D G A B hP hS d d T (i y) hd hd hiy hyd h2
      have hT : T ∈ Cyc d := hNorm D G A B hP hS d T hd (heq ▸ le_refl _)
      have h5 := grp_map_mem r hr hT
      simp only [T, hri] at h5
      exact h5
    · intro z hz
      rw [Subgroup.mem_normalizer_iff]
      have hle : Cyc y ≤ Cyc (r d) := grp_le_of_mem hyc
      intro h
      constructor
      · intro hh
        have : z * h * z⁻¹ = h := by rw [hcomm z hz h (hle hh)]; group
        rw [this]
        exact hh
      · intro hh
        have hc := hcomm z hz _ (hle hh)
        have : h = z * h * z⁻¹ := by
          calc h = z⁻¹ * (z * h * z⁻¹) * z := by group
            _ = z * h * z⁻¹ := by rw [mul_assoc, ← hc]; group
        rw [this]
        exact hh
end

theorem gr_Gi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p := by
  intro F _ _ _ _ _ _ hSG y hy
  obtain ⟨hP, hsurf | ⟨g, n, α, β, x, hM⟩⟩ := hSG
  · obtain ⟨G, A, B, hS⟩ := hsurf
    exact gr_gi_core p hP hS (MonoidHom.id F) (MonoidHom.id F) continuous_id continuous_id
      (fun _ => rfl) y hy
  · obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ :=
      AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p F g n α β x hP hM
    exact gr_gi_core p hD.1 hD.2.1 i r hD.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2.1 y hy

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
