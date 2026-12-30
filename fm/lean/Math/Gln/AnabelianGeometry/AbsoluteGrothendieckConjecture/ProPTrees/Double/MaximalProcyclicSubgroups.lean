import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph

namespace AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem maximalProcyclicMalnormal_holds₂ : MaximalProcyclicMalnormalOfType p := by
  intro F _ _ _ _ _ _ g n α β x hP hM
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  have hPD : ProP p D := hD.1
  have hSD := hD.2.1
  have hi : Continuous i := hD.2.2.1
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  obtain ⟨hTors, -, hMax, -, hMeet, hSelf, -⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p
  have hinj : Function.Injective i := fun a b h => by rw [← hri a, ← hri b, h]
  have hi1 : ∀ d, d ≠ 1 → i d ≠ 1 := fun d hd h => hd (hinj (h.trans (map_one i).symm))
  refine ⟨fun d hd => ?_, fun c s d hc hd hdc hsd => ?_, fun c => ?_⟩
  · obtain ⟨c', hdc, hc'⟩ := hMax D _ A B hPD hSD (i d) (hi1 d hd)
    have hdr : d ∈ Cyc (r c') := by
      have := grp_map_mem r hr hdc
      rwa [hri] at this
    refine ⟨r c', ⟨fun h => hd ?_, fun y hy => ?_⟩, hdr⟩
    · rw [h] at hdr
      have hb : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
      exact Subgroup.mem_bot.1 (hb hdr)
    · have hy1 : y ≠ 1 := by
        rintro rfl
        have hb : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
        exact hd (Subgroup.mem_bot.1 (hb (hy hdr)))
      obtain ⟨c'', hyc, hc''⟩ := hMax D _ A B hPD hSD (i y) (hi1 y hy1)
      have h1 : i d ∈ Cyc c'' := grp_le_of_mem hyc (grp_map_mem i hi (hy hdr))
      have h2 := hMeet D _ A B hPD hSD c' c'' 1 (i d) hc' hc'' (hi1 d hd) hdc (by simpa using h1)
      rw [one_mul, inv_one, mul_one] at h2
      rw [← h2] at hyc
      have := grp_map_mem r hr hyc
      rw [hri] at this
      exact grp_le_of_mem this
  · have hmax : MaxCyc (i c) := grp_max p hPD ⟨_, A, B, hSD⟩ i r hi hr hri hc
    by_contra hsn
    have his : i s ∉ Cyc (i c) := fun h => hsn (by
      have := grp_map_mem r hr h
      rwa [hri, hri] at this)
    have hbot := hSelf D _ A B hPD hSD _ _ hmax his
    have hmem : i (s * d * s⁻¹) ∈ Cyc (i c) ⊓ Cyc (i s * i c * (i s)⁻¹) := by
      refine ⟨grp_map_mem i hi hsd, ?_⟩
      rw [map_mul, map_mul, map_inv]
      exact conj_mem_cyc_conj_of_mem₂ (i s) (grp_map_mem i hi hdc)
    rw [hbot] at hmem
    refine hi1 _ (fun h => hd ?_) (Subgroup.mem_bot.1 hmem)
    calc d = s⁻¹ * (s * d * s⁻¹) * s := by group
      _ = 1 := by rw [h]; group
  · obtain ⟨e, he, he1, hr'⟩ := exists_padicInt_hom_range_cyc p hP c
    refine ⟨e, he, he1, ?_, fun hc => ?_⟩
    · ext z
      rw [hr', MonoidHom.mem_range]
    · rw [injective_iff_map_eq_one]
      intro a ha
      by_contra ha1
      have ha0 : Multiplicative.toAdd a ≠ 0 := fun h => ha1 (by rw [← ofAdd_toAdd a, h]; rfl)
      have hs := PadicInt.unitCoeff_spec ha0
      have h1 := Top.padicPower_mul_mem_cyc p e he (Multiplicative.toAdd a) ((PadicInt.unitCoeff ha0)⁻¹ : ℤ_[p]ˣ)
      rw [ofAdd_toAdd, ha] at h1
      have hb : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
      have h2 := Subgroup.mem_bot.1 (hb h1)
      have h3 : (((PadicInt.unitCoeff ha0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Multiplicative.toAdd a =
          (p ^ (Multiplicative.toAdd a).valuation : ℕ) • (1 : ℤ_[p]) := by
        rw [Units.inv_mul_eq_iff_eq_mul, nsmul_one]
        push_cast
        exact hs
      rw [h3, ofAdd_nsmul, map_pow, he1] at h2
      exact hi1 c hc (hTors D _ A B hPD hSD (i c) _ (pow_pos (Fact.out : p.Prime).pos _)
        (by rw [← map_pow, h2, map_one]))
end
end AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
