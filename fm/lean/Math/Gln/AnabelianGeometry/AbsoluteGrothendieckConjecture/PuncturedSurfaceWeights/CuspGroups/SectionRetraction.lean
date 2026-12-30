import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]

theorem grp_max (hP : ProP p D) (hS : Surf p (⊤ : Subgroup D)) (i : F →* D) (r : D →* F)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ z, r (i z) = z) {c : F} (hc : MaxCyc c) :
    MaxCyc (i c) := by
  have hc1 : i c ≠ 1 := by
    intro h
    apply hc.1
    rw [← hri c, h, map_one]
  refine ⟨hc1, fun c' hle => ?_⟩
  have hic : i c ∈ Cyc c' := hle (grp_self _)
  have hc'1 : c' ≠ 1 := by
    rintro rfl
    exact hc1 (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.eq_one_of_mem_cyc_one₂ hic)
  obtain ⟨e, hec, he1, hrange, hinj⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_padic_power_hom_injective p hP hS c'
  have hinj := hinj hc'1
  obtain ⟨u, hu⟩ := (hrange _).1 hic
  have h1 : c ∈ Cyc (r c') := by
    have := grp_map_mem r hr hic
    rwa [hri] at this
  have h2 : r c' ∈ Cyc c := (hc.2 _ (grp_le_of_mem h1)) (grp_self _)
  have h3 : i (r c') ∈ Cyc (i c) := grp_map_mem i hi h2
  obtain ⟨s, hs⟩ := (hrange _).1 (hle h3)
  let f1 : Multiplicative ℤ_[p] →* D := i.comp (r.comp e)
  let f2 : Multiplicative ℤ_[p] →* D := e.comp (padicMulHom p (Multiplicative.toAdd s))
  have hf1 : Continuous f1 := hi.comp (hr.comp hec)
  have hf2 : Continuous f2 := hec.comp (padicMulHom_cont p _)
  have hf : ∀ a, f1 a = f2 a := by
    apply padicInt_hom_ext_one p f1 f2 hf1 hf2
    show i (r (e (Multiplicative.ofAdd 1))) = e (padicMulHom p (Multiplicative.toAdd s) (Multiplicative.ofAdd 1))
    rw [padicMulHom_apply₂, toAdd_ofAdd, mul_one, ofAdd_toAdd, hs, he1]
  have hu2 := hf u
  have hfu : f1 u = e u := by
    show i (r (e u)) = e u
    rw [hu, hri]
  rw [hfu] at hu2
  have hu3 := hinj hu2
  rw [padicMulHom_apply₂] at hu3
  have hu4 : Multiplicative.toAdd u * 1 = Multiplicative.toAdd s * Multiplicative.toAdd u := by
    rw [mul_one]
    conv_lhs => rw [hu3]
    simp
  have hu0 : Multiplicative.toAdd u ≠ 0 := by
    intro h0
    apply hc1
    rw [← hu]
    have : u = 1 := by
      rw [← ofAdd_toAdd u, h0, ofAdd_zero]
    rw [this, map_one]
  have hs1 : Multiplicative.toAdd s = 1 := by
    have := mul_left_cancel₀ hu0 (hu4.trans (mul_comm _ _))
    exact this.symm
  have hc' : i (r c') = c' := by
    rw [← hs, ← he1]
    congr 1
  rw [hc'] at h3
  exact grp_le_of_mem h3

theorem grp_conj (i : F →* D) (r : D →* F) (hr : Continuous r) (hri : ∀ z, r (i z) = z)
    {c c' : F} (h : ConjCyc (i c) (i c')) : ConjCyc c c' := by
  obtain ⟨t, ht⟩ := h
  refine ⟨r t, ?_⟩
  have e1 := grp_cyc_map r hr (i c')
  have e2 := grp_cyc_map r hr (t * i c * t⁻¹)
  rw [hri] at e1
  rw [map_mul, map_mul, map_inv, hri] at e2
  rw [e1, e2, ht]

theorem grp_lift (i : F →* D) (r : D →* F) (hi : Continuous i) (hri : ∀ z, r (i z) = z)
    (W : Subgroup D) (hW : W.Normal) (c : F) (y : D) (h : IsLift W (i c) y) :
    ∃ (s : D) (y0 : F), y = s * i y0 * s⁻¹ ∧ IsLift (W.comap i) c y0 := by
  obtain ⟨t, ht⟩ := h
  let φ : F →* D := (MulAut.conj t).toMonoidHom.comp i
  have hφv : ∀ z, φ z = t * i z * t⁻¹ := fun z => rfl
  have hφ : Continuous φ := ((continuous_const.mul continuous_id).mul continuous_const).comp hi
  have hφi : Function.Injective φ := by
    intro a b hab
    rw [hφv, hφv] at hab
    have : i a = i b := by simpa using hab
    rw [← hri a, ← hri b, this]
  have hy : y ∈ Cyc (φ c) := by
    rw [hφv]
    have h := grp_self y
    rw [ht] at h
    exact h.1
  rw [grp_cyc_map φ hφ c] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  refine ⟨t, z, hφv z, 1, ?_⟩
  simp only [one_mul, inv_one, mul_one]
  apply Subgroup.map_injective hφi
  rw [← grp_cyc_map φ hφ z, ht, ← hφv, grp_cyc_map φ hφ c]
  ext w
  simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hw⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    have := hW.conj_mem _ hw t⁻¹
    rw [hφv] at this
    simpa [mul_assoc] using this
  · rintro ⟨a, ⟨ha, haW⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rw [hφv]
    exact hW.conj_mem _ haW t
end

theorem grp_main : MaximalityPassesToDouble p := by
  intro F _ _ _ _ _ _ g n α β x hP hM D _ _ _ _ _ _ G A B i i' r t c0 hD
  have hPD : ProP p D := hD.1
  have hSD : Surf p (⊤ : Subgroup D) := ⟨G, A, B, hD.2.1⟩
  have hi : Continuous i := hD.2.2.1
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  refine ⟨fun c hc => grp_max p hPD hSD i r hi hr hri hc, fun c c' h => grp_conj i r hr hri h, ?_⟩
  intro W c y hW _ hy
  exact grp_lift i r hi hri W hW c y hy

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
