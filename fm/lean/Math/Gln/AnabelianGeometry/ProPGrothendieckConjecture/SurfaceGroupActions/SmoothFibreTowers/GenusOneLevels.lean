import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SharpCountStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open ProPGrothendieck.NodalCurveReduction

theorem genusOneLevels_of_genusGrowthRamifiedEdges : NodalCurveReduction.CoveringStatement₂ → NodalCurveReduction.SharpCount → NodalCurveReduction.AuxiliaryGraphStatement → NodalCurveReduction.QuotientStatement → SharpCount₂ → NodalCurveReduction.GraphSumStatement → GenusGrowthRamifiedEdges → G1L := by
  intro hc hs hp hq h2 hu hg k _ _ _ p X Γ _ A hX hdg hD
  obtain ⟨pp, p2, hf, hP, h0, G, G', m, n, hN, hle, e1, e2, c1, c2, r1, r2⟩ := hD
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast pp.ne_zero
  obtain ⟨Z, q, r, hw, hk, hA⟩ := hq k p X Γ A G pp p2 hP
  obtain ⟨B⟩ := hA
  obtain ⟨hZ, eZ, -⟩ := hc p X.G Γ A.toAc G Z.G q r pp p2 hP hX hw
  have eZ' : Z.G.eu = m - 2 := by
    rw [r1, c1] at eZ
    push_cast at eZ
    exact (mul_left_cancel₀ (pow_ne_zero _ p0) eZ).symm
  obtain ⟨s1, s2⟩ := hs p X.G Γ A.toAc G Z.G q r pp p2 hP hX hw m e1 (hk e1) c1 eZ'
  have qX := hp p X.G Γ A.toAc G Z.G q r pp p2 hP hX hw s1 s2
  have hP' : IsPGroup p (Γ ⧸ G) := hP.to_quotient G
  have e3 : IsElementaryAbelianQuotient p ⊥ (G'.map (QuotientGroup.mk' G)) := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Subgroup.mem_bot, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).2 (e2 a ha).1
    · rintro _ ⟨b, hb, rfl⟩
      rw [Subgroup.mem_bot, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).2 ((e2 a ha).2 b hb)
  have c3 : Nat.card (G'.map (QuotientGroup.mk' G)) = p ^ n := by
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
    have h := Subgroup.card_mul_index (G.subgroupOf G')
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, c1, c2, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos pp.pos _) h
  obtain ⟨W, q', r', hw', hk', -⟩ := hq k p Z (Γ ⧸ G) B (G'.map (QuotientGroup.mk' G)) pp p2 hP'
  obtain ⟨-, eW, -⟩ := hc p Z.G _ B.toAc _ W.G q' r' pp p2 hP' hZ hw'
  have eW' : W.G.eu = n - 2 := by
    rw [eZ', r2, c3] at eW
    push_cast at eW
    exact (mul_left_cancel₀ (pow_ne_zero _ p0) eW).symm
  obtain ⟨t1, t2⟩ := hs p Z.G _ B.toAc _ W.G q' r' pp p2 hP' hZ hw' n e3 (hk' e3) c3 eW'
  have qZ := hp p Z.G _ B.toAc _ W.G q' r' pp p2 hP' hZ hw' t1 t2
  have sZ : Z.G.IsSemistableGraph := by
    intro w
    obtain ⟨v, rfl⟩ := hw.sq.1 w
    by_contra hn
    rw [not_le] at hn
    have hv := hw.hu v
    have : X.G.dg v ≤ 0 := hv ▸ mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hn.le
    linarith [hdg v]
  have pZ : 0 < Z.G.eu := by
    rw [eZ']
    by_contra hn
    rw [not_lt] at hn
    have : X.G.eu ≤ 0 := r1 ▸ mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Int.natCast_nonneg p) m) hn
    linarith
  have nb := ((hu Z.G).2 hZ qZ pZ).2 sZ
  have sh := h2 p X.G Γ A.toAc G Z.G q r pp p2 hP hX hw m e1 (hk e1) c1 eZ'
  have gr := hg p X.G Γ A.toAc G Z.G q r pp p2 hP hX hw fun η => sh.1 η (nb (r η))
  exact ⟨((hu X.G).2 hX qX h0).2 fun v => (hdg v).le, fun v => (gr v (hdg v)).1⟩
end ProPGrothendieck.SurfaceActionLimitTower.J
