import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.Induction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CountInDouble
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mem_cyc_conj_iff (t c d : F) : d ∈ Cyc (t * c * t⁻¹) ↔ t⁻¹ * d * t ∈ Cyc c := by
  constructor
  · intro h
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ t⁻¹ h
    have e : t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ = c := by group
    rw [e, inv_inv] at this
    exact this
  · intro h
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ t h
    have e : t * (t⁻¹ * d * t) * t⁻¹ = d := by group
    rw [e] at this
    exact this

theorem isLift_conj_of_mem (V : Subgroup F) (c y s : F) (hs : s ∈ V) (h : IsLift V c y) :
    IsLift V c (s * y * s⁻¹) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨s * t, ?_⟩
  ext d
  have e : s * t * c * (s * t)⁻¹ = s * (t * c * t⁻¹) * s⁻¹ := by group
  rw [e, Subgroup.mem_inf, mem_cyc_conj_iff, mem_cyc_conj_iff, ht, Subgroup.mem_inf]
  have hd : s⁻¹ * d * s ∈ V ↔ d ∈ V := by
    constructor
    · intro h1
      have := V.mul_mem (V.mul_mem hs h1) (V.inv_mem hs)
      have e2 : s * (s⁻¹ * d * s) * s⁻¹ = d := by group
      rwa [e2] at this
    · intro h1
      exact V.mul_mem (V.mul_mem (V.inv_mem hs) h1) hs
  rw [hd]

theorem cusps_conj {n n' : ℕ} (x : Fin n → F) (V : Subgroup F) (y s : Fin n' → V)
    (h : CuspsOf x V y) : CuspsOf x V fun e => s e * y e * (s e)⁻¹ := by
  refine ⟨fun e => ?_, fun c t => ?_⟩
  · obtain ⟨c, hc⟩ := h.1 e
    exact ⟨c, isLift_conj_of_mem V (x c) (y e) (s e) (s e).2 hc⟩
  · obtain ⟨e, v, hv, he⟩ := h.2 c t
    refine ⟨e, v * (s e : F)⁻¹, V.mul_mem hv (V.inv_mem (s e).2), ?_⟩
    rw [he]
    congr 1
    push_cast
    group

theorem exists_isHom_extend_of_isHom_top (V : Subgroup F) (l : V → ℤ_[p]) (hl : IsHom p (⊤ : Subgroup V) l) :
    ∃ l' : F → ℤ_[p], IsHom p V l' ∧ ∀ v : V, l' v = l v := by
  classical
  refine ⟨fun z => if h : z ∈ V then l ⟨z, h⟩ else 0, ⟨?_, ?_⟩, fun v => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous l := by
      have := hl.1
      rw [Subgroup.coe_top, continuousOn_univ] at this
      exact this
    have e : (fun v : V => if h : (v : F) ∈ V then l ⟨v, h⟩ else 0) = l :=
      funext fun v => dif_pos v.2
    have hc' : Continuous (fun v : V => if h : (v : F) ∈ V then l ⟨v, h⟩ else 0) := by
      rw [e]; exact hc
    exact hc'
  · intro a ha b hb
    simp only
    rw [dif_pos ha, dif_pos hb, dif_pos (V.mul_mem ha hb)]
    exact hl.2 ⟨a, ha⟩ (Subgroup.mem_top _) ⟨b, hb⟩ (Subgroup.mem_top _)
  · simp only
    rw [dif_pos v.2]
end

theorem openSubgroupTypeWithCusps_of_singleRelation (hA : SingleRelationModP p) (hB : CuspidalFormNondegenerate p) (h3 : MarkedRelatorNormalForm p) : OpenSubgroupTypeWithCusps p := by
  intro F _ _ _ _ _ _ g n α β x hP hM V hV c1
  obtain ⟨hex, hall⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.cuspLogarithm_holds₂ p F g n α β x hP hM V hV
  obtain ⟨m, cu, τ, μ, y, hC, hlast⟩ := hex c1
  obtain ⟨hCO, hCyc, hsum⟩ := hall m cu τ μ y hC
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_free p α β x hM
  obtain ⟨R, a', ha', hR⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP a ha V hV
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hFI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hidx : 1 ≤ V.index := Nat.one_le_iff_ne_zero.2 hFI.index_ne_zero
  have h2R : 2 ≤ R := by
    have h2 : 2 ≤ 2 * g + n0 := by have := hM.2.1; omega
    have h4 : V.index * 2 ≤ V.index * (2 * g + n0) := Nat.mul_le_mul_left _ h2
    omega
  have hv : FreeSys p (⊤ : Subgroup V) R fun j => Subgroup.topEquiv.symm (a' j) :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_free_map p (Subgroup.topEquiv (G := V)).symm
      (continuous_id.subtype_mk _) continuous_subtype_val a' ha'
  have hind : ∀ ξ : Fin m → ZMod p, ∃ l ∈ locallyConstantHomsZMod p V, ∀ e : Fin m, l (y e.castSucc) = ξ e := by
    intro ξ
    obtain ⟨l, hl, hle⟩ := hA F g (n0 + 1) α β x hP hM V hV m cu τ μ y hC
      (Fin.snoc (α := fun _ => ZMod p) ξ (-∑ e, ξ e))
      (by rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring)
    refine ⟨l, hl, fun e => ?_⟩
    rw [hle, Fin.snoc_castSucc]
  obtain ⟨h, u, hhm, hsep⟩ :=
    (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_main p V hPV R _ hv).2 m (fun e => y e.castSucc) hind
  have hsum' : ∀ l, IsHom p (⊤ : Subgroup V) l → ∑ e, l (y e) = 0 := by
    intro l hl
    obtain ⟨l', hl', he⟩ := exists_isHom_extend_of_isHom_top p V l hl
    have := hsum l' hl'
    simpa only [he] using this
  have hbeta := hB (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.wreathExtensionOfMaps_holds p) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.riemann_hurwitz_free p)
    (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.cuspLogarithm_holds₂ p) F g (n0 + 1) α β x hP hM V hV m cu τ μ y hC
  obtain ⟨g', α', β', s, hs, hCuspClassesInvariant⟩ := h3 (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_main p) V hPV R h m _ u y hv hhm h2R
    hsep hsum' hbeta
  refine ⟨g', m, α', β', fun e => s e * y e * (s e)⁻¹, hCuspClassesInvariant, cusps_conj x V y s hCO, ?_⟩
  simp only [hs, one_mul, inv_one, mul_one]
  rw [hCyc, hlast]

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType
