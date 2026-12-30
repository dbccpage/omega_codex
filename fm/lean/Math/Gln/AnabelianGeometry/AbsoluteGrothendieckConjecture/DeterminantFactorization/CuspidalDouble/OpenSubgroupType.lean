import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CuspClassRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Main
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_markSys_cuspData_of_isOpen {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hP : ProP p F) (hM : MarkSys p α β x) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (g' m : ℕ) (α' β' : Fin g' → V) (y : Fin (m + 1) → V), MarkSys p α' β' y ∧ CuspsOf x V y ∧
      ∃ (cu : Fin (m + 1) → Fin n) (τ : Fin (m + 1) → F) (μ : Fin (m + 1) → ℕ)
        (y0 : Fin (m + 1) → V), CuspData x V cu τ μ y0 := by
  obtain ⟨hex, hall⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.cuspLogarithm_holds₂ p F g n α β x hP hM V hV
  obtain ⟨m, cu, τ, μ, y, hC, -⟩ := hex ⟨0, hM.1⟩
  obtain ⟨hCO, -, hsum⟩ := hall m cu τ μ y hC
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
    obtain ⟨l, hl, hle⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_main p F g (n0 + 1) α β x hP hM V hV m cu τ μ y hC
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
  have hbeta := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.cuspidalFormNondegenerate_holds p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.wreathExtensionOfMaps_holds p)
    (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.riemann_hurwitz_free p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.cuspLogarithm_holds₂ p) F g (n0 + 1) α β x hP hM V hV m cu τ μ y hC
  obtain ⟨g', α', β', s, -, hCuspClassesInvariant⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_main p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_main p) V hPV R h
    m _ u y hv hhm h2R hsep hsum' hbeta
  exact ⟨g', m, α', β', fun e => s e * y e * (s e)⁻¹, hCuspClassesInvariant, cusps_conj x V y s hCO,
    cu, τ, μ, y, hC⟩

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
