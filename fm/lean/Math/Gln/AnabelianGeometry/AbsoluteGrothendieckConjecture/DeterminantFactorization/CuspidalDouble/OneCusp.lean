import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.TwoCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.SubgroupCappedPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.OpenSubgroupType
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.ProcyclicCriterion
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.DeterminantFactorization
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hyp_F1 {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n m : ℕ}
    {x : Fin n → F} {F1 : Subgroup F} (hF1o : IsOpen (F1 : Set F)) {y1 : Fin m → F1}
    (hC1 : CuspsOf x F1 y1) {N : Subgroup F}
    (hyp : ∀ W : Subgroup F, IsOpen (W : Set F) → ∃ U : Subgroup F, U.Normal ∧ IsOpen (U : Set F) ∧
      U ≤ W ∧ ∃ (g' n' : ℕ) (α' β' : Fin g' → U) (y : Fin n' → U), MarkSys p α' β' y ∧
        CuspsOf x U y ∧ ∀ s s' d d' : F, d ∈ U → d' ∈ U → s⁻¹ * d * s ∈ N → s'⁻¹ * d' * s' ∈ N →
          IsCappedOrthogonal p α' β' y d d') :
    ∀ W : Subgroup F1, IsOpen (W : Set F1) → ∃ U : Subgroup F1, U.Normal ∧ IsOpen (U : Set F1) ∧
      U ≤ W ∧ ∃ (g' n' : ℕ) (α' β' : Fin g' → U) (y : Fin n' → U), MarkSys p α' β' y ∧
        CuspsOf y1 U y ∧ ∀ s s' d d' : F1, d ∈ U → d' ∈ U → s⁻¹ * d * s ∈ N.comap F1.subtype →
          s'⁻¹ * d' * s' ∈ N.comap F1.subtype → IsCappedOrthogonal p α' β' y d d' := by
  intro W hW
  have hWo : IsOpen ((W.map F1.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]; exact hF1o.isOpenMap_subtype_val _ hW
  obtain ⟨U, hUn, hUo, hUW, g', n', α', β', y, hM, hC, hOB⟩ := hyp _ hWo
  have hUF : U ≤ F1 := fun u hu => by
    obtain ⟨w, -, rfl⟩ := Subgroup.mem_map.mp (hUW hu); exact w.2
  refine ⟨U.comap F1.subtype, hUn.comap _, hUo.preimage continuous_subtype_val, fun w hw => ?_,
    g', n', fun j => (comapSubtypeMulEquiv hUF).symm (α' j), fun j => (comapSubtypeMulEquiv hUF).symm (β' j),
    fun j => (comapSubtypeMulEquiv hUF).symm (y j),
    mark_iso p _ (iso_cont' hUF) (by rw [MulEquiv.symm_symm]; exact continuous_comapSubtypeMulEquiv hUF) hM,
    sub_cusps hC1 hUF hC, fun s s' d d' hd hd' hs hs' =>
      sub_orthB p hUF (hOB (s : F) (s' : F) (d : F) (d' : F) hd hd' hs hs')⟩
  obtain ⟨w', hw', he⟩ := Subgroup.mem_map.mp (hUW hw)
  have : w' = w := Subtype.ext he
  rwa [← this]

theorem procyclic_of_cappedOrthogonal_one_cusp (hGi : SurfaceSubgroupFirstProperty p) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F)
    (x : Fin n → F) (N : Subgroup F) (hF : ProP p F) (hM : MarkSys p α β x)
    (hN : IsClosed (N : Set F)) (hn : n = 1)
    (hyp : ∀ W : Subgroup F, IsOpen (W : Set F) → ∃ U : Subgroup F, U.Normal ∧ IsOpen (U : Set F) ∧
      U ≤ W ∧ ∃ (g' n' : ℕ) (α' β' : Fin g' → U) (y : Fin n' → U), MarkSys p α' β' y ∧
        CuspsOf x U y ∧ ∀ s s' d d' : F, d ∈ U → d' ∈ U → s⁻¹ * d * s ∈ N → s'⁻¹ * d' * s' ∈ N →
          IsCappedOrthogonal p α' β' y d d') :
    ∃ c : F, N ≤ Cyc c := by
  classical
  subst hn
  have hg : 0 < g := by have := hM.2.1; omega
  have hPp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1)
    (by rw [show Nat.card (Multiplicative (ZMod p)) = Nat.card (ZMod p) from rfl, Nat.card_zmod,
      pow_one])
  obtain ⟨tt, ⟨htl, hta, -, htx⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod p)) hPp
    (fun j => if (j : ℕ) = 0 then Multiplicative.ofAdd 1 else 1) (fun _ => 1) (fun _ => 1)
    (by simp [rel])
  set F1 := tt.ker with hF1
  have hF1o : IsOpen (F1 : Set F) := by rw [hF1, MonoidHom.coe_ker]; exact htl.isOpen_fiber 1
  obtain ⟨g1, m, α1, β1, y1, hM1, hC1, cu, τ, μ, y0, hCD⟩ := exists_markSys_cuspData_of_isOpen p hF hM F1 hF1o
  have hm : 1 ≤ m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    obtain ⟨e1, ⟨-, v1, hv1, a1, h1⟩, -⟩ := hCD.2.2 0 1
    obtain ⟨e2, ⟨-, v2, hv2, a2, h2⟩, -⟩ := hCD.2.2 0 (α ⟨0, hg⟩)
    have he : e1 = e2 := Fin.ext (by have := e1.2; have := e2.2; omega)
    have k1 : tt (τ e1) = 1 := by
      have := congrArg tt h1
      simp only [map_mul, map_pow, MonoidHom.mem_ker.mp hv1, htx, one_pow, mul_one, one_mul,
        map_one] at this
      exact this.symm
    have k2 : tt (α ⟨0, hg⟩) = tt (τ e2) := by
      have := congrArg tt h2
      simp only [map_mul, map_pow, MonoidHom.mem_ker.mp hv2, htx, one_pow, mul_one, one_mul] at this
      exact this
    have k3 : tt (α ⟨0, hg⟩) = Multiplicative.ofAdd 1 := by rw [hta]; simp
    rw [k3, ← he, k1] at k2
    exact one_ne_zero (Multiplicative.ofAdd.injective k2)
  have : CompactSpace F1 := isCompact_iff_compactSpace.mp (F1.isClosed_of_isOpen hF1o).isCompact
  obtain ⟨c1, hc1⟩ := procyclic_of_cappedOrthogonal_two_le_cusps p F1 g1 (m + 1) α1 β1 y1 (N.comap F1.subtype)
    (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hF hF1o) hM1 (hN.preimage continuous_subtype_val) (by omega)
    (hyp_F1 p hF1o hC1 hyp)
  refine procyclic_of_inf_le_cyc_of_pow_mem p hGi ⟨hF, Or.inr ⟨g, 1, α, β, x, hM⟩⟩ (F1 := F1) (fun z => ?_)
    (fun z hz hzF => (sub_cyc c1 ⟨z, hzF⟩).mp (hc1 hz))
  rw [hF1, MonoidHom.mem_ker, map_pow, ← ofAdd_toAdd (tt z), ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero]

theorem surfaceGroupKernelWithCusps_of_firstProperty (hGi : SurfaceSubgroupFirstProperty p) : SurfaceGroupPropertyKWithCusps p := by
  intro F _ _ _ _ _ _ g n α β x N hF hM hN hyp
  rcases (show n = 1 ∨ 2 ≤ n by have := hM.1; omega) with h | h
  · exact procyclic_of_cappedOrthogonal_one_cusp p hGi F g n α β x N hF hM hN h hyp
  · exact procyclic_of_cappedOrthogonal_two_le_cusps p F g n α β x N hF hM hN h hyp

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
