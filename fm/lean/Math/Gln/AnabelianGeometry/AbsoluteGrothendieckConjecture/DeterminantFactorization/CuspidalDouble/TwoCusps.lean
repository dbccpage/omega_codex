import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.TwoCuspsPairing
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.DeterminantFactorization
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem procyclic_of_cappedOrthogonal_two_le_cusps (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (N : Subgroup F) (hF : ProP p F) (hM : MarkSys p α β x) (hN : IsClosed (N : Set F)) (hn : 2 ≤ n)
    (hyp : ∀ W : Subgroup F, IsOpen (W : Set F) → ∃ U : Subgroup F, U.Normal ∧ IsOpen (U : Set F) ∧
      U ≤ W ∧ ∃ (g' n' : ℕ) (α' β' : Fin g' → U) (y : Fin n' → U), MarkSys p α' β' y ∧
        CuspsOf x U y ∧ ∀ s s' d d' : F, d ∈ U → d' ∈ U → s⁻¹ * d * s ∈ N → s'⁻¹ * d' * s' ∈ N →
          IsCappedOrthogonal p α' β' y d d') :
    ∃ c : F, N ≤ Cyc c := by
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p F g n α β x hF hM
  obtain ⟨hPD, hSD, hi, -, hr, hri, -⟩ := id hD
  have hNc : IsClosed ((N.map i : Subgroup D) : Set D) := by
    rw [Subgroup.coe_map]; exact (hN.isCompact.image hi).isClosed
  suffices hK : ∃ c : D, N.map i ≤ Cyc c by
    obtain ⟨c, hc⟩ := hK
    refine ⟨r c, fun z hz => ?_⟩
    have h2 : r (i z) ∈ r '' (Cyc c : Set D) := ⟨_, hc ⟨z, hz, rfl⟩, rfl⟩
    rw [← cyc_map_eq_image r hr c, hri] at h2
    exact h2
  refine AbsoluteGrothendieck.ConfigurationProductFibres.orthogonalClosedSubgroupProcyclic_holds₂ p D _ A B (N.map i) hPD hSD hNc (fun W0 hW0 => ?_)
  have : Finite (D ⧸ W0) := Subgroup.quotient_finite_of_isOpen W0 hW0
  have : W0.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hW1o : IsOpen (W0.normalCore : Set D) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (W0.normalCore_isClosed (Subgroup.isClosed_of_isOpen W0 hW0))
  obtain ⟨U, hUn, hUo, hUV, g'', n'', α'', β'', y'', hM'', hC'', hOB⟩ :=
    hyp (W0.normalCore.comap i) (hW1o.preimage hi)
  have : (U.comap r).Normal := Subgroup.Normal.comap hUn r
  obtain ⟨m', rfl⟩ : ∃ m', n'' = m' + 1 := ⟨n'' - 1, by have := hM''.1; omega⟩
  have hWo : IsOpen ((W0.normalCore ⊓ U.comap r : Subgroup D) : Set D) := by
    rw [Subgroup.coe_inf]; exact hW1o.inter (hUo.preimage hr)
  have hiW : ∀ f, i f ∈ W0.normalCore ⊓ U.comap r ↔ f ∈ U := fun f =>
    ⟨fun h => by have h2 : r (i f) ∈ U := h.2; rwa [hri] at h2,
     fun h => ⟨hUV h, show r (i f) ∈ U by rw [hri]; exact h⟩⟩
  refine ⟨W0.normalCore ⊓ U.comap r, inferInstance, hWo, inf_le_left.trans (Subgroup.normalCore_le W0),
    fun g' a' b' hS s s' y y' hy hy' hsy hsy' => ?_⟩
  exact two_W p hF hM hn hD inferInstance hWo hUo (fun w hw => hw.2) hiW hM'' hC'' hOB hS hy hy'
    hsy hsy'

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
