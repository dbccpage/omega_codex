import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.ProcyclicAndRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem euler_char_le_index_mul_of_markSys_atEveryPrime (X : CtxAtEveryPrime p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {g m : ℕ} {α β : Fin g → V}
    {y : Fin (m + 1) → V} (hM : MarkSys p α β y) :
    2 * (g : ℤ) - 2 + (m + 1 : ℕ) ≤ V.index * (2 * (X.g : ℤ) - 2 + X.n) := by
  obtain ⟨H0, F, ρ, g0, n, α0, β0, x, hyp, w01, good⟩ := X
  obtain ⟨m0, rfl⟩ : ∃ m0, n = m0 + 1 := ⟨n - 1, by have := hyp.2.1.1; omega⟩
  obtain ⟨k, a, ha, hk⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hyp.1.2.2.1 _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hyp.2.1) V hV
  have h1 := CurveSurfaceGroup.as_rank_eq (freeSys_top_of_freeSys ha) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hM)
  subst h1
  have h2 : ((g + g + m + V.index : ℕ) : ℤ) = ((1 + V.index * (g0 + g0 + m0) : ℕ) : ℤ) := by rw [hk]
  change _ ≤ (V.index : ℤ) * (2 * (g0 : ℤ) - 2 + (m0 + 1 : ℕ))
  push_cast at h2 ⊢
  linarith

theorem exists_open_normal_stable_le_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ N ∧ ∀ σ : A.G1, ∀ v ∈ V, A.ρ1 σ v ∈ V := by
  obtain ⟨N0, h0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  have : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ A.G1_open).isCompact
  let V : Subgroup X.F := ⨅ σ : A.G1, N0.toSubgroup.comap (A.ρ1 σ).toMonoidHom
  have hV : ∀ v, v ∈ V ↔ ∀ σ : A.G1, A.ρ1 σ v ∈ N0.toSubgroup := fun v => Subgroup.mem_iInf
  refine ⟨V, isOpen_iff_mem_nhds.2 fun v hv => ?_, ⟨fun v hv t => (hV _).2 fun σ => ?_⟩,
    fun v hv => h0 (show v ∈ N0.toSubgroup by simpa only [map_one, MulAut.one_apply] using (hV v).1 hv 1),
    fun σ v hv => (hV _).2 fun τ => ?_⟩
  · have := (isCompact_univ (X := A.G1)).eventually_forall_of_forall_eventually (x₀ := v)
      (P := fun (w : X.F) (σ : A.G1) => A.ρ1 σ w ∈ N0.toSubgroup) fun σ _ =>
        (A.cont.comp continuous_swap).continuousAt.preimage_mem_nhds (N0.isOpen'.mem_nhds ((hV v).1 hv σ))
    exact this.mono fun w hw => (hV w).2 fun σ => hw σ trivial
  · rw [map_mul, map_mul, map_inv]
    exact N0.isNormal'.conj_mem _ ((hV v).1 hv σ) _
  · rw [← MulAut.mul_apply, ← map_mul]
    exact (hV v).1 hv _

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
