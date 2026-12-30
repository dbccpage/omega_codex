import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Unramified.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.OpenSubgroupPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupQuotient

namespace AbsoluteGrothendieck.ClosedGroupLevels.Un
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nodeAboveLevel_of_dichotomy (hL : LevelTrees p) (hO : OneCaseStatement p) (hK : LevelKernelGroupsStatement p) (hT : TwistedConjugationAction p) (hTo : NormalizerModResidualNoPTorsion p) (hNe : LevelNodeIffTree p)
    (hF : TowerQuotientByStabiliser p) (hDi : VertexStabilizerImageDichotomy p) (hA : AliveEdgeGivesNode p) : NodeAboveLevel p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ h1 h2 h3 hno
  have hN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono h2 h1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1
    (isClosed_singleton.preimage hH.2.1 : IsClosed (π.ker : Set E)).isCompact
  have := Subgroup.quotient_finite_of_isOpen N' h1
  have : N'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨o1, -, -, -, -, -, -, -, -, -, -, -, -, r', V', de', a1, a2, a3⟩ := hO hp Γ E π g n α β x hH N' h1
  rcases hDi hp Γ E π g n α β x hH N N' h1 h2 h3 with ⟨⟨W, -, X, hX, -, hI⟩, -⟩ | ⟨-, W, hW, -, hg⟩
  · have hX' : X ∈ LevelEdges₂ π x N' := hX.resolve_right (by rw [(hNe hp Γ E π g n α β x hH N' h1).2.2.1]; exact id)
    refine hA hp Γ E π g n α β x hH N N' X h1 h2 hX' fun hle => hI (stabiliserImage_eq_proPResidual_iff.2 fun s hs => ?_)
    obtain ⟨i, i1, -, i2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero N'.index_ne_zero_of_finite s
    exact LevelTreeComparison.CharacterCounting₂.torsion_mem_proPResidual_of_pow_mem (hTo hp Γ E π g n α β x hH N hN) i1.ne' hs.1
      (hle ((o1 X (Or.inr hX)).2.2.2.le ⟨i2, pow_mem hs.2 i⟩))
  exfalso
  obtain ⟨KK, _, _, ac, hTw⟩ := (hT hp Γ E π g n α β x hH N' h1 W hW).1
  obtain ⟨F1, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_up p π.ker N hN).1
  obtain ⟨h0, γ, m, ρ, al, z, X, a, f1, f2, -, -, f5, -, f7, -⟩ :=
    hF hp Γ E π g n α β x hH N N' h1 h2 h3 W hW KK ac hTw F1 q hq
  have e1 := hg _ γ m z X f1 f5
  have hON' : ∀ u ∈ N, u ∈ nz (Op p N') := fun u hu => normaliser_le_normaliser_proPResidual N' (h3 hu)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, HasCharacterRank p (Op p N') W (d + 1) := by
    obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := a2 W hW
    exact ⟨_, Rk_cj_of_mem_nz u (hON' u (h2 hu)) (a1 i).2.2⟩
  have hk1 : (Op p N').relIndex (CentraliserModProPResidual₂ p N' W ⊓ N) = 1 := Subgroup.relIndex_eq_one.2 fun s hs =>
    hno W hW s hs.2 ((((hK hp Γ E π g n α β x hH N' h1).2 W hW).2.1 s).1 hs.1)
  have g1 := (f7 d hd).1
  rw [hk1, show (2 * γ - 2 + m : ℤ) = ((N.index * (2 * g + n - 2) + m : ℕ) : ℤ) by omega, Nat.cast_one, one_mul] at g1
  have g2 : W.relIndex (N ⊓ nz W) * (N.index * (2 * g + n - 2) + m) ≤ d := by exact_mod_cast g1
  have hfin : W.relIndex (N ⊓ nz W) ≠ 0 := by
    have e : W = N' ⊓ (N ⊓ nz W) := by rw [← inf_assoc, inf_eq_left.2 h2, (o1 _ (Or.inl hW)).2.2.2]
    have h9 : N'.relIndex (N ⊓ nz W) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    rwa [← Subgroup.inf_relIndex_right, ← e] at h9
  have tV : ∀ u ∈ N, cj u W ∈ LevelVertices₂ π x N' := fun u hu => by
    have := ((hL hp Γ E π g n α β x hH N' h1).2.2.2 u W).1 hW
    rwa [cE_coe_eq_cj, cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 (h3 hu)] at this
  let S := Finset.univ.filter fun i : Fin (r' + 1) => ∃ u ∈ N, V' i = cj u W
  have c1 := relIndex_le_card_mul_relIndex h3 (o1 _ (Or.inl hW)).2.2.1 hfin S V' (fun i hi => (Finset.mem_filter.1 hi).2) fun u hu => by
    obtain ⟨i, ⟨a, ha, e⟩, -⟩ := a2 _ (tV u hu)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⁻¹ * u, N.mul_mem (N.inv_mem (h2 ha)) hu,
      by rw [cj_mul_left, e, cj_inv_cj₂]⟩, a, ha, h2 ha, e⟩
  have c2 : S.card * d ≤ ∑ i : Fin (r' + 1), de' i := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum S _ _ fun i hi => ?_
    obtain ⟨u, hu, e⟩ := (Finset.mem_filter.1 hi).2
    have := Rk_unique₂ (a1 i).2.2 (e ▸ Rk_cj_of_mem_nz u (hON' u hu) hd)
    omega
  rw [a3, ← Subgroup.relIndex_mul_index h2, mul_assoc] at c2
  have hi : 0 < N'.relIndex N := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have c3 := (Nat.mul_le_mul_left S.card g2).trans c2
  rw [← mul_assoc] at c3
  have c4 := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ c1).trans c3) hi
  omega

end
end AbsoluteGrothendieck.ClosedGroupLevels.Un
