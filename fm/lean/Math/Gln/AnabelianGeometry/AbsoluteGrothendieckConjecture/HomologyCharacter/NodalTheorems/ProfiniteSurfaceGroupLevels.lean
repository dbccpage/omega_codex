import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.InertiaSecondHomologyCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.MarkedExtension.Main

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds Quo IsOpenNormalInExtension)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
open AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient (exists_proP_quotient_extension WE_of_proP_quotient isOpen_map_of_continuous_surjective padicComplex_hom_eq_zero_of_mem_proPResidual)
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem (tp)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1]
  [CompactSpace E1] [T2Space E1] [TotallyDisconnectedSpace E1] {π1 : E1 →* Γ1} {N : Subgroup π.ker} {EU : Subgroup E}
  {Q : EU →* E1} {q : N →* π1.ker} {g : ℕ} {α β : Fin g → π.ker}

theorem ex_lev (hB : IsClosedSurfaceGroupExtension₂ p π α β) (hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (hN : IsOpenNormalInExtension p π N) (hQ : Quo p π N EU π1 Q q) :
    ∃ (g1 : ℕ) (a b : Fin g1 → (⊤ : Subgroup π1.ker)), HypW p π1 a b ∧
      (H2I p π (tp α) (tp β) ↔ H2I p π1 a b) := by
  obtain ⟨hΓ, hπ, hs, hg, hP⟩ := hB
  have := as_cpt p hπ
  have hk : ∀ (e : E) (f : π.ker), MulAut.conjNormal e f ∈ N ↔ f ∈ N :=
    fun e f => ⟨fun h => by simpa using hN.2 e⁻¹ _ h, hN.2 e f⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := id hQ
  have := as_cpt p q4
  have hpro := ((largest_proL_quotient_holds p π.ker N hN.1).2 π1.ker q q10).1
  obtain ⟨⟨g1, α1, β1, hS⟩, hT⟩ := ClosedGroupLevels.proP_quotient_invariants_holds p π.ker g 0 α β _ N π1.ker q rfl (by omega) hP hN.1 q10
  have key : ∀ e : EU, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp α) (tp β) (MulAut.conjNormal (e : E)) (chE π e) ↔
      NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp α1) (tp β1) (MulAut.conjNormal (Q e)) (chE π1 (Q e)) := fun e => by
    rw [show chE π1 (Q e) = chE π (e : E) by simp only [chE, q8]]
    exact (hT g1 0 α1 β1 _ hS).2 (MulAut.conjNormal (e : E)) (MulAut.conjNormal (Q e)) _ (continuous_conjNormal_ker₂ π _)
      (continuous_conjNormal_ker₂ π1 _) (hk e) (PuncturedLineGroup.Cv.quotient_map_conjNormal hQ e)
  refine ⟨g1, tp α1, tp β1, ⟨q3, q4, q5, hpro, hS.2, WE_of_proP_quotient p hπ hN.1 hQ hpro hW⟩,
    fun ⟨U, h1, h2⟩ => ⟨U, h1, fun e1 h3 h4 => ?_⟩, fun ⟨U, h1, h2⟩ => ⟨U ⊓ Γ1, h1.inter q3, fun e h3 h4 => ?_⟩⟩
  · obtain ⟨e, rfl⟩ := q7 e1
    rw [q8] at h3 h4
    exact (key e).1 (h2 e h3 h4)
  · obtain ⟨e1, k1⟩ := q5 ⟨_, h3.2⟩
    obtain ⟨e', rfl⟩ := q7 e1
    have k2 : π e' = π e := Subtype.ext ((q8 e').symm.trans (congrArg Subtype.val k1))
    have k3 := (key e').2 (h2 _ (by rw [k1]; exact h3.1) (by rw [k1]; exact h4))
    rw [chE, k2] at k3
    exact ex_inner k2 k3

theorem ex_up (hπ : Continuous π) (hN : IsOpen (N : Set π.ker)) (hQ : Quo p π N EU π1 Q q) (h : W1E p π1) :
    W1E p π := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
  obtain ⟨V, ψ, U, hV, hU, h0, h1, h2⟩ := h
  let V0 : Subgroup π.ker := (V.comap q).map N.subtype
  have hV0 : IsOpen (V0 : Set π.ker) := hN.isOpenEmbedding_subtypeVal.isOpenMap _ (hV.preimage q10.1)
  have hle : V0 ≤ N := Subgroup.map_subtype_le _
  let r : V0 →* V := (q.comp (Subgroup.inclusion hle)).codRestrict V fun v => by
    obtain ⟨_, w, hw, rfl⟩ := v; exact hw
  have hr : Continuous r := (q10.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hs : Function.Surjective r := fun v => by
    obtain ⟨u, hu⟩ := q10.2.1 v
    exact ⟨⟨u, u, by change q u ∈ V; rw [hu]; exact v.2, rfl⟩, Subtype.ext hu⟩
  refine ⟨V0, ψ ∘ r, (U.comap Q).map EU.subtype, hV0, q1.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage q6),
    fun h => h0 (funext fun v => by obtain ⟨w, rfl⟩ := hs v; exact congrFun h w),
    ⟨h1.1.comp hr, fun u v => by rw [Function.comp_apply, map_mul, h1.2]; rfl⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩ u y hy
  let u0 : EU := ⟨((u : π.ker) : E), (q2 _).2 (hle u.2)⟩
  have hyN : y ∈ N := (q2 y).1 (by rw [hy]; exact (e * u0 * e⁻¹).2)
  have e2 : ((q ⟨y, hyN⟩ : π1.ker) : E1) = Q e * ((r u : V) : π1.ker) * (Q e)⁻¹ := by
    rw [show (((r u : V) : π1.ker) : E1) = Q u0 from (q9 ⟨_, hle u.2⟩ u0 rfl).symm, ← map_inv, ← map_mul, ← map_mul]
    exact (q9 ⟨y, hyN⟩ _ hy.symm).symm
  obtain ⟨t1, t2⟩ := h2 (Q e) he (r u) _ e2
  rw [q8] at t2
  exact ⟨⟨⟨y, hyN⟩, t1, rfl⟩, t2⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
