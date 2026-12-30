import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.LocalRestriction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] {q : Uab pr M →* F1}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {s : G1 →* E} {n' : ℕ} {y1 : Fin n' → F1}
  {cb : Fin n' → Fin (m + 3)} {tb : Fin n' → E}
  {κ : E →* MulAut F1}

theorem malnormal_of_markSys [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] {g : ℕ} {α β : Fin g → F1} (hp : p ≠ 2)
    (hP : ProP p F1) (hS : MarkSys p α β y1) : Mal y1 :=
  ⟨fun c => ((cuspDifferenceLowersWeight_holds₂ p hp F1 g n' α β y1 hP hS).1 c).1, (cuspDifferenceLowersWeight_holds₂ p hp F1 g n' α β y1 hP hS).2.2⟩

theorem mem_sup_of_mem_normalizer_sup [CompactSpace E] [T2Space F1] (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (h : Mal y1)
    (c : Fin (m + 3)) (f : E) (hf : f ∈ pr.ker)
    (hn : f ∈ Subgroup.normalizer ((ClosedCyclicSubgroup₂ (x c) ⊔ CoverQuotientKernel pr M q : Subgroup E) : Set E)) : f ∈ ClosedCyclicSubgroup₂ (x c) ⊔ CoverQuotientKernel pr M q := by
  obtain ⟨κ, hκ⟩ := exists_isConjugationAction hC
  obtain ⟨d, hd, w, hw, rfl⟩ := exists_ne_one_memCuspGroupImage hC hκ h hm f c
  have := coverQuotientKernel_normal hC
  have h1 : (w : E) ∈ ((ClosedCyclicSubgroup₂ (x c) ⊔ CoverQuotientKernel pr M q : Subgroup E) : Set E) := by
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.1 hn _).1 (Subgroup.mem_sup_left hw)
  rw [Subgroup.mul_normal] at h1
  obtain ⟨z, hz, n, hn', h2⟩ := h1
  obtain ⟨h3, h4⟩ := mem_coverQuotientKernel_iff.1 hn'
  have h5 : MemCuspGroupImage q 1 (x c) (q w) := ⟨w * ⟨n, h3⟩⁻¹, by simpa [← h2] using hz, by simp [h4]⟩
  simpa using inv_mul_mem_sup_of_memCuspGroupImage hm hC h hf (one_mem _) hd ⟨w, hw, rfl⟩ h5

theorem abelianCover_kap (p : ℕ) [Fact p.Prime] : Kap_Cut p := by
  intro hp k _ _ E _ _ _ _ _ _ pr m x _ ι M F1 _ _ _ _ _ _ q G1 ρ1 s g n' α β y1 cb tb hm hι hC hP hS
  obtain ⟨κ, hκ⟩ := exists_isConjugationAction hC
  refine ⟨instNormalCommonKernel, isOpen_characterKernel₂ hm, coverQuotientKernel_normal hC, kil_nq_proP_quotient, killedByCharacters_coverQuotientKernel hC, mem_sup_of_mem_normalizer_sup hm hC (malnormal_of_markSys hp hP hS), gm_onto hm hι,
    gm_closed hm, ?_, κ.comp ((MonoidHom.fst _ _).comp (Gam pr p ι).subtype), fun e u u' h => ?_,
    fun e => ⟨continuous_conjugationAction hm hC hκ _, conjugationAction_keeps_cusps hm hC hκ _, gm_mor hm hC hκ e⟩⟩
  · have h := Fintype.card_le_of_surjective cb (cover_cusp_map_surjective hC)
    simp only [Fintype.card_fin] at h
    omega
  · rw [show u' = cj (e : E × padicAbsGaloisGroup p).1 u from Subtype.ext h]
    exact (hκ _ u).symm

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
