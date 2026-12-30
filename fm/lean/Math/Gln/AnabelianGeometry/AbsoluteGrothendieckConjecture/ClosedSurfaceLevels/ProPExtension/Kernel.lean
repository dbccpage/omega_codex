import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.KernelGroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ba
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_eq_Op_iff stabiliserImage_eq_proPResidual_iff stabiliserImage_le Nq_eq_Op_of_Up isClosed_proPResidual₂ conj_mem_proPResidual proPResidual_le₂ proPResidual_le_stabiliserImage proPResidual_le_levelPreimage map_mem_proPResidual cE_Op_comm cE_cj_eq_cj_conjNormal)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cE_coe_eq_cj cE_inf_distrib cE_eq_cE_iff cE_inv_cE cE_cE_inv cE_le_cE_iff conjNormal_mem_cE_iff cE_mul_left cE_one_left isOpen_cE cE_sup_distrib cj_Im_eq_Im_cj_cj)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_of_mem_nz cj_Op_comm cj_Op_of_mem_nz cj_inf_distrib cj_eq_cj_iff cj_inv_cj₂ cj_cj_inv₂ cj_le_cj_iff cj_mul_left cj_nz_comm cj_one_left cj_eq_self_of_mem)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cj_sup_distrib coe_NE continuous_conjNormal_ker₂ mul_mul_inv_mem_conjSubgroup mem_extNormaliser_iff_conj_eq mem_proPResidual_iff mem_proPResidual_iff_map_eq_one mem_cE_iff mem_cj_iff mem_normaliser_iff_conj_eq mem_levelPreimage_iff mem_pre')
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (normaliser_le_normaliser_proPResidual conj_mem_of_mem_normaliser₂ levelPreimage_bot pre_cj_q_eq_cj_pre pre_closed levelPreimage_inf levelPreimage_inj levelPreimage_le_iff pre_leN levelPreimage_mono pre_nz levelPreimage_top)
end AbsoluteGrothendieck.ClosedGroupLevels.Ba
namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension
export _root_.AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient (map_mem_procyclic_conj_cusp centraliserModProPResidual mem_nz_of_Kc Ks_eq_kernelGroup proPResidual_eq_of_pow_mem proPResidual_le_of_pow_mem mem_normaliser_iff_conj_mem normaliser_isClosed place_stabiliser_procyclic_mod_kernel procyclic_of_fixes_place procyclic_of_cyclic_quotient_images)
end AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedGroupLevels.Ba
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
section
variable {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
end
variable (p : ℕ) [Fact p.Prime]

theorem levelKernelGroups_of_normalizerNoPTorsion (hTo : NormalizerModResidualNoPTorsion p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) : LevelKernelGroupsStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N _ hN
  have := TowerChain.as_cpt p hA.2.1
  have k1 := hTo hp Γ E π g n α β x hA N hN
  refine ⟨k1, fun V hV => ?_⟩
  obtain ⟨o1, -⟩ := hO hp Γ E π g n α β x hA N hN
  obtain ⟨v1, v2, v3, v4⟩ := o1 V (Or.inl hV)
  obtain ⟨⟨KK, _, _, ac, ht⟩, t2⟩ := hT hp Γ E π g n α β x hA N hN V hV
  have t3 := (t2 KK ac ht).1
  obtain ⟨a1, a2, h, γ, m, z, X, ⟨f1, f2⟩, ⟨-, g2, ⟨M, _, _, _, _, _, j, hj, -⟩, O, g3, g4⟩, -⟩ := ht
  have k2 : ∀ s ∈ N, CentralisesModProPResidual p N V s → s ∈ Op p N := fun s hs h1 => by
    have h2 : s ∈ V := v4.le ⟨hs, mem_nz_of_Kc v2.le h1⟩
    exact (g2 ⟨s, h2⟩).1 ((t3 s ⟨_, h ⟨s, h2⟩⟩ rfl).2 h1)
  have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hN
  refine ⟨k2, fun s => by rw [Ks_eq_kernelGroup]; rfl, fun s hs => ?_, ?_, fun Y hY hYV A hA hAN => ?_⟩
  · obtain ⟨i, i1, -, i2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero N.index_ne_zero_of_finite s
    obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd i1.ne' p (Fact.out : p.Prime).ne_one
    refine ⟨b, (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb, k1 _ a (pow_mem hs.1 b) ?_⟩
    rw [← pow_mul, mul_comm]
    exact k2 _ i2 ((centraliserModProPResidual p N V).pow_mem hs _)
  · rw [Ks_eq_kernelGroup, Subgroup.relIndex, show (Op p N).subgroupOf (centraliserModProPResidual p N V) = N.subgroupOf (centraliserModProPResidual p N V) from
      Subgroup.ext fun s => ⟨fun h => proPResidual_le₂ N h, fun h => k2 _ h s.2⟩]
    have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.FiniteIndex.index_ne_zero
  let G : Subgroup π.ker := nz N ⊓ nz V
  have : CompactSpace G := isCompact_iff_compactSpace.1
    ((normaliser_isClosed (N.isClosed_of_isOpen hN)).inter (normaliser_isClosed v1)).isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 v1.isCompact
  have hG : ∀ a : G, ((a : π.ker) : E) ∈ Sv π N V := fun a => ⟨(coe_NE π).2 a.2.1, (coe_NE π).2 a.2.2⟩
  have hVG : V ≤ G := fun a ha => ⟨Subgroup.le_normalizer (v3 ha), Subgroup.le_normalizer ha⟩
  let af := rs π ac G hG
  have hLin : Lin (Qb p) af := ⟨fun f c => by
      have h1 := a1 ⟨_, hG f⟩ c
      rwa [show π (⟨_, hG f⟩ : Sv π N V) = 1 from (f : π.ker).2] at h1,
    fun w => (a2 w).preimage ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hG)⟩
  have hX : ∀ c : Fin m, V ⊓ nz (X c) = X c := fun c => le_antisymm
    ((inf_le_inf_right _ v3).trans (o1 _ (Or.inr (f1 c).1)).2.2.2.le) (le_inf (f1 c).2.1 Subgroup.le_normalizer)
  have s1 : ∀ (c : Fin m) (v : G), (v : π.ker) ∈ V → (MapsPlaceTo af v (O c) (O c) ↔ (v : π.ker) ∈ X c) := fun c v hv => by
    refine (g3 c ⟨v, hv⟩).trans ?_
    rw [← Subgroup.mem_map_iff_mem V.subtype_injective, Subgroup.map_sup, procyclic_map_of_continuous _ continuous_subtype_val,
      Subgroup.subgroupOf_map_subtype, inf_eq_left.2 v2.le, ← hX c, (f1 c).2.2]
    rfl
  have s2 : ∀ (c : Fin m) (f v : G), (v : π.ker) ∈ V →
      (MapsPlaceTo af v (cm_mv hLin.1 f (O c)) (cm_mv hLin.1 f (O c)) ↔ (v : π.ker) ∈ cj (f : π.ker) (X c)) := fun c f v hv => by
    rw [cm_conj, s1 c _ (mem_normaliser_iff_conj_mem.1 f.2.2 _ hv).2, mem_cj_iff]; rfl
  obtain ⟨c, ⟨a, ha, rfl⟩, hu⟩ := f2 Y hY hYV
  obtain ⟨y1, y2, -⟩ := o1 _ (Or.inr hY)
  have : (V.subgroupOf G).Normal := ⟨fun v hv f => conj_mem_of_mem_normaliser₂ (s := (f : π.ker)) (X := V) f.2.2 hv⟩
  obtain ⟨ν, hν, hc⟩ := place_stabiliser_procyclic_mod_kernel hLin (U := V.subgroupOf G) (j := j) (by
      rw [show V.subgroupOf G = N.subgroupOf G from Subgroup.ext fun s => ⟨fun h => v3 h, fun h => v4.le ⟨h, s.2.2⟩⟩]
      exact hN.preimage continuous_subtype_val)
    (fun w => Iff.trans ⟨fun h (f : V) => h ⟨f, hVG f.2⟩ f.2, fun h f hf => h (⟨f, hf⟩ : V)⟩ (hj w))
    (cm_mv hLin.1 ⟨a, hVG ha⟩ (O c)) (H := (A ⊓ nz (cj a (X c))).subgroupOf G)
    (((A.isClosed_of_isOpen hA).inter (normaliser_isClosed y1)).preimage continuous_subtype_val) (fun s hs => by
      have s3 := s2 c (s * ⟨a, hVG ha⟩)
      rw [show ((s * ⟨a, hVG ha⟩ : G) : π.ker) = s * a from rfl, cj_mul_left, mem_normaliser_iff_conj_eq.1 (show (s : π.ker) ∈ _ from hs.2)] at s3
      rw [cm_st hLin.1, ← cm_mv_mul]
      rcases g4 (cm_mv hLin.1 (s * ⟨a, hVG ha⟩) (O c)) with ⟨c', f, hf⟩ | h0
      · have e1 := (cm_Mv_iff hLin.1 ⟨f, hVG f.2⟩ _ _).1 hf
        have e2 : cj a (X c) = cj (f : π.ker) (X c') := by
          have h1 : cj (f : π.ker) (X c') ≤ V := (cj_le_cj_iff.2 (f1 c').2.1).trans (cj_eq_self_of_mem f.2).le
          refine le_antisymm (fun v hv => ?_) fun v hv => ?_
          · exact (s2 c' ⟨f, hVG f.2⟩ ⟨v, hVG (hYV hv)⟩ (hYV hv)).1 (e1 ▸ (s3 ⟨v, _⟩ (hYV hv)).2 hv)
          · exact (s3 ⟨v, hVG (h1 hv)⟩ (h1 hv)).1 (e1 ▸ (s2 c' ⟨f, hVG f.2⟩ ⟨v, _⟩ (h1 hv)).2 hv)
        obtain rfl := hu c' ⟨f, f.2, e2⟩
        have h2 : a⁻¹ * f ∈ V := V.mul_mem (V.inv_mem ha) f.2
        have h3 := (cm_st hLin.1 _ _).1 ((s1 c' ⟨_, hVG h2⟩ h2).2 ((hX c').le ⟨h2, mem_normaliser_iff_conj_eq.2 (by
          rw [cj_mul_left, ← e2, cj_inv_cj₂])⟩))
        rw [e1, show (⟨f, hVG f.2⟩ : G) = ⟨a, hVG ha⟩ * ⟨_, hVG h2⟩ from Subtype.ext (by simp), cm_mv_mul, h3]
      · exact absurd (fun v hv => h0 ⟨v, hYV hv⟩ ((s3 ⟨v, hVG (hYV hv)⟩ (hYV hv)).2 hv)) y2.not_ge)
  refine ⟨ν, ⟨hν, ν.2.2⟩, fun s hs => ?_⟩
  obtain ⟨d, d1, d2⟩ := hc ⟨s, hAN hs.1.1, hs.2⟩ hs.1
  exact ⟨d, (procyclic_map_of_continuous G.subtype continuous_subtype_val ν).le ⟨d, d1, rfl⟩, 
    (t3 (s * (d : π.ker)⁻¹) ⟨_, hG ((⟨s, hAN hs.1.1, hs.2⟩ : G) * d⁻¹)⟩ rfl).1 d2⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension
