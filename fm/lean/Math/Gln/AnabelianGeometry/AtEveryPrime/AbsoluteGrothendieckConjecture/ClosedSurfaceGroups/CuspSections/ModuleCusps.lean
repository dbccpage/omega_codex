import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.ModuleCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.PreimageMarking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.SectionsAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Tors val es Eqv onZ dd Hol)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

theorem punctured_genus_eq_atEveryPrime (X : CtxAtEveryPrime p) : X.P.g = X.g := by
  have h := surfSys_image_of_markSys (p := p) (X.pr.codRestrict ⊤ fun _ => trivial) (X.pr_cont.subtype_mk _)
    (fun v => (X.pr_surjective₅ v).imp fun y hy => Subtype.ext hy) X.P.hyp.2.1
    (fun f => Subtype.ext ((X.pr_ker _).2 (by simpa using conj_cusp_mem_rad X.P.x f 1)))
    (fun z hz => (X.pr_ker z).1 (congrArg Subtype.val hz)) X.P.hyp.1.2.2.2.2.2
  have h1 := UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ h
  have h2 := UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ X.hyp.2.1
  omega

theorem up_index_eq_atEveryPrime : M.up.V.index = M.V.index := by
  rw [show M.up.V = M.V.comap X.pr from Subgroup.ext M.hV]
  exact Subgroup.index_comap_of_surjective _ X.pr_surjective₅

theorem genus_rank_cusp_numbers_atEveryPrime {g n : ℕ} {α β : Fin g → M.up.V} {y : Fin n → M.up.V} (hM : MarkSys p α β y)
    (hC : CuspsOf X.P.x M.up.V y) : 2 * g = M.R + 1 ∧ M.FreeModuleRank = M.R + n ∧ n = M.V.index * X.P.n ∧ 2 ≤ g := by
  have hVo := M.up.ex.1
  have hP : ProP p X.P.F := X.P.hyp.1.2.2.1
  have h1 := card_cusps_eq_index_mul_atEveryPrime X.P.hyp.1.1 hP X.P.hyp.2.1 hVo M.up.cap.1 hM hC
  have h2 := finrank_HC_add_one_of_markSys hVo hM
  have h3 := RankFormulas.finrank_hc_eq_of_freeSys p _ hVo _ M.up.ex.2.1
  have h4 := riemannHurwitzFree_holds p _ hP X.P.hyp.1.2.2.2.1 _ hVo
  have h5 : Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup X.P.F)) + 1 = 2 * X.P.g + X.P.n := by
    have hm := X.P.hyp.2.1
    revert hm
    generalize X.P.x = x
    revert x
    generalize X.P.n = m
    intro x hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hm.1; omega⟩
    rw [RankFormulas.finrank_hc_eq_of_freeSys p ⊤ isOpen_univ _ (WeightOneMultiplicity₂.iso0_free p hm)]
    omega
  have h6 : M.up.V.index ≠ 0 := by
    have : Finite (X.P.F ⧸ M.up.V) := M.up.V.quotient_finite_of_isOpen hVo
    exact Subgroup.index_ne_zero_of_finite
  have h7 : 2 ≤ X.g := X.hyp.2.1.1
  rw [punctured_genus_eq_atEveryPrime] at h5
  rw [up_index_eq_atEveryPrime] at h1 h4 h6
  obtain ⟨k, hk⟩ : ∃ k, X.g = k + 2 := ⟨X.g - 2, by omega⟩
  have h8 : M.R = M.V.index * (2 * k + 2) + 1 := by rw [ModAtEveryPrime.R, hk]; rfl
  have h9 : Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup X.P.F)) = (2 * k + 2) + 1 + X.P.n := by omega
  rw [h9, mul_add, mul_add, mul_one, ← h1] at h4
  have h10 : 2 * k + 2 ≤ M.V.index * (2 * k + 2) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h6)
  have h11 : M.FreeModuleRank = M.up.R := rfl
  omega

theorem cuspStatement_holds_atEveryPrime : CuspStatementAtEveryPrime p := by
  classical
  intro X M
  have hVo := M.up.ex.1
  have hVc := M.up.V.isClosed_of_isOpen hVo
  refine ⟨?_, fun g n α β y hM hC => ?_⟩
  · obtain ⟨g, m, α, β, y, h1, h2, -⟩ := Top.open_subgroup_type_with_cusps p _ _ _ _ _ _ X.P.hyp.1.2.2.1 X.P.hyp.2.1 _ hVo
      ⟨0, X.P.hyp.2.1.1⟩
    exact ⟨g, m + 1, α, β, y, h1, h2⟩
  obtain ⟨n1, n2, n3, n4⟩ := genus_rank_cusp_numbers_atEveryPrime M hM hC
  have hy := y_rad hC
  refine ⟨n1, n2, n3, ?_, hy, span_image_rad_eq_span_cusp_vectors_atEveryPrime hC (RingHom.id _), ?_, fun z => ?_⟩
  · have : CompactSpace M.up.V := isCompact_iff_compactSpace.1 hVc.isCompact
    refine surfSys_image_of_markSys ((X.pr.comp M.up.V.subtype).codRestrict M.V fun v => (M.hV v).1 v.2)
      ((X.pr_cont.comp continuous_subtype_val).subtype_mk _) (fun v => ?_) hM
      (fun f => Subtype.ext ((X.pr_ker _).2 (hy f))) (fun v hv => ?_) n4
    · obtain ⟨u, hu⟩ := X.pr_surjective₅ v
      exact ⟨⟨u, (M.hV u).2 (hu ▸ v.2)⟩, Subtype.ext hu⟩
    · obtain ⟨u, h1, h2⟩ := rad_le_of_conj_cusps_mem hC M.up.cap.1 (S := (Up.L0.Rad y).map M.up.V.subtype)
        (hVc.isClosedMap_subtype_val _ (isClosed_rad₂ y)) (fun u hu f => ⟨_, conj_cusp_mem_rad y f ⟨u, hu⟩, rfl⟩)
        ((X.pr_ker v).1 (congrArg Subtype.val hv))
      exact (Subtype.ext h2 : u = v) ▸ h1
  · obtain ⟨z⟩ := (((Up.up_Ex_atEveryPrime p).2.2.2 X.P).2.2 M.up).2.1
    obtain ⟨j, hj⟩ := exists_ringHom_eq_onZ_atEveryPrime z
    obtain ⟨ρ0, h0, Ψ, hΨ⟩ := cuspSection_key_atEveryPrime M.up hM hy (RingHom.id _) (Pi.single (Fin.castAdd _ 0) 1)
      fun h => onZ_groupLike_single_ne_one_atEveryPrime z (by rw [← hj, show th p _ = 1 from h, map_one])
    have : IsDomain (padicIntMvPowerSeries p M.up.h) := NoZeroDivisors.to_isDomain _
    exact (cusp_vectors_linearIndependent (RingHom.id _) h0 hΨ).2
  obtain ⟨a, t, H, hHo, hH, hF⟩ := exists_independentEigensectionFamily_cusps_atEveryPrime z.up hM hC
  obtain ⟨j, hj⟩ := exists_ringHom_eq_onZ_atEveryPrime z.up
  have hC1 : z.C = Submodule.span (PowerSeries z.G.CC) (Set.range fun f r => onZ z.G.io z.β (M.D (y f) r)) := by
    have h := span_image_rad_eq_span_cusp_vectors_atEveryPrime hC j
    simp only [hj] at h
    exact h
  have hCv : ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ → z.Cv ψ = Submodule.span z.G.CC
      (Set.range fun f r => val z.β ψ (onZ z.G.io z.β (M.D (y f) r))) ∧
      (ψ ≠ 1 → LinearIndependent z.G.CC fun f r => val z.β ψ (onZ z.G.io z.β (M.D (y f) r))) := by
    intro ψ hψ
    obtain ⟨v, hv⟩ := exists_ringHom_val_onZ_atEveryPrime z.up hψ
    have h := span_image_rad_eq_span_cusp_vectors_atEveryPrime hC v
    simp only [hv] at h
    refine ⟨h, fun h1 => ?_⟩
    obtain ⟨b, hb⟩ := AddChar.ne_one_iff.1 h1
    obtain ⟨ρ0, h0, Ψ, hΨ⟩ := cuspSection_key_atEveryPrime M.up hM hy v b (by
      rw [hv, onZ_groupLike_eq_es_atEveryPrime, (exists_ringHom_val_finite_order_point_atEveryPrime z.up hψ).choose_spec.2.2]; exact hb)
    have h2 := (cusp_vectors_linearIndependent v h0 hΨ).2
    simp only [hv] at h2
    exact h2
  have hCu : ∀ x, z.CuspSectionSpace x = shiftedSectionSpan z.β (fun f => ∑ j, z.G.θ j * z.G.io (a f j))
      (fun f r => onZ z.G.io z.β (M.D (y f) r)) x := fun x => by
    rw [PtAtEveryPrime.CuspSectionSpace, hC1]
    exact hF.cu x
  refine ⟨a, t, H, _, _, hHo, fun _ => rfl, fun _ _ => rfl, hH, fun f => ⟨Submodule.subset_span ⟨hF.eig f, hF.cyc f⟩,
    eta_eq_zero_of_mem_FF_atEveryPrime z.up (z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_baseField z.G j) (pointMap_io_mem_FF z.G _))⟩, hF.li, hC1, hCv,
    fun x => ⟨hCu x, hCu x ▸ hF.rank x, fun v hv c c0 hc => hCu x ▸
      hF.sat ((mem_KK_iff_isEig_and_dd_eq_zero hF.ex.cl _ _ x v).1 hv).1 c0 (hC1 ▸ hc), fun k => ⟨?_, Submodule.span_mono ?_⟩,
      fun v h1 h2 h3 => hC1 ▸ hF.last ((Up.markedGroups_classesOfPoint_atEveryPrime p X.P M.up z.up).1.choose_spec.choose_spec.choose_spec.1.1)
        h1 h2 (hC1 ▸ h3)⟩⟩
  · rw [hCu]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, ⟨b, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Submodule.subset_span (isEig_es_smul_and_dd_eq_zero hF.ex.cl (hF.eig f) (hF.cyc f) ⟨b, rfl⟩),
      fun ψ hψ => ?_⟩
    have hT : Tors z.β ψ := ⟨⟨k, hψ⟩, fun c hc => by rw [point_beta_eq_zero_imp_atEveryPrime z.up c hc, AddChar.map_zero_eq_one]⟩
    obtain ⟨v, hv, -⟩ := exists_ringHom_val_finite_order_point_atEveryPrime z.up hT
    rw [(hCv ψ hT).1, add_sub_cancel_left]
    convert Submodule.smul_mem _ (val z.β ψ (es (z.β b))) (Submodule.subset_span (Set.mem_range_self
      (f := fun f r => val z.β ψ (onZ z.G.io z.β (M.D (y f) r))) f)) using 1
    funext r
    have h := map_mul v ⟨_, eigensection_hol_es b⟩ ⟨_, hol_onZ_atEveryPrime z.up (M.D (y f) r)⟩
    rw [hv, hv, hv] at h
    exact h
  · rintro v ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    convert h2 1 (by simp) using 1
    funext r
    exact ((discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (point_beta_eq_sum_single_atEveryPrime z.up)).2.2.2.2.1 _
      (((mem_KK_iff_isEig_and_dd_eq_zero hF.ex.cl _ _ x v).1 h1).1.1 r)).symm

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
