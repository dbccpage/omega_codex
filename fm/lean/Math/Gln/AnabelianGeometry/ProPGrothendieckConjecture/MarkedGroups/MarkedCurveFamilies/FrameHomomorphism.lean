import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.FreeGenerators

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.OpenSubgroupCriterionFirstCase
theorem centraliserOfOpenImageMotion_of (moy : SurfaceGroupOuterActions.K.Y.MotionFiniteIndexNotInner) (tb : FrameCentraliserNearOne) : CentraliserOfOpenImageMotion := by
  intro p _ M Z E _ _ _ _ _ j κ m ⟨cj, ij, cm, inn, mj, cn, sp, _⟩ ho hq U c v τ b co O hO
  have ck : Continuous fun x : E × M.Q => κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, inn]; fun_prop)
  have hb (e) : ∃ τ, M.RaisesMarksToPower (κ e) (padicCyclotomicChar (Z.pr (m e))) τ := let ⟨_, τ, b, _⟩ := canonical_iff_exists_doubleEquations.1 (cn e); ⟨τ, b⟩
  have kj (q) : κ (j q) = MulAut.conj q := MulEquiv.ext fun y => ij (by simp [inn])
  let r := Z.pr.comp m
  have rj (q) : r (j q) = 1 := (congrArg Z.pr (DFunLike.congr_fun mj q)).trans (Z.inn 1 _).2
  have rr : r.range = Z.pr.range := le_antisymm (by rintro _ ⟨e, rfl⟩; exact ⟨_, rfl⟩) (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨d, e, rfl⟩ := sp z
    exact ⟨e, by rw [map_mul, (Z.inn 1 d).2, one_mul]; rfl⟩)
  obtain ⟨φ, cφ, hφ⟩ := exists_continuous_hom_markedMapMultiplierGroup κ _ (fun q => ck.comp (Continuous.prodMk_left q)) hb
  obtain ⟨y, rfl, -⟩ := exists_markedMap_of_actsOnSecondHomologyBy b
  obtain ⟨S, hS⟩ := ((moy p M).2 (markedMapMultiplierGroup M) (markedMapToMulAut M) (markedMapMultiplier M) continuous_markedMapToMulAut_uncurry fun e => e.2).2
  have jφ (q) : φ (j q) = innerMarkedMap M q := markedMapToMulAut_injective (by rw [(hφ _).1, kj, markedMapToMulAut_innerMarkedMap])
  have jS (q) : innerMarkedMap M q ∈ S := (hS _).2 ⟨fun l _ y => by simp [markedMapToMulAut_innerMarkedMap], q, 1, by simp only [Pi.one_apply, mul_one]; exact actsOnSecondHomologyBy_conj M q, fun c l _ => by simp⟩
  have nj : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ x; exact ⟨_, inn x q⟩⟩
  have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let W := (U.toSubgroup.normalCore ⊔ j.range) ⊓ S.toSubgroup.comap φ
  have oW : IsOpen (W : Set E) := (Subgroup.isOpen_mono le_sup_left (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed))).inter (S.isOpen.preimage cφ)
  have := Subgroup.quotient_finite_of_isOpen W oW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have cr : IsClosed (r.ker : Set E) := isClosed_singleton.preimage (Z.con.2.2.comp cm)
  have cH : IsClosed ((r.ker ⊓ W : Subgroup E) : Set E) := cr.inter (W.isClosed_of_isOpen oW)
  have mo := ((moy p M).2 E κ _ ck hb).1 _ _ cr cH inf_le_left (by rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero) hq
  let G := (r.ker ⊓ W).map φ
  have cG : IsClosed (G : Set (markedMapMultiplierGroup M)) := (cH.isCompact.image cφ).isClosed
  have jG : (innerMarkedMap M).range ≤ G := by rintro _ ⟨q, rfl⟩; exact ⟨_, ⟨rj q, Subgroup.mem_sup_right ⟨q, rfl⟩, show φ _ ∈ S from jφ q ▸ jS q⟩, jφ q⟩
  have nφ (e) : φ e ∈ Subgroup.normalizer (G : Set (markedMapMultiplierGroup M)) := mem_normalizer_of_conj_mem (by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨⟨_, Subgroup.Normal.conj_mem inferInstance g m e, by simp⟩, ⟨_, Subgroup.Normal.conj_mem' inferInstance g m e, by simp⟩⟩)
  let N := S.toSubgroup ⊓ Subgroup.normalizer (G : Set (markedMapMultiplierGroup M))
  have : CompactSpace N := isCompact_iff_compactSpace.1 (S.toOpenSubgroup.isClosed.inter (isClosed_normalizer_of_isClosed₃ cG)).isCompact
  have GN : G ≤ N := by rintro _ ⟨g, m, rfl⟩; exact ⟨m.2.2, nφ g⟩
  have : Nontrivial (SurfaceGroupOuterActions.K.Y.HandleIndex M.g ⊕ Fin M.n) := Fintype.one_lt_card_iff_nontrivial.1 (by have := M.mk'.2.1; simp; omega)
  let J : M.Q →* N := (innerMarkedMap M).codRestrict _ fun q => GN (jG ⟨q, rfl⟩)
  have jk (e : N) (q) : J (markedMapToMulAut M e q) = e * J q * e⁻¹ := Subtype.ext (tnJ_tnK_eq_conj _ _)
  let X : SurfaceGroupOuterActions.K.Fr p :=
    { Q := M.Q, E := N, J := M.Q, I := _, z := tnz M, j := J, κ := (markedMapToMulAut M).comp N.subtype, G := G.subgroupOf N
      χ := (markedMapMultiplier M).comp N.subtype, odd := M.Y.odd, pro := M.pro, fr := existsUnique_locallyConstant_hom_of_isPGroup M
      con := ⟨continuous_tnJ.subtype_mk _, continuous_tnX.comp continuous_subtype_val, continuous_markedMapToMulAut_uncurry.comp (continuous_subtype_val.prodMap continuous_id)⟩
      inn := ⟨⟨by rintro _ ⟨q, rfl⟩ x; exact ⟨_, jk x q⟩⟩, by rintro _ ⟨q, rfl⟩; exact jG ⟨q, rfl⟩⟩
      geo := ⟨(Subgroup.normal_subgroupOf_iff_le_normalizer GN).2 inf_le_right, cG.preimage continuous_subtype_val, by
        rintro ⟨_, _⟩ ⟨g, k, rfl⟩
        exact (hφ g).2.trans ((congrArg _ k.1).trans (map_one _)), Set.infinite_coe_iff.2 ((infinite_image_of_finite_quotient _ W (infinite_range_cyclotomicChar_comp (f := r) M.Y.odd (rr ▸ ho.mem_nhds (one_mem _)))).mono (by
          rintro _ ⟨e, k, rfl⟩
          exact ⟨⟨_, k.2, nφ e⟩, (hφ e).2⟩))⟩
      sm := fun e => ((hS _).1 e.2.1).1 }
  have ux : (M.u · (.ofAdd 1)) = M.x := funext fun c => (M.lop c).2
  have eG : (fun e => ⇑(X.κ e)) '' X.G = (fun e => ⇑(κ e)) '' (r.ker ⊓ W : Subgroup E) := by
    ext k
    constructor
    · rintro ⟨⟨_, _⟩, ⟨g, h, rfl⟩, rfl⟩
      exact ⟨g, h, congrArg _ (hφ g).1.symm⟩
    · rintro ⟨g, h, rfl⟩
      exact ⟨⟨_, GN ⟨g, h, rfl⟩⟩, ⟨g, h, rfl⟩, congrArg _ (hφ g).1⟩
  let B : SurfaceGroupOuterActions.K.Y.FrameMarks X :=
    { g := M.g, n := M.n, e := .refl _, v := M.u, i := .id _, con := fun c => (M.lop c).1, gen := fun c => (M.lop _).2
      ms := by rw [ux]; exact M.mk'
      fu := ⟨continuous_id, Function.surjective_id, fun e q => ⟨jk e q, rfl⟩⟩
      sm := fun a => let ⟨q, t, h, k⟩ := ((hS _).1 a.2.1).2; ⟨q, fun c => ⟨t c, k c, map_loop_power_eq_conj h c⟩⟩
      mo := by rw [ux, eG]; exact mo }
  have yS : y ∈ tzS (innerMarkedMap M).range G := by
    rintro _ ⟨g, ⟨k, h, -⟩, rfl⟩
    obtain ⟨u, h', _, ⟨q', rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
    obtain ⟨q, s⟩ := co u ⟨show r u = 1 by simpa [rj] using k, U.toSubgroup.normalCore_le h'⟩
    have : φ u * y * innerMarkedMap M q = y * φ u := markedMapToMulAut_injective (by rw [map_mul, map_mul, map_mul, (hφ u).1, s, markedMapToMulAut_innerMarkedMap])
    have h1 : φ u * y * (φ u)⁻¹ * y⁻¹ ∈ (innerMarkedMap M).range := by
      rw [eq_mul_inv_of_mul_eq this]
      convert innerMarkedMap_range_normal.conj_mem _ (inv_mem ⟨q, rfl⟩) (y * φ u) using 1; group
    rw [map_mul, jφ]
    convert mul_mem (innerMarkedMap_range_normal.conj_mem _ (mul_mem ⟨q', rfl⟩ (innerMarkedMap_range_normal.conj_mem _ (inv_mem ⟨q', rfl⟩) y)) (φ u)) h1 using 1; group
  have dS (e) : y⁻¹ * (φ e)⁻¹ * y * φ e ∈ tzS (innerMarkedMap M).range G := by
    convert mul_mem (inv_mem yS) (conj_mem_centralizerModulo_of_mem_normalizer yS (nφ e)) using 1; group
  let D : W → X.E := fun e => ⟨y⁻¹ * (φ e)⁻¹ * y * φ e, mul_mem (S.isNormal'.conj_mem' _ (inv_mem e.2.2) y) e.2.2, centralizerModulo_le_normalizer jG (dS _)⟩
  have cD : Tendsto D (𝓝 1) (𝓝 1) := Continuous.tendsto' (Continuous.subtype_mk (by fun_prop) _) _ _ (Subtype.ext (by simp))
  filter_upwards [oW.isOpenMap_subtype_val.image_mem_nhds (cD.eventually (tb p X B (markedMapToMulAut_injective.comp Subtype.val_injective) O.toSubgroup ⟨O.isOpen, fun e => hO _ (continuous_markedMapToMulAut _)⟩))]
  rintro _ ⟨e, t, rfl⟩ F hF u
  have ms := hO _ (continuous_markedMapToMulAut (φ e * y))
  have := t (show markedMapMultiplier M (y⁻¹ * (φ e)⁻¹ * y * φ e) = 1 by simp) (fun g h => let ⟨q, k⟩ := dS e g.1 h; ⟨q, Subtype.ext k⟩) (fun q => F (markedMapToMulAut M (φ e * y) q))
    ⟨hF.1.comp (continuous_markedMapToMulAut _), fun a h => hF.2.1 _ fun k => h (by simpa using hO _ (continuous_markedMapToMulAut (φ e * y)⁻¹) _ k), fun a ha b hb => 
      (congrArg F (map_mul (markedMapToMulAut M _) a b)).trans (hF.2.2 _ (ms a ha) _ (ms b hb))⟩ u
  rw [← (hφ e).1]
  refine this.symm.trans (congrArg F ?_)
  change markedMapToMulAut M (φ e * y * (y⁻¹ * (φ e)⁻¹ * y * φ e)) u = markedMapToMulAut M (y * φ e) u
  congr 2; group
end ProPGrothendieck.MarkedSurfaceGroups
