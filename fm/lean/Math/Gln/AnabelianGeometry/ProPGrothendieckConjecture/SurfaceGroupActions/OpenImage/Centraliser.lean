import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PowersTendToIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.OpenNormalSubgroup

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
theorem tz_of_oq_t0 : OpenQuotientStatement → T0 → CentraliserAuxiliaryStatement := by
  intro oq t0 p _ Y Z U c h2 ho hq cc co O hO
  obtain ⟨W, nW, oW, jW, lW, co⟩ := exists_open_normal_le_trivialModPSubgroup Z U co
  obtain ⟨φ, cφ, hφ⟩ := exists_continuous_hom_productToMulAut_eq Z
  obtain ⟨y, rfl, y2⟩ := exists_productToMulAut_eq_and_snd_eq c cc 1
  have hP := proP_su_group Y
  have he := endomorphismsEquicontinuous_of_proP hP Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have := Subgroup.quotient_finite_of_isOpen W oW
  have ck : IsClosed (Z.pr.ker : Set Z.E) := isClosed_singleton.preimage Z.con.2.2
  have cH : IsClosed ((Z.pr.ker ⊓ W : Subgroup Z.E) : Set Z.E) := ck.inter (W.isClosed_of_isOpen oW)
  let G := (Z.pr.ker ⊓ W).map φ
  have cG : IsClosed (G : Set (tzP Y)) := (cH.isCompact.image cφ).isClosed
  have jφ (q) : φ (Z.j q) = innerToProduct Y q := ext_of_productToMulAut_eq_of_snd_eq (by rw [(hφ _).1, kappa_j_eq_mulAut_conj, productToMulAut_innerToProduct]) (by rw [(hφ _).2, (Z.inn 1 q).2, map_one]; rfl)
  have jG : (innerToProduct Y).range ≤ G := by rintro _ ⟨q, rfl⟩; exact ⟨_, ⟨(Z.inn 1 q).2, jW q⟩, jφ q⟩
  have nφ (e) : φ e ∈ Subgroup.normalizer (G : Set (tzP Y)) := mem_normalizer_of_conj_mem (by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨⟨_, Subgroup.Normal.conj_mem inferInstance g m e, by simp⟩, ⟨_, Subgroup.Normal.conj_mem' inferInstance g m e, by simp⟩⟩)
  have mφ (e) (m : e ∈ W) : φ e ∈ similitudesTrivialModP p Y.a Y.b := ⟨fun l k u v => by
    have := (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (h2 e) l k u v
    rw [← (hφ e).1, ← (hφ e).2] at this
    exact this, fun l u q => by
    have := lW m l u q
    rw [← (hφ e).1] at this
    exact this⟩
  let N := similitudesTrivialModP p Y.a Y.b ⊓ Subgroup.normalizer (G : Set (tzP Y))
  have : CompactSpace N := isCompact_iff_compactSpace.1 ((isClosed_similitudesTrivialModP p Y.a Y.b).inter (isClosed_normalizer_of_isClosed₃ cG)).isCompact
  have c1 : Continuous fun e : N => e.1.1.1 := Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have c2 : Continuous fun e : N => e.1.2 := continuous_snd.comp continuous_subtype_val
  let F := fun e : N => ((meF e.1.1.1 : Y.Q → Y.Q), e.1.2.1)
  have cF : Continuous F := (isEmbedding_meF.continuous.comp c1).prodMk (Units.continuous_val.comp c2)
  have iF : Function.Injective F := fun e f k => Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (congrArg Prod.fst k))) (Units.ext (congrArg Prod.snd k)))
  have : TotallyDisconnectedSpace N := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have GN : G ≤ N := by rintro _ ⟨g, m, rfl⟩; exact ⟨mφ g m.2, nφ g⟩
  have cJ : Continuous (innerToProduct Y) := continuous_innerAutomorphismUnit.prodMk continuous_const
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ := oq p Y Z.E Z.κ _ _ (continuous_action_kappa_uncurry Z) ck cH inf_le_left (by rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero) hq
  let X : Fr p :=
    { Q := Y.Q, E := N, g := Y.g, a := Y.a, b := Y.b, j := (innerToProduct Y).codRestrict _ fun q => GN (jG ⟨q, rfl⟩), κ := (productToMulAut Y).comp N.subtype, G := G.subgroupOf N
      χ := (MonoidHom.snd _ _).comp N.subtype, odd := Y.odd, pro := hP, sf := Y.sf
      con := ⟨cJ.subtype_mk _, c2, (continuous_meF_uncurry_of_equicontinuous he).comp (c1.prodMap continuous_id)⟩
      inn := fun e q => ⟨Subtype.ext (innerToProduct_productToMulAut_eq_conj _ _), rfl, jG ⟨q, rfl⟩⟩
      geo := ⟨(Subgroup.normal_subgroupOf_iff_le_normalizer GN).2 inf_le_right, cG.preimage continuous_subtype_val, by
        rintro ⟨_, _⟩ ⟨g, m, rfl⟩
        exact (hφ g).2.trans (by rw [m.1, map_one]), Set.infinite_coe_iff.2 ((infinite_image_of_finite_quotient _ W (infinite_range_cyclotomicChar_comp Y.odd (ho.mem_nhds (one_mem _)))).mono (by
          rintro _ ⟨e, m, rfl⟩
          exact ⟨⟨_, mφ e m, nφ e⟩, (hφ e).2⟩))⟩
      h2 := fun e => e.2.1.1
      sm := fun e => e.2.1.2
      op := ⟨n, fun u v a b => by
        obtain ⟨e, m, k⟩ := hn u v (fun l m => a _ _ l.2 m.2) fun l => b _ l.2
        rw [← (hφ e).1] at k
        exact ⟨⟨_, GN ⟨e, m, rfl⟩⟩, ⟨e, m, rfl⟩, fun l c => k ⟨l, c⟩⟩⟩ }
  have yS : y ∈ tzS (innerToProduct Y).range G := by
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨q, s⟩ := co g m
    have : φ g * y * innerToProduct Y q = y * φ g := ext_of_productToMulAut_eq_of_snd_eq (by rw [map_mul, map_mul, map_mul, (hφ g).1, s, productToMulAut_innerToProduct]) (show _ * _ * 1 = _ * _ by rw [mul_one, mul_comm])
    rw [eq_mul_inv_of_mul_eq this]
    convert instNormalRangeInnerToProduct.conj_mem _ (inv_mem ⟨q, rfl⟩) (y * φ g) using 1; group
  have dS (e) : y⁻¹ * (φ e)⁻¹ * y * φ e ∈ tzS (innerToProduct Y).range G := by
    convert mul_mem (inv_mem yS) (conj_mem_centralizerModulo_of_mem_normalizer yS (nφ e)) using 1; group
  let D : W → X.E := fun e => ⟨y⁻¹ * (φ e)⁻¹ * y * φ e, mul_mem (inv_mul_mul_mem_meE (inv_mem (mφ _ e.2)) y) (mφ _ e.2), centralizerModulo_le_normalizer jG (dS _)⟩
  have cD : Tendsto D (𝓝 1) (𝓝 1) := Continuous.tendsto' (Continuous.subtype_mk (by fun_prop) _) _ _ (Subtype.ext (by simp))
  have dd (e) : IsAsymptoticallyCentral (D e) := by
    have x1 : X.χ (D e) = 1 := show y.2⁻¹ * (φ e).2⁻¹ * y.2 * (φ e).2 = 1 by simp [y2]
    have t : Tendsto (fun k : ℕ => D e ^ p ^ k) atTop (𝓝 1) := (cF.isClosedEmbedding iF).isInducing.tendsto_nhds_iff.2
      ((tendsto_pi_nhds.2 (tendsto_action_prime_pow_nhds (X := X) (D e))).prodMk_nhds (tendsto_const_nhds.congr fun k => show _ = (X.χ (D e ^ p ^ k)).1 by rw [map_pow, x1, one_pow]; rfl))
    refine ⟨x1, t, fun g m => ?_⟩
    choose q hq using fun k => pow_mem (dS e) (p ^ k) g.1 m
    have hj (k) : X.j (q k) = g * D e ^ p ^ k * g⁻¹ * (D e ^ p ^ k)⁻¹ := Subtype.ext (hq k)
    refine ⟨q, (X.con.1.isClosedEmbedding ((injective_iff_map_eq_one _).2 fun a h => SurfaceActionLimitTower.M.eq_one_of_conj_action_eq_one (Z := Z) a ?_)).isInducing.tendsto_nhds_iff.2 ?_, fun k => by rw [hj]; group⟩
    · rw [kappa_j_eq_mulAut_conj, ← (X.inn 1 a).2.1, h, map_one]
    · simpa [Function.comp_def, hj] using ((t.const_mul g).mul_const g⁻¹).mul t.inv
  have st : IsOpenActionStableSubgroup (X := X) O.toSubgroup := ⟨O.isOpen, fun e => hO _ (continuous_productToMulAut _)⟩
  obtain ⟨S, s1, s2, s3⟩ := mem_nhds_iff.1 (oW.isOpenMap_subtype_val.image_mem_nhds (cD.eventually (fixes_homs_of_pow_fixes_homs st)))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
  refine ⟨V.toOpenSubgroup, fun e _ m l hl u hu => ?_⟩
  obtain ⟨e, t, rfl⟩ := s1 (hV m)
  obtain ⟨k, hk⟩ := t0 p X _ (dd e) _ st
  have ms := hO _ (continuous_productToMulAut (φ e * y))
  have im (a : Y.Q) (h : a ∈ O.toSubgroup) (f : Y.Q → ℂ_[p]) : (O : Set Y.Q).indicator f a = f a := Set.indicator_of_mem h f
  classical
  have := t k hk ((O : Set Y.Q).indicator fun q => l (productToMulAut Y (φ e * y) q)) ⟨continuous_indicator (by simp [O.isClopen.frontier_eq])
    (by rw [O.isClosed.closure_eq]; exact hl.2.1.comp (continuous_productToMulAut _).continuousOn ms), fun _ h => Set.indicator_of_notMem h _, fun a ha b hb => by
      rw [im a ha, im b hb, im _ (mul_mem ha hb), map_mul (productToMulAut Y _), (hl.2.2.2 _ (ms a ha) _ (ms b hb)).2]; simp⟩ u
  rw [im _ (st.2 _ u hu), im u hu] at this
  rw [← (hφ e).1]
  refine this.symm.trans (congrArg l ?_)
  change productToMulAut Y (φ e * y * (y⁻¹ * (φ e)⁻¹ * y * φ e)) u = productToMulAut Y (y * φ e) u
  congr 2; group
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
