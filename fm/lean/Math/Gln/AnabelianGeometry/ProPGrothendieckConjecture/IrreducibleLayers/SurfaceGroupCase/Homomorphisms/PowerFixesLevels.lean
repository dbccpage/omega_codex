import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.DifferenceQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PolynomialFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PowersTendToIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.OpenNormalSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.BilinearCommutator

noncomputable section
namespace ProPGrothendieck.IR
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsNaturalTensorDerivation cb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsOpenActionStableSubgroup)
open ProPGrothendieck.OpenSubgroupCriterionFirstCase hiding CentraliserAuxiliaryStatement DiscreteCentraliserOfOpenImage
open scoped Matrix Kronecker
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E} {d : X.E} (d1 : X.χ d = 1) (d2 : Tendsto (fun k : ℕ => d ^ p ^ k) atTop (𝓝 1))
  (d3 : ∀ e ∈ G, ∃ q : ℕ → X.Q, Tendsto q atTop (𝓝 1) ∧ ∀ k, e * d ^ p ^ k = X.j (q k) * d ^ p ^ k * e)
include d1 d2 d3
theorem eventually_pow_eq_one_of_log_centralizer_eq_zero : ∃ ν : Fam p X.E, IsNaturalTensorDerivation X.χ 0 ν ∧ CommutesWithFamily₂ G ν ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]), Continuous ρ → ν ι ρ = 0 →
    ∀ᶠ k in atTop, ρ (d ^ p ^ k) = 1 := by
  have c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]}, Continuous ρ → Tendsto (fun k : ℕ => ρ d ^ p ^ k) atTop (𝓝 1) := fun {_ _ _ ρ} o => by
    simpa only [Function.comp_def, map_pow, map_one] using (o.tendsto 1).comp d2
  refine ⟨fun ι _ _ ρ => bc (limUnder atTop (logDifferenceQuotient p (ρ d))), ⟨fun ρ e => ?_, fun ι κ _ _ _ _ ρ ρ' o o' => ⟨fun A e => ?_, fun r e => ?_⟩⟩, fun ι _ _ ρ o e m => ?_, fun ι _ _ ρ o z => ?_⟩
  · have u : ρ d = 1 := Matrix.ext fun _ _ => by simpa [d1] using e d
    have : logDifferenceQuotient p (ρ d) = fun _ => 0 := funext fun k => by simp [logDifferenceQuotient, u]
    simp [this, tendsto_const_nhds.limUnder_eq]
  · exact baseChange_mul_log_eq_log_mul_baseChange A (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1 (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1 ((d2.eventually e).mono fun k h => by simpa only [map_pow] using h)
  · have y := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1
    have z := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1
    beta_reduce
    generalize limUnder atTop (logDifferenceQuotient p (ρ d)) = a at y ⊢
    generalize limUnder atTop (logDifferenceQuotient p (ρ' d)) = b at z ⊢
    have k : Continuous fun x : Matrix ι ι ℚ_[p] × Matrix κ κ ℚ_[p] => x.1 ⊗ₖ x.2 := continuous_matrix fun i j =>
      (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
    have t : Tendsto (logDifferenceQuotient p (r d)) atTop (𝓝 (a ⊗ₖ 1 + 1 ⊗ₖ b)) :=
      (((k.tendsto (a, 1)).comp (y.prodMk_nhds (c o'))).add ((k.tendsto (1, b)).comp (tendsto_const_nhds.prodMk_nhds z))).congr fun n => by
        simp only [Function.comp, logDifferenceQuotient, ← map_pow, Matrix.smul_kronecker, Matrix.kronecker_smul, ← smul_add]
        congr 1
        rw [← Matrix.one_kronecker_one, e]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
        ring
    rw [t.limUnder_eq]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
  · obtain ⟨q, q1, q2⟩ := d3 e m
    exact baseChange_mul_log_eq_log_mul_baseChange (ρ e) (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o.1)).1 (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o.1)).1 ((q1.eventually o.2.2).mono fun k h => by
      rw [← map_pow, ← map_mul, q2, map_mul, map_mul, h, one_mul])
  · simp only [map_pow]
    exact (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).2 (Matrix.ext fun i j => (map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 (congrFun (congrFun z i) j))
theorem exists_prime_power_fixes_homs (zd : ∀ w ν T, IsNaturalTensorDerivation X.χ w ν → CommutesWithFamily₂ G ν → SurfaceGroupOuterActions.IsInducedOperator ν T → K1 T) (O : Subgroup X.Q) (hO : IsOpenActionStableSubgroup O) : ∃ k, ∀ f : X.F, IsZeroExtendedHom O f → ∀ q, f (X.κ (d ^ p ^ k) q) = f q := by
  obtain ⟨ν, n, cm, z⟩ := eventually_pow_eq_one_of_log_centralizer_eq_zero d1 d2 d3
  obtain ⟨T, o, -⟩ := SurfaceGroupOuterActions.inducedOperatorExists_holds p X 0 ν n
  obtain ⟨-, r, ρ, φ, tf, hm⟩ := (SurfaceGroupOuterActions.C.layerCohomology_holds.1 p X O).2 hO
  obtain ⟨-, -, -, -, -, inj, sp, -⟩ := SurfaceGroupOuterActions.C.layerCohomology_holds.2 p X _ ρ φ O tf hm
  have h0 : ∀ c, ν _ ρ *ᵥ c = 0 := fun c => inj (by
    rw [← o _ ρ φ tf c, zd 0 ν T n cm o O _ hO.1 ((sp _).1 ⟨c, rfl⟩)]
    funext v
    simp [cb])
  have h1 : ν _ ρ = 0 := Matrix.ext fun i k => by simpa using congrFun (h0 (Pi.single k 1)) i
  obtain ⟨k, hk⟩ := (z _ ρ tf.1 h1).exists
  refine ⟨k, fun f hf q => ?_⟩
  obtain ⟨c, rfl⟩ := (sp f).2 hf
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (tf.2 i).2 (d ^ p ^ k) (X.κ (d ^ p ^ k) q)
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, hk] at h2
  rw [h2]
  simp [Matrix.one_apply]
end
theorem normalizingAutOpenNormal_of_finiteIndex (fi : IrreducibleLayersFiniteIndex) (zd : CommutingOperatorKillsHomology) : NormalizingAutOpenNormalStatement := by
  intro p _ Y Z U c h2 gz cc co O hO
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
  let N := similitudesTrivialModP p Y.a Y.b
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_similitudesTrivialModP p Y.a Y.b).isCompact
  have c1 : Continuous fun e : N => e.1.1.1 := Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have c2 : Continuous fun e : N => e.1.2 := continuous_snd.comp continuous_subtype_val
  let F := fun e : N => ((meF e.1.1.1 : Y.Q → Y.Q), e.1.2.1)
  have cF : Continuous F := (isEmbedding_meF.continuous.comp c1).prodMk (Units.continuous_val.comp c2)
  have iF : Function.Injective F := fun e f k => Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (congrArg Prod.fst k))) (Units.ext (congrArg Prod.snd k)))
  have : TotallyDisconnectedSpace N := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have cJ : Continuous (innerToProduct Y) := continuous_innerAutomorphismUnit.prodMk continuous_const
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let χ : N →* ℤ_[p]ˣ := (MonoidHom.snd _ _).comp N.subtype
  let X : Fr p :=
    { Q := Y.Q, E := N, g := Y.g, a := Y.a, b := Y.b, j := (innerToProduct Y).codRestrict _ (innerAutomorphismUnit_mem_similitudesTrivialModP p Y.a Y.b), κ := (productToMulAut Y).comp N.subtype, G := χ.ker
      χ := χ, odd := Y.odd, pro := hP, sf := Y.sf
      con := ⟨cJ.subtype_mk _, c2, (continuous_meF_uncurry_of_equicontinuous he).comp (c1.prodMap continuous_id)⟩
      inn := fun e q => ⟨Subtype.ext (innerToProduct_productToMulAut_eq_conj _ _), rfl, rfl⟩
      geo := ⟨inferInstance, isClosed_singleton.preimage c2, le_rfl, by
        choose e k using exists_meE_unit_eq_one_add_p_mul padicCharacterCoordinates_holds (similitudesLift_of_padicCharacterCoordinates padicCharacterCoordinates_holds) hP Y.sf
        refine Infinite.of_injective (fun n : ℕ => (⟨χ (e n), e n, rfl⟩ : χ.range)) fun n m r => ?_
        have r1 : (e n).1.2.1 = (e m).1.2.1 := congrArg (fun x : χ.range => x.1.1) r
        rw [k, k, Nat.cast_inj, add_right_inj] at r1
        exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos r1⟩
      h2 := fun e => e.2.1
      sm := fun e => e.2.2
      op := ⟨1, fun u v h1 h2 => by
        obtain ⟨e, e1, e2⟩ := exists_similitude_lift padicCharacterCoordinates_holds (similitudesLift_of_padicCharacterCoordinates padicCharacterCoordinates_holds) hP Y.sf u v 1 (by simpa using h1) (by simpa only [pow_one] using h2)
        exact ⟨e, e1, e2⟩⟩ }
  have n1 : MulAut.conj.range ≤ (Z.pr.ker ⊓ W).map Z.κ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨Z.j q, ⟨(Z.inn 1 q).2, jW q⟩, kappa_j_eq_mulAut_conj Z q⟩
  have gl := fi p Y.Q Y.g Y.a Y.b (Z.pr.ker.map Z.κ) Y.odd hP Y.sf (n1.trans (Subgroup.map_mono inf_le_left)) (by
    rintro _ ⟨e, o, rfl⟩
    refine ⟨(continuous_action_kappa_uncurry Z).comp (Continuous.prodMk_right e), fun l m u v => ?_⟩
    rw [(h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (h2 e) l m u v, show Z.pr e = 1 from o, map_one, Units.val_one, one_mul]) _ (Subgroup.map_mono inf_le_left) n1 (fun h0 => by
      rw [← Subgroup.relIndex_comap] at h0
      have := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) h0
      rw [Subgroup.inf_relIndex_left] at this
      exact Subgroup.FiniteIndex.index_ne_zero this) (by rw [Subgroup.coe_map, Set.image_image]; exact gz)
  have zk := zd p X (G.subgroupOf N) (cG.preimage continuous_subtype_val) (by rintro _ ⟨q, rfl⟩; exact jG ⟨q, rfl⟩) (by
    rintro ⟨_, _⟩ ⟨g, m, rfl⟩
    exact (hφ g).2.trans (by rw [m.1, map_one])) (by
      convert gl using 1
      ext k
      constructor
      · rintro ⟨⟨_, _⟩, ⟨g, m, rfl⟩, rfl⟩
        exact ⟨_, ⟨g, m, (hφ g).1.symm⟩, rfl⟩
      · rintro ⟨_, ⟨g, m, rfl⟩, rfl⟩
        exact ⟨⟨_, mφ g m.2⟩, ⟨g, m, rfl⟩, congrArg _ (hφ g).1⟩)
  have yS : y ∈ tzS (innerToProduct Y).range G := by
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨q, s⟩ := co g m
    have : φ g * y * innerToProduct Y q = y * φ g := ext_of_productToMulAut_eq_of_snd_eq (by rw [map_mul, map_mul, map_mul, (hφ g).1, s, productToMulAut_innerToProduct]) (show _ * _ * 1 = _ * _ by rw [mul_one, mul_comm])
    rw [eq_mul_inv_of_mul_eq this]
    convert instNormalRangeInnerToProduct.conj_mem _ (inv_mem ⟨q, rfl⟩) (y * φ g) using 1; group
  have dS (e) : y⁻¹ * (φ e)⁻¹ * y * φ e ∈ tzS (innerToProduct Y).range G := by
    convert mul_mem (inv_mem yS) (conj_mem_centralizerModulo_of_mem_normalizer yS (nφ e)) using 1; group
  let D : W → X.E := fun e => ⟨y⁻¹ * (φ e)⁻¹ * y * φ e, mul_mem (inv_mul_mul_mem_meE (inv_mem (mφ _ e.2)) y) (mφ _ e.2)⟩
  have cD : Tendsto D (𝓝 1) (𝓝 1) := Continuous.tendsto' (Continuous.subtype_mk (by fun_prop) _) _ _ (Subtype.ext (by simp))
  have st : IsOpenActionStableSubgroup (X := X) O.toSubgroup := ⟨O.isOpen, fun e => hO _ (continuous_productToMulAut _)⟩
  have dd (e) : ∃ k, ∀ f : X.F, IsZeroExtendedHom O.toSubgroup f → ∀ q, f (X.κ (D e ^ p ^ k) q) = f q := by
    have x1 : X.χ (D e) = 1 := show y.2⁻¹ * (φ e).2⁻¹ * y.2 * (φ e).2 = 1 by simp [y2]
    have t : Tendsto (fun k : ℕ => D e ^ p ^ k) atTop (𝓝 1) := (cF.isClosedEmbedding iF).isInducing.tendsto_nhds_iff.2
      ((tendsto_pi_nhds.2 (tendsto_action_prime_pow_nhds (X := X) (D e))).prodMk_nhds (tendsto_const_nhds.congr fun k => show _ = (X.χ (D e ^ p ^ k)).1 by rw [map_pow, x1, one_pow]; rfl))
    refine exists_prime_power_fixes_homs x1 t (fun g m => ?_) zk _ st
    choose q hq using fun k => pow_mem (dS e) (p ^ k) g.1 m
    have hj (k) : X.j (q k) = g * D e ^ p ^ k * g⁻¹ * (D e ^ p ^ k)⁻¹ := Subtype.ext (hq k)
    refine ⟨q, (X.con.1.isClosedEmbedding ((injective_iff_map_eq_one _).2 fun a h => SurfaceActionLimitTower.M.eq_one_of_conj_action_eq_one (Z := Z) a ?_)).isInducing.tendsto_nhds_iff.2 ?_, fun k => by rw [hj]; group⟩
    · rw [kappa_j_eq_mulAut_conj, ← (X.inn 1 a).2.1, h, map_one]
    · simpa [Function.comp_def, hj] using ((t.const_mul g).mul_const g⁻¹).mul t.inv
  obtain ⟨S, s1, s2, s3⟩ := mem_nhds_iff.1 (oW.isOpenMap_subtype_val.image_mem_nhds (cD.eventually (fixes_homs_of_pow_fixes_homs st)))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
  refine ⟨V.toOpenSubgroup, fun e _ m l hl u hu => ?_⟩
  obtain ⟨e, t, rfl⟩ := s1 (hV m)
  obtain ⟨k, hk⟩ := dd e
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
theorem normalizingAutOpenNormalStatement_of (_uf : ProPGrothendieck.IR.UniversalFrameExists) (fi : ProPGrothendieck.IR.IrreducibleLayersFiniteIndex) (zd : ProPGrothendieck.IR.CommutingOperatorKillsHomology) : ProPGrothendieck.IR.NormalizingAutOpenNormalStatement := normalizingAutOpenNormal_of_finiteIndex fi zd
end ProPGrothendieck.IR
