import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.DifferenceQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PolynomialFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PowersTendToIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.OpenNormalSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.BilinearCommutator

noncomputable section
namespace ProPGrothendieck.IR
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc cb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsOpenActionStableSubgroup trivialModPSubgroup isOpen_trivialModPSubgroup)
open ProPGrothendieck.OpenSubgroupCriterionFirstCase hiding CentraliserAuxiliaryStatement DiscreteCentraliserOfOpenImage
open scoped Matrix Kronecker
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E} {d : X.E} (d2 : Tendsto (fun k : ℕ => d ^ p ^ k) atTop (𝓝 1))
  (d3 : ∀ e ∈ G, ∃ q : ℕ → X.Q, Tendsto q atTop (𝓝 1) ∧ ∀ k, e * d ^ p ^ k = X.j (q k) * d ^ p ^ k * e)
include d2 d3
theorem eventually_pow_eq_one_of_log_eq_zero_any_weight : ∃ (w : ℂ_[p]) (ν : Fam p X.E), SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ w ν ∧ CommutesWithFamily₂ G ν ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]), Continuous ρ → ν ι ρ = 0 →
    ∀ᶠ k in atTop, ρ (d ^ p ^ k) = 1 := by
  have c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]}, Continuous ρ → Tendsto (fun k : ℕ => ρ d ^ p ^ k) atTop (𝓝 1) := fun {_ _ _ ρ} o => by
    simpa only [Function.comp_def, map_pow, map_one] using (o.tendsto 1).comp d2
  refine ⟨bc (limUnder atTop (logDifferenceQuotient p (Matrix.of fun _ _ : Unit => ((X.χ d : ℤ_[p]) : ℚ_[p])))) () (), fun ι _ _ ρ => bc (limUnder atTop (logDifferenceQuotient p (ρ d))), ⟨fun ρ e => ?_, fun ι κ _ _ _ _ ρ ρ' o o' => ⟨fun A e => ?_, fun r e => ?_⟩⟩, fun ι _ _ ρ o e m => ?_, fun ι _ _ ρ o z => ?_⟩
  · beta_reduce
    rw [show ρ d = .of fun _ _ => ((X.χ d : ℤ_[p]) : ℚ_[p]) from Matrix.ext fun _ _ => e d]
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
theorem exists_prime_power_fixes_level_homs (zd : ∀ w ν T, SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ w ν → CommutesWithFamily₂ G ν → SurfaceGroupOuterActions.IsInducedOperator ν T → K1 T) (O : Subgroup X.Q) (hO : IsOpenActionStableSubgroup O) : ∃ k, ∀ f : X.F, IsZeroExtendedHom O f → ∀ q, f (X.κ (d ^ p ^ k) q) = f q := by
  obtain ⟨w, ν, n, cm, z⟩ := eventually_pow_eq_one_of_log_eq_zero_any_weight d2 d3
  obtain ⟨T, o, -⟩ := SurfaceGroupOuterActions.inducedOperatorExists_holds p X w ν n
  obtain ⟨-, r, ρ, φ, tf, hm⟩ := (SurfaceGroupOuterActions.C.layerCohomology_holds.1 p X O).2 hO
  obtain ⟨-, -, -, -, -, inj, sp, -⟩ := SurfaceGroupOuterActions.C.layerCohomology_holds.2 p X _ ρ φ O tf hm
  have h0 : ∀ c, ν _ ρ *ᵥ c = 0 := fun c => inj (by
    rw [← o _ ρ φ tf c, zd w ν T n cm o O _ hO.1 ((sp _).1 ⟨c, rfl⟩)]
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
theorem mulAut_conj_range_normal {Q : Type} [Group Q] : (MulAut.conj : Q →* _).range.Normal := ⟨by
  rintro _ ⟨q, rfl⟩ x
  exact ⟨x q, by ext y; simp⟩⟩
attribute [local instance] mulAut_conj_range_normal
theorem centralizer_prime_power_fixes_homs_of_faithful {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E} (inj : Function.Injective X.κ) (zd : ∀ w ν T, SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ w ν → CommutesWithFamily₂ G ν → SurfaceGroupOuterActions.IsInducedOperator ν T → K1 T) {d : X.E}
    (h : X.κ d ∈ tzS MulAut.conj.range (G.map X.κ)) (O : Subgroup X.Q) (hO : IsOpenActionStableSubgroup O) : ∃ k, ∀ f : X.F, IsZeroExtendedHom O f → ∀ q, f (X.κ (d ^ p ^ k) q) = f q := by
  have cF : Continuous fun e : X.E => (X.κ e : X.Q → X.Q) := continuous_pi fun q => X.con.2.2.comp (Continuous.prodMk_left q)
  have t : Tendsto (fun k : ℕ => d ^ p ^ k) atTop (𝓝 1) := (cF.isClosedEmbedding (DFunLike.coe_injective.comp inj)).isInducing.tendsto_nhds_iff.2
    (tendsto_pi_nhds.2 fun q => by simpa only [Function.comp_def, map_one, MulAut.one_apply] using tendsto_action_prime_pow_nhds d q)
  refine exists_prime_power_fixes_level_homs t (fun g m => ?_) zd _ hO
  choose q hq using fun k => pow_mem h (p ^ k) _ ⟨g, m, rfl⟩
  have hj (k) : X.j (q k) = g * d ^ p ^ k * g⁻¹ * (d ^ p ^ k)⁻¹ := inj (by simp only [(X.inn 1 _).2.1, hq, map_mul, map_inv, map_pow])
  refine ⟨q, (X.con.1.isClosedEmbedding ((injective_iff_map_eq_one _).2 fun a h => ?_)).isInducing.tendsto_nhds_iff.2 ?_, fun k => by rw [hj]; group⟩
  · refine (NodalSurfaceGroup.malnormal_main p X.Q X.g _ _ X.pro (isProPSurfaceGroup_surfaceSystem_top X.sf)).2.2.2 a fun s => ?_
    have h2 : a * s * a⁻¹ = s := DFunLike.congr_fun ((X.inn 1 a).2.1.symm.trans (show _ = 1 by rw [h, map_one])) s
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  · simpa [Function.comp_def, hj] using ((t.const_mul g).mul_const g⁻¹).mul t.inv
theorem centralizerFiniteOrderOnHomology_of (fi : IrreducibleLayersFiniteIndex) (zd : CommutingOperatorKillsHomology) : CentralizerFiniteOrderOnHomology := by
  rintro p _ Q _ _ _ _ _ _ g a b _ hp hP sf n1 h2 E _ _ _ _ κ - - - - - - ck rfl - - - - - - gl c U ⟨cc, ce⟩ hU
  have he := endomorphismsEquicontinuous_of_proP hP sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have hS := isProPSurfaceGroup_surfaceSystem_top sf
  let N := similitudesTrivialModP p a b
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_similitudesTrivialModP p a b).isCompact
  have c1 : Continuous fun e : N => e.1.1.1 := Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have c2 : Continuous fun e : N => e.1.2 := continuous_snd.comp continuous_subtype_val
  have cF : Continuous fun e : N => (meF e.1.1.1 : Q → Q) := isEmbedding_meF.continuous.comp c1
  have hb (e : N) : NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp a) (tp b) (meK e.1.1) e.1.2 := (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 e.2.1
  have iF : Function.Injective fun e : N => (meF e.1.1.1 : Q → Q) := fun e f k => by
    have r : e.1.1 = f.1.1 := Units.ext (endomorphism_coe_injective k)
    exact Subtype.ext (Prod.ext r (Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hb e) (r ▸ hb f))))
  have : TotallyDisconnectedSpace N := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let χ : N →* ℤ_[p]ˣ := (MonoidHom.snd _ _).comp N.subtype
  let X : Fr p :=
    { Q := Q, E := N, g := g, a := a, b := b, j := ((MonoidHom.inl _ _).comp innerAutomorphismUnit).codRestrict _ (innerAutomorphismUnit_mem_similitudesTrivialModP p a b), κ := meK.comp ((MonoidHom.fst _ _).comp N.subtype), G := χ.ker
      χ := χ, odd := hp, pro := hP, sf := sf
      con := ⟨(continuous_innerAutomorphismUnit.prodMk continuous_const).subtype_mk _, c2, (continuous_meF_uncurry_of_equicontinuous he).comp (c1.prodMap continuous_id)⟩
      inn := fun e q => ⟨iF (funext fun x => by
        change meF e.1.1.1 q * x * (meF e.1.1.1 q)⁻¹ = meF e.1.1.1 (q * meF (e.1.1⁻¹).1 x * q⁻¹)
        rw [map_mul, map_mul, endomorphism_unit_apply_inv_apply, map_inv]), rfl, rfl⟩
      geo := ⟨inferInstance, isClosed_singleton.preimage c2, le_rfl, by
        choose e k using exists_meE_unit_eq_one_add_p_mul padicCharacterCoordinates_holds (similitudesLift_of_padicCharacterCoordinates padicCharacterCoordinates_holds) hP sf
        refine Infinite.of_injective (fun n : ℕ => (⟨χ (e n), e n, rfl⟩ : χ.range)) fun n m r => ?_
        have r1 : (e n).1.2.1 = (e m).1.2.1 := congrArg (fun x : χ.range => x.1.1) r
        rw [k, k, Nat.cast_inj, add_right_inj] at r1
        exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos r1⟩
      h2 := fun e => e.2.1
      sm := fun e => e.2.2
      op := ⟨1, fun u v h1 h2 => by
        obtain ⟨e, e1, e2⟩ := exists_similitude_lift padicCharacterCoordinates_holds (similitudesLift_of_padicCharacterCoordinates padicCharacterCoordinates_holds) hP sf u v 1 (by simpa using h1) (by simpa only [pow_one] using h2)
        exact ⟨e, e1, e2⟩⟩ }
  have lf (y : (meM Q)ˣ) (m : y ∈ trivialModPSubgroup p meK) : ∃ e : X.E, X.κ e = meK y := by
    obtain ⟨z, hz⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS (meK y)
    obtain ⟨z', hz'⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS (meK y⁻¹)
    rw [h2_action_iff_forall_om_comp_eq_mul] at hz hz'
    have u : z * z' = 1 := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (T := 1) ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l m u v => by
      rw [mul_assoc, ← hz' l m u v]
      refine Eq.trans ?_ (hz (l.comp (meK y⁻¹).toMonoidHom) (m.comp (meK y⁻¹).toMonoidHom) (u.comp (continuous_endomorphism_apply _)) (v.comp (continuous_endomorphism_apply _)))
      simp [om]) ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l m _ _ => (one_mul _).symm)
    exact ⟨⟨(y, .mkOfMulEqOne z z' u), hz, m⟩, rfl⟩
  have un (k : MulAut Q) (h : Continuous k) : ∃ y, meK y = k := ⟨unitOfContinuousMulAut k h (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv) h), rfl⟩
  let G : Subgroup X.E := κ.range.comap X.κ
  have jG : X.j.range ≤ G := by rintro _ ⟨q, rfl⟩; exact n1 ⟨q, rfl⟩
  have cG : IsClosed (G : Set X.E) := by
    convert (isCompact_range (continuous_pi fun q => ck.comp (Continuous.prodMk_left q))).isClosed.preimage cF using 1
    ext e
    exact exists_congr fun x => ⟨fun h => funext (DFunLike.congr_fun h), fun h => MulEquiv.ext (congrFun h)⟩
  have zk := zd p X G cG jG (fun e m => Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hb e) ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l k u v => ((h2 _ m).2 l k u v).trans (one_mul _).symm))) (by
    rw [← coe_image_map_kappa_eq_ka]
    refine fi p Q g a b κ.range hp hP sf n1 h2 _ (Subgroup.map_comap_le _ _) (conj_range_le_map_kappa jG) (fun h0 => ?_) gl
    rw [← Subgroup.index_comap] at h0
    have := Subgroup.quotient_finite_of_isOpen _ (isOpen_trivialModPSubgroup hP sf ck)
    refine (trivialModPSubgroup p κ).index_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le fun e m => ?_))
    obtain ⟨y, hy⟩ := un _ (h2 _ ⟨e, rfl⟩).1
    obtain ⟨x, hx⟩ := lf y fun l u q => by rw [hy]; exact m l u q
    exact ⟨x, ⟨e, (hx.trans hy).symm⟩, hx.trans hy⟩)
  obtain ⟨y, rfl⟩ := un c cc
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_trivialModPSubgroup (κ := meK) hP sf ((continuous_meF_uncurry_of_equicontinuous he).comp (Units.continuous_val.prodMap continuous_id)))
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (trivialModPSubgroup p meK).index_ne_zero_of_finite y
  obtain ⟨d, hd⟩ := lf _ m
  rw [map_pow] at hd
  obtain ⟨k, hk⟩ := centralizer_prime_power_fixes_homs_of_faithful (X := X) (d := d) (fun e f r => iF (funext fun q => (MulEquiv.congr_fun r q :))) zk (by
    rw [hd]
    refine pow_mem ?_ n
    rintro _ ⟨e, o, rfl⟩
    convert inv_mem (ce _ o) using 1; group) U (St_of_Cr (X := X) hU)
  refine ⟨n * p ^ k, mul_ne_zero n0.ne' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), fun l hl => funext fun q => ?_⟩
  have := hk l hl q
  rwa [map_pow, hd, ← pow_mul] at this
end ProPGrothendieck.IR
