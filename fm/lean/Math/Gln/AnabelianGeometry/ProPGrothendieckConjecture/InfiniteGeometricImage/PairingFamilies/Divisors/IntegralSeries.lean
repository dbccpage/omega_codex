import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Divisors.Lemmas

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C MvPowerSeries Module Submodule
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U F : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ χ' : U →* SurfacePowerSeriesRing p h} {y : U}
variable (u : IsUniversalSurfaceCharacter x χ)
include u
set_option maxHeartbeats 800000 in
theorem exists_smul_mem_boundariesOnSubmodule_sup (kp : PrimitivesFromValuesAndPairing) (ks : SaturatedFamilies₂) (m : y.1 ∈ F) (n : χ y ≠ 1) (k0 : HoldsOffThinSet fun ψ => sat (Kf F U) ψ = Kf F U ψ) (nd : HoldsOffThinSet fun ψ => VertexPerpFamily F U ψ ⊓ pp (VertexPerpFamily F U) ψ = TwistedCoboundaries ψ) : ∃ (e : SurfacePowerSeriesRing p h →+* Br p U) (χ' : U →* SurfacePowerSeriesRing p h), Continuous e ∧ e.toMonoidHom.comp χ = uc p U ∧ Function.Injective e ∧ χ' * χ = 1 ∧ Continuous χ' ∧
    (∀ S ∈ ProjectorPolarDivisors (VertexPerpFamily F U), ∀ a : SurfacePowerSeriesRing p h, (∀ c ∈ ContinuousTwistedCocycles χ, a • c ∈ boundariesOnSubmodule (F.subgroupOf U) y χ ⊔ boundariesOrthogonal (F.subgroupOf U) y χ χ') → ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ∈ S → vl Ψ (e a) = 0) ∧ ∃ Φ : ContinuousCharacterPoint p U, IsGenericPointOf Set.univ Φ.1 ∧ ContinuousTwistedCocycles (inverseCharacterHom Φ.1) ≤ vs ((vl Φ).comp e) (ContinuousTwistedCocycles χ') ∧ VertexPerpFamily F U Φ.1 = pq Φ.1 (Kf F U (inverseCharacterHom Φ.1)) ∧
      VertexPerpFamily F U Φ.1 ≤ vs ((vl Φ).comp e) (boundariesOrthogonal (F.subgroupOf U) y χ χ') ∧ ∀ W ≤ ContinuousTwistedCocycles χ, VertexPerpFamily F U Φ.1 ≤ vs ((vl Φ).comp e) W → ∃ a : SurfacePowerSeriesRing p h, a ≠ 0 ∧ ∀ c ∈ ContinuousTwistedCocycles χ, a • c ∈ boundariesOnSubmodule (F.subgroupOf U) y χ ⊔ W := by
  have ub := ub_of_uv (proP_surfaceGroup Y) u
  have := ub.1
  have : IsDomain (SurfacePowerSeriesRing p h) := NoZeroDivisors.to_isDomain _
  have : CompactSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  obtain ⟨-, ⟨_, -⟩, gp, -⟩ := boundedRingNoetherianFactorial_holds p U (fv_holds₂ ub)
  obtain ⟨e, ce, he⟩ := exists_continuous_ringHom_comp_eq ub (fv_holds₂ ub) (θ := uc p U) continuous_id one_mem_finiteOrderCharacters_point fun _ _ => (mul_one _).symm
  obtain ⟨T, hT⟩ := g2_ext ub ce he (MvPowerSeries.map (algebraMap ℤ_[p] (PadicAlgCl p))) fun a => map_C _ a
  have ie : Function.Injective e := fun a b o => MvPowerSeries.ext fun d => FaithfulSMul.algebraMap_injective ℤ_[p] (PadicAlgCl p) (congrArg (coeff d) ((hT a).symm.trans ((congrArg T o).trans (hT b))))
  obtain ⟨ι, cι, hι⟩ := exists_continuous_eval_mvPowerSeries (fun i => χ (x i)⁻¹ - 1) fun i => by simpa [u.2.2.2, sub_eq_zero] using congrArg constantCoeff (map_mul χ (x i)⁻¹ (x i)).symm
  obtain ⟨χ', e'⟩ : ∃ χ', χ' = ι.toMonoidHom.comp χ := ⟨_, rfl⟩
  have c' : Continuous χ' := e' ▸ cι.comp u.2.2.1
  have k : χ' * χ = 1 := MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub (χ' * χ).ker (isClosed_eq (c'.mul u.2.2.1) continuous_const) fun i => show χ' _ * χ _ = 1 by
    rw [show χ' (x i) = χ (x i)⁻¹ by simp [e', u.2.2.2, hι], ← map_mul, inv_mul_cancel, map_one])
  obtain ⟨κ, pr⟩ := pairing_integral_series_eq_zero_iff u k
  let ev := fun Ψ : ContinuousCharacterPoint p U => (vl Ψ).comp e
  have cv : ∀ Ψ, Continuous (ev Ψ) := fun Ψ => (continuous_boundedFunctionRing_value Ψ).comp ce
  have v1 : ∀ Ψ, Ψ.1 = (ev Ψ).toMonoidHom.comp χ := fun Ψ => (congrArg ((vl Ψ).toMonoidHom.comp ·) he).symm
  have v2 : ∀ Ψ, inverseCharacterHom Ψ.1 = (ev Ψ).toMonoidHom.comp χ' := fun Ψ => (eq_inverseChar_of_mul_eq_one (by rw [v1 Ψ]; exact MonoidHom.ext fun s => (map_mul (ev Ψ) _ _).symm.trans ((congrArg _ (DFunLike.congr_fun k s)).trans (map_one _)))).symm
  have zc : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (f : SurfacePowerSeriesRing p h →+* R) {θ : U →* SurfacePowerSeriesRing p h}, Continuous f → ∀ c ∈ ContinuousTwistedCocycles θ, f ∘ c ∈ ContinuousTwistedCocycles (f.toMonoidHom.comp θ) := fun f _ a c b =>
    mem_Zc_iff_continuous_cocycle.2 ⟨a.comp (mem_Zc_iff_continuous_cocycle.1 b).1, by simp [(mem_Zc_iff_continuous_cocycle.1 b).2]⟩
  have fi : ∀ θ : U →* SurfacePowerSeriesRing p h, Module.Finite (SurfacePowerSeriesRing p h) (ContinuousTwistedCocycles θ) := fun θ => finite_of_comp_eq_zero_imp x fun s a b => funext (mem_closed_subgroup_of_generators_mem₄ ub ⟨⟨⟨{z | s z = 0}, fun c d => by rw [Set.mem_ofPred, (mem_Zc_iff_continuous_cocycle.1 a).2, c, d, mul_zero, add_zero]⟩, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 a).2⟩, fun {z} c => by
    simpa [twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 a).2, show s z = 0 from c] using ((mem_Zc_iff_continuous_cocycle.1 a).2 z⁻¹ z).symm⟩ (isClosed_eq (mem_Zc_iff_continuous_cocycle.1 a).1 continuous_const) (congrFun b))
  have z1 : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 = vs (ev Ψ) (ContinuousTwistedCocycles χ) := fun Ψ a => by rw [v1 Ψ] at a; exact (congrArg ContinuousTwistedCocycles (v1 Ψ)).trans (cocycles_eq_g3Z_and_finrank Y.odd (proP_surfaceGroup Y) u (cv Ψ) a).1
  have ny : HoldsOffThinSet fun ψ : Pt p U => ψ y ≠ 1 := holdsOffThinSubset_mono (th_vl_ne_zero ((map_ne_zero_iff e ie).2 (sub_ne_zero.2 n))) fun ψ _ c a z => a c (by simpa [sub_eq_zero, ev] using (DFunLike.congr_fun (v1 ⟨ψ, c⟩) y).symm.trans z)
  have ky : ∀ θ : U →* SurfacePowerSeriesRing p h, HoldsOffThinSet fun ψ => ∀ c ω, ω = (ev ⟨ψ, c⟩).toMonoidHom.comp θ → ω y ≠ 1 → ContinuousTwistedCocycles ω ≤ vs (ev ⟨ψ, c⟩) (ContinuousTwistedCocycles θ) → Kf F U ω ≤ vs (ev ⟨ψ, c⟩) (boundariesOnSubmodule (F.subgroupOf U) y θ) := fun θ => by
    obtain ⟨d, d0, w⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (ContinuousTwistedCocycles θ) (divisorLinearMap (F.subgroupOf U) y θ)
    refine holdsOffThinSubset_mono (th_vl_ne_zero ((map_ne_zero_iff e ie).2 d0)) fun ψ _ _ a c ω b o l => ?_
    rw [g2_kf m o, w _ (a c) (divisorLinearMap _ y ω) fun s _ => funext fun f => by simp [divisorLinearMap, b]]
    exact inf_le_inf_right _ l
  obtain ⟨d, pl⟩ := u_as' (exists_layerProperties_of_isOpen kp ks) Y U u.1
  have bk : ∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ Kf F U ψ := fun ψ c => span_le.2 (by rintro _ rfl; exact subset_span ⟨character_sub_one_mem_Zc c, 1, by simp⟩)
  have : IsNoetherianRing (Br p U) := (boundedRingNoetherianFactorial_holds p U (fv_holds₂ ub)).1
  have : Module.Finite (Br p U) (CocycleSectionsAlongFamily (uc p U)) := finite_of_comp_eq_zero_imp x fun s a b => funext fun z => VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => let ⟨α, w, _⟩ := exists_foxVector Y.odd (proP_surfaceGroup Y) u z
    (w _ _ (cv Ψ) _ (v1 Ψ ▸ mem_zs_uc_iff.1 a Ψ)).trans (Finset.sum_eq_zero fun i _ => by simp [show s (x i) = 0 from congrFun b i])
  obtain ⟨p1, p2, p3, r, rd, p4, p5, -⟩ := pl.st _ (sat_sat₂ bk)
  have sa : ∀ (M : Fa p U), ∀ c ∈ ContinuousTwistedCocycles χ, (HoldsOffThinSet fun ψ => ∀ o, ev ⟨ψ, o⟩ ∘ c ∈ M ψ) → ∀ Ψ, ev Ψ ∘ c ∈ sat M Ψ.1 := fun M c a b Ψ => (sat_eq_coboundaries_sup_vs Ψ).ge (mem_sup_right (comp_mem_valueSpan _ (s := e ∘ c) (mem_sc_iff.2 ⟨mem_zs_uc_iff.2 fun Ψ => v1 Ψ ▸ zc _ (cv Ψ) c a, b⟩)))
  have yv : ∀ Ψ (θ : U →* SurfacePowerSeriesRing p h) ω, ω = (ev Ψ).toMonoidHom.comp θ → ω y ≠ 1 → ∀ c ∈ boundariesOnSubmodule (F.subgroupOf U) y θ, ev Ψ ∘ c ∈ Kf F U ω := by
    rintro Ψ θ _ rfl o c a
    exact (g2_kf m o).ge ⟨zc _ (cv Ψ) c a.1, g2_t.2 fun f b => by simpa using congrArg (ev Ψ) (g2_t.1 a.2 f b)⟩
  have iy : ∀ ψ : Pt p U, ψ y ≠ 1 → inverseCharacterHom ψ y ≠ 1 := fun ψ a b => a (by simpa [b] using DFunLike.congr_fun (inverseChar_mul_self ψ) y)
  have z2 : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 y ≠ 1 → ContinuousTwistedCocycles (inverseCharacterHom Ψ.1) ≤ vs (ev Ψ) (ContinuousTwistedCocycles χ') := fun Ψ a => by
    have b := iy _ a
    rw [v2, e'] at b ⊢
    exact (cocycles_eq_g3Z_and_finrank Y.odd (proP_surfaceGroup Y) u (e := (ev Ψ).comp ι) ((cv Ψ).comp cι) fun z => b (DFunLike.congr_fun z y)).1.trans_le (span_le.2 (by rintro _ ⟨c, w, rfl⟩; exact comp_mem_valueSpan _ (zc ι cι c w)))
  obtain ⟨Φ, gΦ⟩ := gp ⊥ Ideal.isPrime_bot
  replace gΦ := (RingHom.injective_iff_ker_eq_bot _).2 gΦ
  have g := (Gp_univ_iff_value_injective.2 gΦ).2.2
  have iv : Function.Injective (ev Φ) := gΦ.comp ie
  have ne : ∀ ψ : Pt p U, ψ y ≠ 1 → ψ ≠ 1 := fun ψ a b => a (DFunLike.congr_fun b y)
  replace p1 : pp (VertexPerpFamily F U) = _ := p1
  rw [p1] at nd
  replace pr := fun Ψ v a c b => pr _ (cv Ψ) _ _ (v1 Ψ) (v2 Ψ) v a c b (matrixBilinForm (fun i j => ev Ψ (κ i j)) x v c) (by simp [matrixBilinForm])
  have y1 : ∀ Ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ev Ψ ∘ c ∈ ContinuousTwistedCocycles Ψ.1 := fun Ψ c a => (congrArg ContinuousTwistedCocycles (v1 Ψ)).ge (zc _ (cv Ψ) c a)
  have y2 : ∀ Ψ, ∀ c ∈ ContinuousTwistedCocycles χ', ev Ψ ∘ c ∈ ContinuousTwistedCocycles (inverseCharacterHom Ψ.1) := fun Ψ c a => (congrArg ContinuousTwistedCocycles (v2 Ψ)).ge (zc _ (cv Ψ) c a)
  have w1 : ∀ s, inverseCharacterHom Φ.1 s * Φ.1 s = 1 := DFunLike.congr_fun (inverseChar_mul_self Φ.1)
  have w2 : ∀ s, Φ.1 s = ev Φ (χ s) := DFunLike.congr_fun (v1 Φ)
  have mM : boundariesOrthogonal (F.subgroupOf U) y χ χ' = ContinuousTwistedCocycles χ ⊓ LinearMap.ker (.pi fun v : boundariesOnSubmodule (F.subgroupOf U) y χ' => matrixBilinForm κ x v.1) := Submodule.ext fun c => and_congr_right fun a => ⟨fun w => funext fun v => iv (by
    obtain ⟨b, b1, b2⟩ := w _ v.2
    exact ((matrixForm_map_ringHom _ κ x _ c).symm.trans ((pr Φ _ (y2 Φ _ v.2.1) _ (y1 Φ c a)).2 (ev Φ ∘ b) ⟨(cv Φ).comp b1, fun s t => by rw [w1]; simp [b2, w2]⟩)).trans (map_zero _).symm), fun w v o => by
    obtain ⟨b, ⟨b1, b2⟩, b3⟩ := (pr Φ _ (y2 Φ v o.1) _ (y1 Φ c a)).1 ((matrixForm_map_ringHom _ κ x v c).trans ((congrArg _ (congrFun w ⟨v, o⟩)).trans (map_zero _)))
    simp only [w1, one_mul, Function.comp_apply] at b2
    simp only [w2, ← map_mul] at b2
    have b0 : b 1 = 0 := by simpa [twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 a).2] using b2 1 1
    choose b' hb using mem_closed_subgroup_of_generators_mem₄ ub ⟨⟨⟨{s | b s ∈ (ev Φ).range}, fun s t => by rw [Set.mem_ofPred, b2]; exact add_mem (add_mem s t) ⟨_, rfl⟩⟩, by rw [Set.mem_ofPred, b0]; exact zero_mem _⟩, fun {s} o =>
      by rw [Set.mem_ofPred, show b s⁻¹ = -b s - ev Φ (v s * χ s * c s⁻¹) by have := b2 s s⁻¹; rw [mul_inv_cancel, b0] at this; linear_combination -this]; exact sub_mem (neg_mem o) ⟨_, rfl⟩⟩ ((isCompact_range (cv Φ)).isClosed.preimage b1) fun i => ⟨0, (map_zero _).trans (congrFun b3 i).symm⟩
    exact ⟨b', ((cv Φ).isClosedEmbedding iv).isInducing.continuous_iff.2 (b1.congr fun s => (hb s).symm), fun s t => iv (by rw [map_add, map_add, hb, hb, hb, b2])⟩⟩
  have sy : ∀ c ∈ boundariesOnSubmodule (F.subgroupOf U) y χ, ∀ Ψ, ev Ψ ∘ c ∈ sat (Kf F U) Ψ.1 := fun s a => sa (Kf F U) s a.1 (holdsOffThinSubset_mono ny fun ψ _ _ b o => yv ⟨ψ, o⟩ χ ψ (v1 ⟨ψ, o⟩) b s a)
  have sm : ∀ c ∈ boundariesOrthogonal (F.subgroupOf U) y χ χ', ∀ Ψ, ev Ψ ∘ c ∈ VertexPerpFamily F U Ψ.1 := fun t a => sa (fun ψ => ⨅ ω, ⨅ _ : ω * ψ = 1, pq ψ (sat (Kf F U) ω)) t a.1 (holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain ny (ky χ')) (th_inverseChar pl.bf (holdsOffThinSet_saturation_le bk))) fun ψ _ _ b o =>
    (mem_iInf _).2 fun ω => (mem_iInf _).2 fun z => by
      obtain rfl := eq_inverseChar_of_mul_eq_one z
      have q : vs (ev ⟨ψ, o⟩) (boundariesOnSubmodule (F.subgroupOf U) y χ') ≤ LinearMap.ker ((matrixBilinForm (fun i j => ev ⟨ψ, o⟩ (κ i j)) x).flip (ev ⟨ψ, o⟩ ∘ t)) := span_le.2 (by
        rintro _ ⟨s, q, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, matrixForm_map_ringHom, show matrixBilinForm κ x s t = 0 from congrFun (mM.le a).2 ⟨s, q⟩, map_zero])
      refine (mem_pq_iff z).2 ⟨y1 ⟨ψ, o⟩ t a.1, fun v w => ?_⟩
      obtain ⟨r, w, -⟩ := (pr ⟨ψ, o⟩ v ((coboundaries_le_and_le_cocycles_of_sat_eq (sat_sat₂ bk) (continuous_of_mul_eq_one z o)).2 w) _ (y1 ⟨ψ, o⟩ t a.1)).1 (LinearMap.mem_ker.1 (q (b.1.2 o _ (v2 ⟨ψ, o⟩) (iy ψ b.1.1) (z2 ⟨ψ, o⟩ b.1.1) (b.2 w))))
      exact ⟨r, w⟩)
  have n2 := ne Φ.1 (g _ ny)
  refine ⟨e, χ', ce, he, ie, k, c', fun S o a w => g2_s u pl p2 o fun Ψ n1 a0 => (z1 Ψ n1).trans_le (span_le.2 ?_), Φ, Gp_univ_iff_value_injective.2 gΦ, z2 Φ (g _ ny), (g _ p3 _ (inverseChar_mul_self _)).trans (congrArg _ (g _ (th_inverseChar pl.bf k0))), fun c o => ?_, fun W le w => ?_⟩
  · rintro _ ⟨c, o, rfl⟩
    obtain ⟨s, s1, t, t1, q⟩ := mem_sup.1 (w c o)
    refine (smul_mem_iff _ a0).1 (Set.mem_of_eq_of_mem (funext fun z => ?_) (add_mem (mem_sup_left ((congrFun p1 _).ge (sy s s1 Ψ))) (mem_sup_right (sm t t1 Ψ))))
    exact (map_mul (ev Ψ) a (c z)).symm.trans ((congrArg (ev Ψ) (congrFun q z).symm).trans (map_add (ev Ψ) (s z) (t z)))
  · obtain ⟨d, d0, w⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (ContinuousTwistedCocycles χ) (.pi fun v : boundariesOnSubmodule (F.subgroupOf U) y χ' => matrixBilinForm κ x v.1)
    obtain ⟨o1, o2⟩ := (mem_pq_iff (inverseChar_mul_self _)).1 ((g _ p3 _ (inverseChar_mul_self _)).le o)
    rw [mM, w _ ((map_ne_zero_iff _ iv).2 d0) (.pi fun v => matrixBilinForm (fun i j => ev Φ (κ i j)) x (ev Φ ∘ v.1)) fun s _ => funext fun v => matrixForm_map_ringHom _ κ x _ s]
    exact ⟨(z1 Φ n2).le o1, funext fun v => (o2 _ ((g _ (th_inverseChar pl.bf k0)).ge (yv Φ _ _ (v2 Φ) (iy _ (g _ ny)) _ v.2))).elim (pr Φ _ (y2 Φ _ v.2.1) c o1).2⟩
  exact g2_rk iv (sup_le inf_le_left le) ((z1 Φ n2).ge.trans (((le_sup_and_inf_eq_of_finrank_complementary (pl.dz _ Φ.2 n2) (g2_b1 n2) (coboundaries_le_and_le_cocycles_of_sat_eq p2 Φ.2) (coboundaries_le_and_le_cocycles_of_sat_eq (sat_sat₂ bk) Φ.2) rd).2 (g _ p5) (g _ p4) (g _ nd)).trans
    (sup_le (w.trans (vs_mono₂ _ le_sup_right)) ((g _ k0).le.trans ((g _ (ky χ) Φ.2 _ (v1 Φ) (g _ ny) (z1 Φ n2).le).trans (vs_mono₂ _ le_sup_left))))))
end ProPGrothendieck.SO.U
