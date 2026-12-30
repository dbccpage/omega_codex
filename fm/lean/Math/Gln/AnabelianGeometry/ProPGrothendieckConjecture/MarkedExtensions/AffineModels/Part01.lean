import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Centre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.CoverExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ProfiniteExtensionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.ConstantFieldCardinality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Levels

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SenTheoryCharts (Qb)
theorem QU_holds : PullbackAndPushout := by
  intro p _ g n X D B _ _ _ _ _ _ i r χ rs hχ k
  have : Pf (X.E × D) := {}
  let P := (X.M.π.toMonoidHom.comp (.fst X.E D)).eqLocus (i.toMonoidHom.comp (.snd X.E D))
  have := profinite_of_isClosed_subgroup P (isClosed_eq (X.M.π.continuous.comp continuous_fst) (i.continuous.comp continuous_snd))
  let f : P →* B := r.toMonoidHom.comp ((MonoidHom.snd X.E D).comp P.subtype)
  have fc : Continuous f := r.continuous.comp continuous_subtype_val.snd
  let κ : P →* MulAut X.F := (KernelConj X.M).comp ((MonoidHom.fst X.E D).comp P.subtype)
  obtain ⟨E, _, _, _, u, us, uk⟩ := exists_profinite_quotient_ker_eq (f.ker ⊓ κ.ker) inferInstance ((isClosed_singleton.preimage fc).inter (by
    rw [show (κ.ker.toSubmonoid : Set P) = ⋂ q, {e | κ e q = q} by ext e; simp [MulEquiv.ext_iff]]
    exact isClosed_iInter fun q => isClosed_eq (continuous_kernelConj_apply _ continuous_subtype_val.fst continuous_const) continuous_const))
  obtain ⟨π, e⟩ : ∃ π : E →* B, ∀ x, π (u x) = r x.1.2 := ⟨_, u.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv us) ⟨f, uk.le.trans inf_le_left⟩⟩
  let j : X.F →ₜ* P := ContinuousMonoidHom.mk ((X.M.j.toMonoidHom.prod (1 : X.F →* D)).codRestrict P fun q => ((X.M.ex _).2 ⟨q, rfl⟩).trans (map_one i).symm) ((X.M.j.continuous.prodMk continuous_const).subtype_mk _)
  have ji : Function.Injective (u.comp j) := (injective_iff_map_eq_one _).2 fun q h =>
    (cc_holds p g n _ X.M.S X.hy).2.2.2 ⊤ q (by simp) fun y _ => (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ((kernelConj_j_eq_conj X.M q).symm.trans (uk.le h).2) y)).symm
  have cj : ∀ x q, u (j (κ x q)) = u x * u (j q) * (u x)⁻¹ := fun x q => by
    rw [← map_inv u, ← map_mul, ← map_mul]; exact congrArg u (Subtype.ext (Prod.ext (j_kernelConj _ _ _) (show 1 = x.1.2 * 1 * x.1.2⁻¹ by simp)))
  have z : ∀ d, r d = 1 → ∃ x : P, x.1.2 = d ∧ u x = 1 := fun d h => (k d h).elim fun y a => ⟨⟨(y, d), a.1⟩, rfl, uk.ge ⟨h, MulEquiv.ext fun q => X.M.inj ((j_kernelConj _ _ _).trans (a.2 q).symm)⟩⟩
  refine ⟨E, _, _, ‹_›, ⟨X.M.S, u.comp j, ⟨π, (u.continuous.isClosedMap.isQuotientMap u.continuous us).continuous_iff.2 (fc.congr fun x => (e x).symm)⟩, ji, rs.forall.2 fun d =>
    (X.M.surj (i d)).elim fun y a => ⟨_, e ⟨(y, d), a⟩⟩, us.forall.2 fun x => ⟨fun h => ?_, by rintro ⟨q, h⟩; exact (congrArg π h).symm.trans ((e _).trans (map_one r))⟩, us.forall.2 fun x σ h => ?_⟩,
    rfl, fun d c => ⟨?_, fun ⟨y, a, b⟩ => ⟨u ⟨(y, d), a⟩, e _, fun q => (X.M.inj ((j_kernelConj _ y q).trans (b q).symm) ▸ cj ⟨(y, d), a⟩ q :)⟩⟩⟩
  · obtain ⟨y, a, b⟩ := z _ ((e x).symm.trans h)
    obtain ⟨q, c⟩ := (X.M.ex _).1 ((x * y⁻¹).2.trans (show i (x.1.2 * y.1.2⁻¹) = 1 by simp [a]))
    exact ⟨q, (congrArg u (Subtype.ext (Prod.ext c (show 1 = x.1.2 * y.1.2⁻¹ by simp [a])) : j q = x * y⁻¹)).trans (by simp [b])⟩
  · erw [show σ = κ x from funext fun q => ji ((h q).trans (cj x q).symm), show χ _ = X.χ (X.M.π x.1.1) from (congrArg χ (e x)).trans ((hχ _).trans (congrArg X.χ x.2.symm))]
    exact X.M.mark _ _ (j_kernelConj _ _)
  · rintro ⟨y, a, b⟩
    obtain ⟨x, rfl⟩ := us y
    obtain ⟨w, s, t⟩ := z (x.1.2⁻¹ * d) (by rw [map_mul, map_inv, ← e, inv_mul_eq_one]; exact a)
    refine ⟨(x * w).1.1, (x * w).2.trans (show i (x.1.2 * w.1.2) = _ by simp [s]), fun q => ?_⟩
    rw [show c q = κ (x * w) q from ji ((b q).trans (by rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun, cj, map_mul, t, mul_one]))]
    exact j_kernelConj _ _ _
section
variable (ga : GaussPoints₂) {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {x z : L} (ht : Transcendental K x) {O : ValuationSubring K} {R : ValuationSubring L} (gs : LiesOverGaussPoint O x R)
  (h : ∀ u ∈ K⟮x, z⟯, u ∈ R → ∃ f : K⟮x⟯[X], (∀ i, (f.coeff i).1 ∈ R) ∧ u = aeval z f)
include ga ht gs h
theorem gm_ind (P : Subring L) (h1 : ∀ a ∈ O, algebraMap K L a ∈ P) (h2 : x ∈ P) (h3 : z ∈ P) (h4 : ∀ f : K[X], R.valuation (aeval x f) = 1 → aeval x f ∈ P → (aeval x f)⁻¹ ∈ P) :
    ∀ u ∈ K⟮x, z⟯, u ∈ R → u ∈ P := fun u a b => by
  obtain ⟨g1, g2, -⟩ := (ga K L x ht O).2 R gs
  have k : ∀ f : K[X], aeval x f ∈ R → aeval x f ∈ P := fun f m => aeval_eq_sum_range (p := f) x ▸ sum_mem fun i _ => Algebra.smul_def (f.coeff i) (x ^ i) ▸ mul_mem (h1 _ ((g1 f).1.1 m i)) (pow_mem h2 i)
  obtain ⟨f, c, rfl⟩ := h u a b
  refine aeval_eq_sum_range (p := f) z ▸ sum_mem fun i _ => mul_mem (show (f.coeff i).1 ∈ P from ?_) (pow_mem h3 i)
  obtain ⟨s, t, d, e, w⟩ := g2 _ (f.coeff i).2 (c i)
  exact w ▸ div_eq_mul_inv (aeval x s) _ ▸ mul_mem (k s d) (h4 t e (k t ((R.valuation_le_one_iff _).1 e.le)))
theorem gm_eq {R' : ValuationSubring L} (gs' : LiesOverGaussPoint O x R') (m : z ∈ R') : ∀ u ∈ K⟮x, z⟯, u ∈ R → u ∈ R' :=
  gm_ind ga ht gs h R'.toSubring (fun a => (gs'.1 a).2) ((R'.valuation_le_one_iff _).1 (by simpa using (gs'.2 0 (zero_mem _)).le)) m fun f e _ => (R'.valuation_le_one_iff _).1 (by
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 fun l => ((((ga K L x ht O).2 R gs).1 f).2.2 ((((ga K L x ht O).2 R' gs').1 f).2.1 l)).ne e))
theorem valuation_sub_lt_one_of_isInertiaMap_adjoin (m : z ∈ R) (τ : L →+* L) (s : K → K) (e : ∀ a, τ (algebraMap K L a) = algebraMap K L (s a)) (i : IsInertiaMap O s) (tx : τ x = x) (tz : τ z = z) :
    ∀ u ∈ K⟮x, z⟯, u ∈ R → R.valuation (τ u - u) < 1 := fun u a b => by
  have v := R.valuation_le_one_iff
  refine (gm_ind ga ht gs h ⟨⟨⟨⟨{u | u ∈ R ∧ R.valuation (τ u - u) < 1}, fun {a b} s t => ⟨mul_mem s.1 t.1, ?_⟩⟩, one_mem _, by simp⟩, fun {a b} s t => ⟨add_mem s.1 t.1, ?_⟩, zero_mem _, by simp⟩,
    fun {a} s => ⟨neg_mem s.1, by rw [map_neg, neg_sub_neg, Valuation.map_sub_swap]; exact s.2⟩⟩ (fun a m => ⟨(gs.1 a).2 m, ?_⟩) ⟨(v _).1 (by simpa using (gs.2 0 (zero_mem _)).le), by simp [tx]⟩ ⟨m, by simp [tz]⟩
    (fun f c d => ⟨(v _).1 (by simp [c]), ?_⟩) u a b).2
  · rw [show τ (a * b) - a * b = (τ a - a) * (τ b - b + b) + (τ b - b) * a by rw [map_mul]; ring]
    exact R.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le s.2 (R.valuation.map_add_le t.2.le ((v _).2 t.1))) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le t.2 ((v _).2 s.1))
  · rw [map_add, add_sub_add_comm]; exact R.valuation.map_add_lt s.2 t.2
  · rw [e, ← map_sub, ← aeval_C x]
    exact (((ga K L x ht O).2 R gs).1 _).2.2 fun k => by rw [coeff_C]; split_ifs; exacts [i a m, by simp]
  · generalize aeval x f = w at c d
    have w0 : w ≠ 0 := by rintro rfl; simp at c
    rw [map_inv₀, inv_sub_inv ((map_ne_zero τ).2 w0) w0, map_div₀, map_mul, R.valuation.map_eq_of_sub_lt (d.2.trans_eq c.symm), c, one_mul, div_one, Valuation.map_sub_swap]; exact d.2
end
theorem inertiaLiftsToCentralizer_of_gaussPoints (ga : GaussPoints₂) (gu : PowerBasisAtGaussPoints) (ug : UniqueGaussPointNoInertia) : InertiaLiftsToCentralizer := by
  intro p _ Y k _ _ _ T hT x y B hB ht xy
  classical
  have hx : x ∈ fx k T.af ⊤ := xy ▸ subset_adjoin _ _ (by simp)
  have hy : y ∈ fx k T.af ⊤ := xy ▸ subset_adjoin _ _ (by simp)
  obtain ⟨c, hc⟩ := ug p Y k T hT x hx ht
  obtain ⟨M, i, i1, rfl, -⟩ := SurfaceActionWeightCriterion.towerLevelFields_holds p Y k T hT x hx ht ⊤
  obtain ⟨c', hc'⟩ := gu k T.KK _ ht y (by
    obtain ⟨w, rfl⟩ := i1.ge hy
    exact (Algebra.IsIntegral.isIntegral (R := RatFunc k) w).isAlgebraic.ringHom_of_comp_eq ((i.toRingHom.comp (algebraMap (RatFunc k) M.F)).codRestrict _ fun u => by
      have k : ∀ f : k[X], i (algebraMap (RatFunc k) _ (algebraMap _ _ f)) ∈ k⟮i M.x⟯ := fun f => by
        rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algebraMap_apply, ← aeval_algHom_apply]
        exact algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
      rw [← u.num_div_denom, map_div₀]; exact div_mem (k _) (k _)) i.toRingHom (RingHom.injective _) rfl)
  generalize i M.x = x at *
  refine ⟨c ∪ c', fun O m L _ _ _ s τ κ hi ov => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at m
  obtain ⟨R, gs⟩ := (ga k _ x ht O).1
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
  let F := Subfield.closure (Set.range (algebraMap k T.KK ∘ algebraMap L k) ∪ B)
  have : Algebra.IsAlgebraic F T.KK := by
    have := tower_isGalois_fixedField_top T
    refine SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure (fx k T.af ⊤) fun z => (xy.ge.trans (adjoin_le_iff (T := (algebraicClosure F T.KK).toSubfield.toIntermediateField fun a => mem_algebraicClosure_iff.2
      ((Algebra.IsAlgebraic.isAlgebraic (R := L) a).ringHom_of_comp_eq (((algebraMap k T.KK).comp (algebraMap L k)).codRestrict F fun b => Subfield.subset_closure (.inl ⟨b, rfl⟩)) _
        (RingHom.injective _) rfl)).2 fun w h => (algebraicClosure F T.KK).algebraMap_mem ⟨w, Subfield.subset_closure (.inr (hB ▸ h))⟩)) z.2
  have := SurfaceActionWeightCriterion.isGalois_fixedField_top F T.KK
  set E := fixedField (⊤ : Subgroup (T.KK ≃ₐ[F] T.KK))
  have bx : ∀ z ∈ B, z ∈ fx k T.af ⊤ := fun z h => xy ▸ subset_adjoin _ _ (hB.le h)
  have fe (σ : RingAut T.KK) (h : ∀ b, σ (algebraMap k _ (algebraMap L k b)) = algebraMap k _ (algebraMap L k b)) (h' : ∀ z ∈ B, σ z = z) (z : E) : σ z = z := (mem_fixedField_iff _ _).1 z.2
    (AlgEquiv.ofRingEquiv (f := σ) fun a => (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id _))).2 (by rintro _ (⟨b, rfl⟩ | m); exacts [h b, h' _ m]) a.2) trivial
  obtain ⟨t, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R ((fx k T.af ⊤).toSubfield.toIntermediateField (K := E) fun z => (tower_mem_fixedField_top_iff T _).2 fun d => fe _ (fun _ => T.lin.1 d _) (fun a m => (tower_mem_fixedField_top_iff T a).1 (bx a m) d) z)
    (AlgEquiv.ofRingEquiv (f := τ) (fe τ (fun b => by rw [ov.1, s.commutes]) ov.2.2)) fun u a => valuation_sub_lt_one_of_isInertiaMap_adjoin ga ht gs (hc' O R m.2 gs).2 (hc' O R m.2 gs).1 τ s ov.1 hi
      (ov.2.2 _ (hB.ge (.inl rfl))) (ov.2.2 _ (hB.ge (.inr rfl))) u (xy.ge a)
  obtain ⟨q, -, hq⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (τ⁻¹ * (t : RingAut T.KK)) fun z h => (congrArg τ.symm (t2 z ((tower_mem_fixedField_iff T _ z).2 h))).trans (τ.symm_apply_apply z)
  have e (z) : t z = τ (T.af q z) := by rw [hq]; exact (τ.apply_symm_apply _).symm
  refine ⟨t, fun a => (t2 _ (IntermediateField.algebraMap_mem (fx k T.af ⊤) a)).trans (ov.1 a), fun d z => ?_, fun z h => (t2 _ (bx z h)).trans (ov.2.2 z h)⟩
  have c : ∀ z, T.af (κ (q * d * q⁻¹)) (t z) = t (T.af d z) := fun z => by
    rw [e, e, ← ov.2.1, ← RingAut.mul_apply (T.af (q * d * q⁻¹)), ← map_mul, ← RingAut.mul_apply (T.af q), ← map_mul, inv_mul_cancel_right]
  have hd := (hc O R m.1 gs d).1
  refine (c z).symm.trans (congrArg (T.af · _) (inv_mul_eq_one.1 ((hc O R m.1 gs _).2 fun w n => ?_)).symm)
  obtain ⟨z, rfl⟩ := t.surjective w
  have zm := (MarkedExtensions₂.B.apply_mem_iff_of_valuation_sub_pow_lt_one one_ne_zero (by simpa using t1) z).1 n
  rw [← SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_kp hd, map_sub, ← RingAut.mul_apply, ← map_mul, MulAut.one_apply, mul_inv_cancel_left, c, ← sub_sub_sub_cancel_right _ _ (T.af d z), ← map_sub]
  exact R.valuation.map_sub_lt (t1 _ ((hd z).2 zm)) ((SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_kp hd).2 (t1 z zm))
end ProPGrothendieck.MarkedExtensions₂.M
