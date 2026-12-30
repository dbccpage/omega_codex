import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part04.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part04.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Polynomial IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers.V
open AbsoluteGrothendieck.L0 (Qb)
theorem cm_of (ti : P.OrdinaryIndexIsPrimePower) (kd : P.DiscOfPole) : X.CurveMembersProperty := by
  classical
  intro p hp p2 H
  have : Fact p.Prime := ⟨hp⟩
  have := hp.two_le
  obtain ⟨κ, _, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : CharZero κ), IsAlgClosed κ ∧ Algebra.IsAlgebraic ℚ κ := ⟨AlgebraicClosure ℚ, _, inferInstance, inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨ι⟩ : Nonempty (κ →+* Qb p) := ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] Qb p).toRingHom⟩
  obtain ⟨γ, te, hq⟩ := v1_holds p p2
  obtain ⟨B, b1, b2, br⟩ : ∃ B : Finset κ, B.card = 2 * p + 1 ∧ 0 ∉ B ∧ vf p γ.1 = ∏ b ∈ B, (X - C (ι b)) := by
    obtain ⟨n, n0, e⟩ := te
    let _ := ι.toAlgebra
    obtain ⟨c, q⟩ := minpoly.mem_range_of_degree_eq_one κ γ.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible
      ⟨X ^ p ^ n - X, monic_X_pow_sub (degree_X.trans_lt (Nat.one_lt_cast.2 (Nat.one_lt_pow n0 hp.one_lt))), by simp [e]⟩))
    obtain ⟨s, z⟩ := separable_and_eval_zero_ne_zero_of_ordinaryHyperelliptic (vf_isMonicOfDegree_two_mul_add_one γ).2 hq
    rw [map_hyperellipticFamilyPolynomial, show (unitBallValuationSubring₂ p).subtype γ = ι c from q.symm, ← map_hyperellipticFamilyPolynomial] at s z
    refine ⟨⟨_, nodup_roots ((separable_map ι).1 s)⟩, IsAlgClosed.card_roots_eq_natDegree.trans (vf_isMonicOfDegree_two_mul_add_one c).1, fun o => z (by rw [← map_zero ι, eval_map_apply, (isRoot_of_mem_roots o).eq_zero]), ?_⟩
    rw [← show ι c = γ.1 from q, ← map_hyperellipticFamilyPolynomial]
    exact (congrArg (Polynomial.map ι) ((IsAlgClosed.splits _).eq_prod_roots_of_monic (vf_isMonicOfDegree_two_mul_add_one c).2)).trans (by simp [Polynomial.map_multiset_prod, Finset.prod])
  obtain ⟨Y, T, s, y, hg, auxiliaryFullCondition, ts, ey, xy⟩ : ∃ (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover κ Y.Q) (s y : T.KK), Y.g = p ∧ T.IsFreeOnPlacesWithGenus Y.g ∧ Transcendental κ s ∧ y ^ 2 = ∏ b ∈ B, (s - algebraMap _ _ b) ∧ κ⟮s, y⟯ = fx κ T.af ⊤ := by
    obtain ⟨M, _, _, x, y, gn, -, e, tp, -, e1, -⟩ := openImage_hq_holds κ _ B b1 b2
    obtain ⟨Y, T, g, auxiliaryFullCondition, ⟨μ⟩⟩ := SurfaceZariskiDensity.exists_tower_algEquiv_of_two_le_genus ⟨ι⟩ M p2 (by omega) gn
    let i : M →ₐ[κ] T.KK := (fx κ T.af ⊤).val.comp μ.toAlgHom
    refine ⟨Y, T, i x, i y, g, Eq.subst (motive := T.IsFreeOnPlacesWithGenus) g.symm auxiliaryFullCondition, fun o => e1.1 ((isAlgebraic_algHom_iff i i.injective).1 o), by simpa using congrArg i e, ?_⟩
    rw [← Set.image_pair, ← adjoin_map, tp]
    ext z
    exact ⟨fun ⟨w, _, h⟩ => h ▸ (μ w).2, fun h => ⟨μ.symm ⟨z, h⟩, trivial, congrArg Subtype.val (μ.apply_symm_apply _)⟩⟩
  have lf := (SurfaceZariskiDensity.hyperellipticTower_branchedGaloisCover ⟨ι⟩ T auxiliaryFullCondition B (b1.trans (congrArg (2 * · + 1) hg.symm)) b2 ts ey xy).2.2.2.2
  let K := adjoin ℚ (B : Set κ)
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K := ⟨⟩
  have : IsAlgClosure K κ := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, _, _, _, _, _, j, π, ν, Φ, j1, j2, π1, πk, hν, ov, -, su⟩ := SurfaceZariskiDensity.tower_isAlgebraic_and_exists_lift_of_Ov T K {s, y} (by simpa using xy)
  have π2 : Function.Surjective π := fun σ => by
    obtain ⟨τ, c, o, o1, o2⟩ := lf σ.toRingEquiv 1 fun b m => σ.commutes ⟨b, subset_adjoin _ _ m⟩
    exact (su σ τ c ⟨o.1, o.2.1, by simpa [o1] using o2⟩).imp fun _ => And.left
  obtain ⟨U, J, ex⟩ := bcx_holds κ (Qb p) Y.Q ι T
  obtain ⟨g1, -, g3, g4, g5⟩ := glu_holds₂ κ (Qb p) Y.Q ι T T U U J J ex ex
  have fU : (Qb p)⟮J s, J y⟯ = fx _ U.af ⊤ := by rw [g4 ⊤ isOpen_univ, ← xy, AbsoluteGenusZero.adjoin_image_adjoin ι J ex.cst, Set.image_pair]
  have tU : Transcendental (Qb p) (J s) := fun o => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
    obtain ⟨d, rfl⟩ := mem_bot.1 ((g3 ⊥ s).1 (e ▸ IntermediateField.algebraMap_mem _ c))
    exact ts (isAlgebraic_algebraMap d)
  have gal := tower_isGalois_fixedField_top U
  have ew : J y ^ 2 = aeval (J s) (vf p γ.1) := by simpa [ex.cst, br] using congrArg J ey
  have xL : J s ∈ fx (Qb p) U.af ⊤ := fU.le (subset_adjoin _ _ (by simp))
  obtain ⟨v, D, hv, hc, d1, gd, og, rg, vl, W, w0, w1, w2, w3, w4, w5⟩ := v5_holds p U.KK p _ (J s) (J y) _ _ p2 hp.ne_zero (vf_isMonicOfDegree_two_mul_add_one γ) hq tU (isAlgebraic_of_mem_algebraicClosure (fx _ U.af ⊤) fun z => by
    have m := fun a => (algebraicClosure (Qb p)⟮J s⟯ U.KK).algebraMap_mem a
    exact (adjoin_le_iff (T := (algebraicClosure (Qb p)⟮J s⟯ U.KK).restrictScalars (Qb p))).2 (Set.pair_subset (m (AdjoinSimple.gen _ _)) (mem_algebraicClosure_iff.2 (.of_pow two_pos (mem_algebraicClosure_iff.1
      (ew ▸ m ⟨_, M.aeval_mem_adjoin_simple₂ _⟩))))) (fU.ge z.2)) (by rwa [map_hyperellipticFamilyPolynomial]) fU.symm rfl
  obtain ⟨u, uL, ul⟩ := exists_logDeriv_sub_inv_lt_one hv hc gd.1 d1 (fU.le (subset_adjoin _ _ (by simp))) ew
  obtain ⟨z, z1, z2⟩ := v3_holds p Y U v D _ ((g5 _).1 auxiliaryFullCondition) hv hc xL d1 ⟨gd, og⟩ u uL ⟨div_mem (gd.1.2.2.2.2 u uL).1 uL, fun W s a b => by
    simpa only [← add_div, sub_add_cancel] using add_mem (a.2.1 ((D u / u - (J y)⁻¹) / D s) (by rwa [map_div₀, (val_eq_one_and_val_deriv_eq_one_of_Un p2 hv hc gd.1 d1 a b).2, div_one])) (rg.2 W s a b)⟩
  have ba := C.c4_k0 p2
  have cf : ∀ i, ((vf p γ).coeff i).1 ∈ maxUnramified p := fun i => by
    rw [show ((vf p γ).coeff i).1 = _ from (coeff_map (p := vf p γ) (unitBallValuationSubring₂ p).subtype i).symm, map_hyperellipticFamilyPolynomial, show (unitBallValuationSubring₂ p).subtype γ = (maxUnramified p).val.toRingHom ⟨_, ba.2.2.1 _ te⟩ from rfl, ← map_hyperellipticFamilyPolynomial, coeff_map]
    exact Subtype.prop _
  let N := Subfield.closure ((({J s, J y} ∪ B.image fun b => algebraMap (Qb p) U.KK (ι b) : Finset U.KK) : Set U.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))
  have n1 : ∀ z ∈ ({J s, J y} : Set U.KK), z ∈ N := fun z m => Subfield.subset_closure (.inl (by rw [Finset.coe_union]; exact .inl (by simpa using m)))
  have n2 : ∀ b ∈ B, algebraMap (Qb p) U.KK (ι b) ∈ N := fun b m => Subfield.subset_closure (.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))
  have n3 : ∀ c : ℚ_[p], algebraMap (Qb p) U.KK (algebraMap _ _ c) ∈ N := fun c => Subfield.subset_closure (.inr ⟨c, rfl⟩)
  have n4 : ∀ M : Subfield U.KK, J s ∈ M → J y ∈ M → (∀ b ∈ B, algebraMap (Qb p) U.KK (ι b) ∈ M) → (∀ c : ℚ_[p], algebraMap (Qb p) U.KK (algebraMap _ _ c) ∈ M) → N ≤ M := fun M a b c d =>
    Subfield.closure_le.2 (by simpa [Set.insert_subset_iff, Set.range_subset_iff, Set.subset_def (s := (B : Set κ)), a, b, d] using c)
  have nu : V.IsUnramifiedSubfield p v N := fun a m o => by
      obtain ⟨c, i, e⟩ := vl (maxUnramified p).toSubfield cf a (n4 (adjoin (maxUnramified p).toSubfield {J s, J y}).toSubfield (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp)) (fun b m => (adjoin (maxUnramified p).toSubfield _).algebraMap_mem
        ⟨_, v4_holds p p _ _ p2 (vf_isMonicOfDegree_two_mul_add_one γ).2 hq cf (by rw [← aeval_map_algebraMap (Qb p), map_hyperellipticFamilyPolynomial, show vf p (algebraMap _ _ γ) = _ from br, map_prod]; exact Finset.prod_eq_zero m (by simp))⟩)
        (fun c => (adjoin (maxUnramified p).toSubfield _).algebraMap_mem ⟨_, (maxUnramified p).algebraMap_mem c⟩) m)
      exact (ba.2.2.2.2.2 c i (norm_pos_iff.1 (e ▸ v.pos o))).elim fun n k => ⟨-n, e.trans (k.trans (by simp [Real.rpow_neg]))⟩
  have wz : W.valuation (p * D z / z / D (J y * (J s)⁻¹ ^ (p + 1))) = W.valuation (J y * (J s)⁻¹ ^ (p + 1)) ^ (2 * Y.g - 2) := by
      have k := val_eq_one_and_val_deriv_eq_one_of_Un p2 hv hc gd.1 d1 w1 w3
      rw [hg, ← w5]
      refine W.valuation.map_eq_of_sub_lt ((valuation_lt_valuation_of_abv_lt_one w1 ?_ (by rw [map_pow, k.1, one_pow])).trans_eq ((map_pow _ _ _).trans w5.symm))
      rw [← sub_div, map_div₀, k.2, div_one]
      simpa using et_alt hv z2 ul
  have : Algebra.IsAlgebraic N U.KK := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, al, -⟩ := SurfaceZariskiDensity.tower_isAlgebraic_and_exists_lift_of_Ov U ℚ_[p] {J s, J y} (by simpa using fU)
    exact al N (by simpa [Set.insert_subset_iff] using n1) n3
  have key : ∀ (Ω : Type) [Field Ω] (i : U.KK →+* Ω) (σ : Ω ≃+* Ω), (∀ z ∈ N, σ (i z) = i z) → ∃ (e : E) (d : Y.Q) (τ : U.KK → U.KK), (∀ z, σ (i z) = i (U.af d (τ z))) ∧
      (∀ y, algebraMap _ U.KK (ι (π e y)) = τ (algebraMap _ _ (ι y))) ∧ ∀ q z, τ (U.af q z) = U.af (ν e q) (τ z) := fun Ω _ i σ h => by
    obtain ⟨r, hr⟩ := AbsoluteGenusZero.f0_res (K := ℚ_[p]) (i.comp (algebraMap (Qb p) _)) σ fun c => h _ (n3 c)
    have rB : ∀ b ∈ B, r (ι b) = ι b := fun b m => (i.comp (algebraMap (Qb p) _)).injective ((hr _).trans (h _ (n2 b m)))
    obtain ⟨u, hu⟩ := AbsoluteGenusZero.f0_res (K := K) ι r.toRingEquiv fun z => em_eq (k := ℚ) (r.toRingEquiv.toRingHom.comp ι) ι (fun c => by simp) rB z.2
    obtain ⟨e, rfl⟩ := π2 u
    obtain ⟨τ, ⟨t1, t2⟩, -⟩ := g1 (Φ e).toRingHom (π e).toRingEquiv r.toRingEquiv (ov e).1 hu
    have t3 : N ≤ τ.eqLocusField (.id _) := n4 _ ((t1 _).trans (congrArg J ((ov e).2.2 _ (by simp)))) ((t1 _).trans (congrArg J ((ov e).2.2 _ (by simp))))
      (fun b m => (t2 _).trans (congrArg _ (rB b m))) fun c => (t2 _).trans (congrArg _ (r.commutes c))
    let θ := RingEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective (⟨τ, fun z => t3 z.2⟩ : U.KK →ₐ[N] U.KK))
    let _ := i.toAlgebra
    let g : U.KK →ₐ[fx (Qb p) U.af ⊤] Ω := ⟨(σ.toRingHom.comp i).comp θ.symm.toRingHom, fun z => em_eq (k := Qb p) ((σ.toRingHom.comp i).comp θ.symm.toRingHom) i (fun c => by
      obtain ⟨c, rfl⟩ := r.surjective c
      exact (congrArg (fun z => σ (i z)) (θ.symm_apply_eq.2 (t2 c).symm)).trans (hr c).symm)
      (fun z m => (congrArg (fun z => σ (i z)) (θ.symm_apply_eq.2 (t3 (n1 z m)).symm)).trans (h z (n1 z m))) (fU.ge z.2)⟩
    obtain ⟨d, -, hd⟩ := ((towerGaloisCorrespondence_holds _ _ U).2.1 ⊤ isOpen_univ).2.2 (g.restrictNormal' U.KK).toRingEquiv fun z m => (g.restrictNormal' U.KK).commutes ⟨z, m⟩
    refine ⟨e, d, τ, fun z => ?_, fun y => by rw [t2, hu], fun q z => em_eq (k := Qb p) (τ.comp (U.af q).toRingHom) ((U.af (ν e q)).toRingHom.comp τ) (fun c => ?_) ?_ (ex.gen.ge trivial : z ∈ _)⟩
    · rw [← hd]
      exact ((g.restrictNormal_commutes U.KK (τ z)).trans (congrArg (fun z => σ (i z)) (θ.symm_apply_apply z))).symm
    · show τ (U.af q _) = U.af _ (τ _)
      rw [U.lin.1, t2, U.lin.1]
    · rintro _ ⟨z, rfl⟩
      show τ (U.af q _) = U.af _ (τ _)
      rw [← ex.eqv, t1, t1, ← ex.eqv]
      exact congrArg J ((ov e).2.1 q z)
  suffices M.IsNormalFormOfCurve U N ∧ M.Lc U N ι j π by
    have fu := (g5 _).1 auxiliaryFullCondition
    have sN : J y * (J s)⁻¹ ^ (p + 1) ∈ N := mul_mem (n1 _ (by simp)) (pow_mem (inv_mem (n1 _ (by simp))) _)
    generalize J y * (J s)⁻¹ ^ (p + 1) = r at *
    obtain ⟨W, rfl, dk, k⟩ := kd p Y U v D _ fu hv hc xL d1 N ⟨gd, og⟩ this.1 nu (n1 _ (by simp)) _ W r sN rfl w1 w2 w3 w0.1 w0.2
    obtain ⟨y₁, a1, a2, a3⟩ := curveOrLayerAlternative_at_weierstrass_point p Y U v D _ fu hv hc xL d1 W r ⟨gd, og⟩ (derivation_act_comm U D fun a m => (gd.1.2.2.2.2 a m).1) dk w4
    have pn : ¬ p ∣ 2 * Y.g - 2 := by rw [hg, ← Nat.mul_sub_one]; exact hp.not_dvd_mul (fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 o)) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    obtain ⟨⟨s1, s2, s3, s4, s5⟩, s6, -⟩ := CurveTowers.W.Sm_disc_coordinate p2 hv hc gd.1 dk
    obtain ⟨c1, c2, c3, c4, c5, c6, φ, c7, c8, c9⟩ := dk
    exact H p Y U v ((D r)⁻¹ • D) r fu hv hc w3.1 (inv_mul_cancel₀ s4) K κ E N ι j π j1 j2 π1 π2 πk this.1 this.2 rfl ⟨pn, ti p Y U v D _ fu hv hc xL d1 N ⟨gd, og⟩ this.1 nu (n1 _ (by simp)) _ pn,
      ⟨s1, s2, s3, (inv_mul_cancel₀ s4).trans_ne one_ne_zero, fun a m => ⟨mul_mem (inv_mem (s5 r w3.1).1) (s5 a m).1, by simpa [s6, d1] using (s5 a m).2⟩⟩, W, ⟨c1, c2, c3, c4, c5, c6, φ, c7, fun a => ⟨(c8 a).1, (c8 a).2.1, (c8 a).2.2.1,
        (c8 a).2.2.2.imp fun b o => ⟨(mul_left_comm _ _ _).trans (congrArg _ o.1), o.2⟩⟩, c9⟩, k, y₁, z, a1, z1, a2, (congrArg _ (by rw [lg, Derivation.smul_apply, smul_eq_mul]; ring)).trans wz, a3⟩
      (SurfaceActionLimitTower.C.allTowerFiniteness_holds p κ Y.Q (tp Y.a) (tp Y.b) K E j π ν (sg_tp_generators Y) Y.sf ⟨ι⟩ j1 j2 π1 π2 πk hν T auxiliaryFullCondition fun e => ⟨_, (ov e).1, (ov e).2.1, by simp⟩)
  refine ⟨⟨⟨_, rfl⟩, le_antisymm (adjoin_le_iff.2 ?_) (fU.ge.trans (adjoin.mono _ _ _ n1)), ?_⟩, fun τ => ?_⟩
  · exact n4 (fx (Qb p) U.af ⊤).toSubfield (fU.le (subset_adjoin _ _ (by simp))) (fU.le (subset_adjoin _ _ (by simp))) (fun _ _ => IntermediateField.algebraMap_mem _ _) fun _ => IntermediateField.algebraMap_mem _ _
  · let i := IsScalarTower.toAlgHom N U.KK (AlgebraicClosure U.KK)
    have : IsAlgClosure N (AlgebraicClosure U.KK) := ⟨inferInstance, Algebra.IsAlgebraic.trans N U.KK _⟩
    rw [i.equivFieldRange.transfer_normal, normal_iff_forall_map_le']
    rintro σ _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨e, d, τ, h, -⟩ := key _ i.toRingHom σ.toRingEquiv fun z m => σ.commutes ⟨z, m⟩
    exact ⟨_, (h z).symm⟩
  · obtain ⟨e, d, θ, h, h1, h2⟩ := key _ (.id _) τ.toRingEquiv fun z m => τ.commutes ⟨z, m⟩
    replace h : ∀ z, τ z = U.af d (θ z) := h
    refine ⟨j d * e, fun y => by rw [map_mul, πk.ge ⟨d, rfl⟩, one_mul, h, ← h1, U.lin.1], fun q q' o z => ?_⟩
    obtain rfl : q' = d * ν e q * d⁻¹ := j2 (by rw [o, map_mul, map_mul, map_inv, hν]; group)
    rw [h, h, h2, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
end ProPGrothendieck.CurveTowers.X
