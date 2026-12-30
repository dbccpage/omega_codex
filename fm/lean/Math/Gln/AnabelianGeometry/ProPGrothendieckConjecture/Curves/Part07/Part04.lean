import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Polynomial IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem sq_eq_artinSchreier_sq_sub_four {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (h : (cmf k n).Separable) : ∃ (B : Finset k) (a c : k), B.card = 2 * (n + 1) + 1 ∧ 0 ∉ B ∧ c ≠ 0 ∧
    ∀ (E : Type) [Field E] (φ : k →+* E) (s y : E), s ≠ 0 → y ^ 2 = ∏ b ∈ B, (s - φ b) → (φ c * y * s⁻¹ ^ (n + 2)) ^ 2 = ((φ a + s⁻¹) ^ (n + 2) - (φ a + s⁻¹)) ^ 2 - 4 := by
  classical
  have m1 : (X ^ (n + 2) - X : k[X]).IsMonicOfDegree (n + 2) := (isMonicOfDegree_X_pow k _).sub (by simp)
  have m2 : (cmf k n).IsMonicOfDegree ((n + 2) * 2) := (m1.pow 2).sub (by simp)
  let A : Finset k := ⟨_, nodup_roots h⟩
  have cA : A.card = (n + 2) * 2 := IsAlgClosed.card_roots_eq_natDegree.trans m2.1
  have pA : cmf k n = ∏ a ∈ A, (X - C a) := (IsAlgClosed.splits _).eq_prod_roots_of_monic m2.2
  clear_value A
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < A.card by omega)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (∏ b ∈ A.erase a, (a - b)) two_pos
  have i : Function.Injective fun b : k => (b - a)⁻¹ := inv_injective.comp sub_left_injective
  have ce := Finset.card_erase_of_mem ha
  refine ⟨(A.erase a).image fun b => (b - a)⁻¹, a, c, by rw [Finset.card_image_of_injective _ i]; omega, by simp +contextual [sub_eq_zero], fun o => ?_, fun E _ φ s y s0 e => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 (fun b m => sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm) (hc.symm.trans (by simp [o]))
  have := congrArg (eval₂RingHom φ (φ a + s⁻¹)) pA
  simp only [map_sub, map_pow, map_ofNat, map_prod, coe_eval₂RingHom, eval₂_X, eval₂_C] at this
  rw [this, ← Finset.mul_prod_erase _ _ ha, mul_pow, mul_pow, ← map_pow, hc, e, Finset.prod_image i.injOn, map_prod, ← Finset.prod_mul_distrib, ← pow_mul,
    show (n + 2) * 2 = (A.erase a).card + 1 by omega, pow_succ, ← Finset.prod_const, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm, add_sub_cancel_left]
  refine congrArg _ (Finset.prod_congr rfl fun b m => ?_)
  have : φ b - φ a ≠ 0 := sub_ne_zero.2 (φ.injective.ne (Finset.ne_of_mem_erase m))
  simp only [map_sub, map_inv₀]
  field_simp
  ring

theorem cm_holds : MembersWithoutFormClause := by
  classical
  intro p hp p2 H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  obtain ⟨κ, _, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : CharZero κ), IsAlgClosed κ ∧ Algebra.IsAlgebraic ℚ κ := ⟨AlgebraicClosure ℚ, _, inferInstance, inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨ι⟩ : Nonempty (κ →+* Qb p) := ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] Qb p).toRingHom⟩
  obtain ⟨B, a, c, b1, b2, c0, br⟩ := sq_eq_artinSchreier_sq_sub_four (k := κ) (n := n) ((separable_map ι).1 (by simpa using (cm_sep n two_ne_zero (pow_sub_sq_ne_four_of_mul_pow_eq_one hn)).1.1))
  obtain ⟨Y, T, s, y, hg, auxiliaryFullCondition, ts, ey, xy⟩ : ∃ (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover κ Y.Q) (s y : T.KK), Y.g = n + 1 ∧ T.IsFreeOnPlacesWithGenus Y.g ∧ Transcendental κ s ∧ y ^ 2 = ∏ b ∈ B, (s - algebraMap _ _ b) ∧ κ⟮s, y⟯ = fx κ T.af ⊤ := by
    obtain ⟨M, _, _, x, y, gn, -, e, tp, -, e1, -⟩ := openImage_hq_holds κ _ B b1 b2
    obtain ⟨Y, T, g, auxiliaryFullCondition, ⟨μ⟩⟩ := SurfaceZariskiDensity.exists_tower_algEquiv_of_two_le_genus ⟨ι⟩ M p2 (by omega) gn
    let i : M →ₐ[κ] T.KK := (fx κ T.af ⊤).val.comp μ.toAlgHom
    refine ⟨Y, T, i x, i y, g, g ▸ auxiliaryFullCondition, fun o => e1.1 ((isAlgebraic_algHom_iff i i.injective).1 o), by simpa using congrArg i e, ?_⟩
    rw [← Set.image_pair, ← adjoin_map, tp]
    ext z
    exact ⟨fun ⟨w, _, h⟩ => h ▸ (μ w).2, fun h => ⟨μ.symm ⟨z, h⟩, trivial, congrArg Subtype.val (μ.apply_symm_apply _)⟩⟩
  have lf := (SurfaceZariskiDensity.hyperellipticTower_branchedGaloisCover ⟨ι⟩ T auxiliaryFullCondition B (hg ▸ b1) b2 ts ey xy).2.2.2.2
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
  have s0 : J s ≠ 0 := fun o => tU (o ▸ isAlgebraic_zero)
  have gal := tower_isGalois_fixedField_top U
  obtain ⟨x, w, tx, ew, xw⟩ : ∃ x w : U.KK, Transcendental (Qb p) x ∧ w ^ 2 = (x ^ (n + 2) - x) ^ 2 - 4 ∧ (Qb p)⟮x, w⟯ = fx _ U.af ⊤ := by
    refine ⟨_, _, fun o => tU (IsAlgebraic.inv_iff.1 (by simpa using o.sub (isAlgebraic_algebraMap (ι a)))),
      br U.KK ((algebraMap (Qb p) _).comp ι) (J s) (J y) s0 (by simpa [ex.cst] using congrArg J ey), fU ▸ ?_⟩
    have m : ∀ a b : U.KK, a ∈ (Qb p)⟮a, b⟯ ∧ b ∈ (Qb p)⟮a, b⟯ := fun a b => ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    have m' := fun (L : IntermediateField (Qb p) U.KK) c => L.algebraMap_mem (ι c)
    simp only [RingHom.comp_apply]
    refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (add_mem (m' _ _) (inv_mem (m _ _).1)) (mul_mem (mul_mem (m' _ _) (m _ _).2) (pow_mem (inv_mem (m _ _).1) _)))) ?_
    obtain ⟨m1, m2⟩ := m (algebraMap _ _ (ι a) + (J s)⁻¹) (algebraMap _ _ (ι c) * J y * (J s)⁻¹ ^ (n + 2))
    replace m1 := sub_mem m1 (m' _ a)
    rw [add_sub_cancel_left] at m1
    replace m2 := mul_mem (inv_mem (m' _ c)) (mul_mem m2 (inv_mem (pow_mem m1 (n + 2))))
    rw [mul_inv_cancel_right₀ (by simp [s0]), inv_mul_cancel_left₀ (by simp [c0])] at m2
    exact adjoin_le_iff.2 (Set.pair_subset (inv_mem_iff.1 m1) m2)
  obtain ⟨v, D, hv, hc, d1, gd⟩ := exists_isNonarchimedean_abv_and_derivation p2 hn tx (isAlgebraic_of_mem_algebraicClosure (fx _ U.af ⊤) fun z => by
    have m := (algebraicClosure (Qb p)⟮x⟯ U.KK).algebraMap_mem (AdjoinSimple.gen _ x)
    exact (adjoin_le_iff (T := (algebraicClosure (Qb p)⟮x⟯ U.KK).restrictScalars (Qb p))).2 (Set.pair_subset m (mem_algebraicClosure_iff.2 (.of_pow two_pos (mem_algebraicClosure_iff.1
      (ew ▸ sub_mem (pow_mem (sub_mem (pow_mem m _) m) 2) (ofNat_mem _ 4)))))) (xw.ge z.2)) ew
  let N := Subfield.closure ((({J s, J y} ∪ B.image fun b => algebraMap (Qb p) U.KK (ι b) : Finset U.KK) : Set U.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))
  have n1 : ∀ z ∈ ({J s, J y} : Set U.KK), z ∈ N := fun z m => Subfield.subset_closure (.inl (by rw [Finset.coe_union]; exact .inl (by simpa using m)))
  have n2 : ∀ b ∈ B, algebraMap (Qb p) U.KK (ι b) ∈ N := fun b m => Subfield.subset_closure (.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))
  have n3 : ∀ c : ℚ_[p], algebraMap (Qb p) U.KK (algebraMap _ _ c) ∈ N := fun c => Subfield.subset_closure (.inr ⟨c, rfl⟩)
  have n4 : ∀ M : Subfield U.KK, J s ∈ M → J y ∈ M → (∀ b ∈ B, algebraMap (Qb p) U.KK (ι b) ∈ M) → (∀ c : ℚ_[p], algebraMap (Qb p) U.KK (algebraMap _ _ c) ∈ M) → N ≤ M := fun M a b c d =>
    Subfield.closure_le.2 (by simpa [Set.insert_subset_iff, Set.range_subset_iff, Set.subset_def (s := (B : Set κ)), a, b, d] using c)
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
  refine H p Y U v D x ((g5 _).1 auxiliaryFullCondition) hv hc (xw.le (subset_adjoin _ _ (by simp))) d1 K κ E N ι j π j1 j2 π1 π2 πk ⟨⟨_, rfl⟩, le_antisymm (adjoin_le_iff.2 ?_) (fU.ge.trans (adjoin.mono _ _ _ n1)), ?_⟩
    (fun τ => ?_) ⟨xw ▸ gd.1, xw ▸ gd.2⟩ rfl (SurfaceActionLimitTower.C.allTowerFiniteness_holds p κ Y.Q (tp Y.a) (tp Y.b) K E j π ν (sg_tp_generators Y) Y.sf ⟨ι⟩ j1 j2 π1 π2 πk hν T auxiliaryFullCondition fun e => ⟨_, (ov e).1, (ov e).2.1, by simp⟩)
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
end ProPGrothendieck.CurveTowers.M
