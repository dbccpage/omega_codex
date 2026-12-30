import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.KernelFieldStable

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Pf Q] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {T : BranchedGaloisCover k Q} {x : k} {u : T.KK}
  {P : Fin 4 → Place k T.KK}
omit [Pf Q] in
theorem exists_character_of_root₂ {W : T.KK} {n : ℕ} (n0 : n ≠ 0) (w0 : W ^ n ≠ 0) (h : W ^ n ∈ fx k T.af ⊤) : ∃ φ : Q →* k, ∀ d, φ d ^ n = 1 ∧ ∀ b, T.af d W = b • W ↔ φ d = b := by
  have w1 : W ≠ 0 := (pow_ne_zero_iff n0).1 w0
  have a : ∀ d, (T.af d W / W) ^ n = algebraMap k _ 1 := fun d => by rw [div_pow, ← map_pow, (tower_mem_fixedField_top_iff T _).1 h, div_self w0, map_one]
  choose φ e using fun d => exists_algebraMap_eq_of_pow_eq₂ n0 (a d)
  have f : ∀ d, T.af d W = φ d • W := fun d => by rw [Algebra.smul_def, e, div_mul_cancel₀ _ w1]
  have g : ∀ d b, T.af d W = b • W ↔ φ d = b := fun d b => by rw [f]; exact (smul_left_injective k w1).eq_iff
  exact ⟨⟨⟨φ, (g _ _).1 (by simp)⟩, fun c d => (g _ _).1 (by rw [branchedGaloisCover_action_mul, f d, Algebra.smul_def, map_mul, T.lin.1, f c, ← Algebra.smul_def, smul_smul, mul_comm])⟩,
    fun d => ⟨(algebraMap k T.KK).injective (by rw [map_pow]; exact (congrArg (· ^ n) (e d)).trans (a d)), g d⟩⟩
variable (H : IsTowerOverFourPuncturedLine S T x u P)
include H
theorem cuspCoordinate_mem_fixedField (i : Fin 4) : cu u (algebraMap k _ x) i ∈ fx k T.af ⊤ := (tower_mem_fixedField_top_iff T _).2 fun d => by
  rw [map_cuspCoordinate, T.lin.1, (tower_mem_fixedField_top_iff T u).1 (H.2.2.2.1.le (mem_adjoin_simple_self k u))]
theorem exists_moves_place_over_cusp {O : Place k T.KK} {i : Fin 4} (a : O.1.valuation (cu u (algebraMap k _ x) i) < 1) : ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f (P i) O :=
  ((ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK T.af (fx k T.af ⊤).val T.lin fun z => by simpa using (tower_mem_fixedField_top_iff T z).symm).2.2 _ _).1
    (SetLike.ext fun z => mem_place_iff_of_coordinate_vanishes (cuspCoordinate_ne_zero H.2.2.1 i) (H.2.2.2.2.2 i) a (adjoin_le_adjoin_cuspCoordinate i (H.2.2.2.1.ge z.2)))
theorem exists_moves_cusp_place_after_lift {σ τ κ B} (o : T.LiesOverWithActionFixing σ τ κ B) {i j : Fin 4} (a : (P j).1.valuation (τ (cu u (algebraMap k _ x) i)) < 1) : ∃ g, ∀ z, T.af g (τ z) ∈ (P j).1 ↔ z ∈ (P i).1 := by
  obtain ⟨f, hf⟩ := exists_moves_place_over_cusp H (O := MarkedSurfaceGroups.placeImage₃ σ τ o.1 (P j)) ((valuation_map_lt_one_iff_of_comap_eq₂ τ.toRingHom rfl _).1 a)
  exact ⟨κ f, fun z => by rw [← o.2.1]; exact (hf z).symm⟩
theorem exists_model_maximal_tower (hι : Nonempty (k →+* PadicAlgCl p)) (R : TowerInAlgebraicClosure₂ T) : ∃ (v : R.M) (D : Finset (Place k R.M)), R.j v = u ∧ Transcendental k v ∧ k⟮v⟯ = ⊤ ∧ Grp p D R.π ∧
    ∀ W, W ∈ D ↔ ∃ i, W.1.valuation (cu v (algebraMap k _ x) i) < 1 := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v, R.j v = u := (H.2.2.2.1.trans R.rng.symm).le (mem_adjoin_simple_self k u)
  have t : Transcendental k v := fun a => H.2.2.1 (a.algHom R.j)
  have g : k⟮v⟯ = ⊤ := map_injective R.j (by rw [adjoin_map, Set.image_singleton, H.2.2.2.1, ← R.rng, AlgHom.fieldRange_eq_map])
  obtain ⟨-, o2, o3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k R.M Q T.KK T.af R.j T.lin fun z => (R.fix z).symm
  choose d hd using o2
  have l : ∀ i, (d (P i)).1.valuation (cu v (algebraMap k _ x) i) < 1 := fun i => (valuation_map_lt_one_iff_of_comap_eq₂ _ (hd _) _).1 (by
    rw [map_cuspCoordinate, RingHom.coe_coe, R.j.commutes]; exact H.2.2.2.2.2 i)
  have hin : ∀ γ, FixesMaxProPUnramifiedExtension p (Finset.univ.image (d ∘ P)) γ → R.π γ = 1 := fun γ hγ => by
    by_contra h1
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) (U := {R.π γ}ᶜ) isOpen_compl_singleton (Ne.symm h1)
    refine hN (hγ (N.toSubgroup.comap R.π) inferInstance (N.isOpen.preimage R.cont) ?_ fun V O δ hV ⟨hO, hδ⟩ => ?_) rfl
    · rw [Subgroup.index_comap_of_surjective _ R.surj]
      exact S.pro N.toOpenSubgroup
    suffices h : R.π δ = 1 by
      rw [Subgroup.mem_comap, h]
      exact one_mem _
    by_contra hf1
    have hcm : (O.comap R.ι).comap (R.j : R.M →+* T.KK) = V.1 := by
      rw [← hO]
      ext m
      show R.ι (R.j m) ∈ O ↔ algebraMap R.M _ m ∈ O
      rw [R.ovr]
    let O1 : Place k T.KK := ⟨O.comap R.ι, fun c => R.j.commutes c ▸ hcm.ge (V.2.1 c), fun h => V.2.2 (by
      rw [← hcm, h]
      rfl)⟩
    obtain ⟨i, e⟩ := H.2.2.2.2.1.2 O1 _ hf1 fun z => by
      show R.ι z ∈ O ↔ R.ι (T.af _ z) ∈ O
      rw [R.eqv]
      exact hδ _
    exact hV (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext ((hd _).symm.trans (((o3 _ O1).2 e).trans hcm))⟩)
  obtain ⟨e, -⟩ := exists_ratFunc_algEquiv_X_eq t g
  have g0 : IsFunctionFieldOfGenus k R.M 0 := ((genusBasicProperties_holds k (RatFunc k) R.M 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _) e.toRingEquiv e.commutes 0).2 rfl
  have c : (Finset.univ.image (d ∘ P)).card ≤ 4 := Finset.card_image_le.trans (by simp)
  refine ⟨v, _, rfl, t, g, ⟨R.cont, R.surj, fun γ => ⟨(FreeGroupTowers.two_mul_genus_add_le_rank_iff_ker_le inferInstance hι g0 (as_free (p := p) (α := S.a) (β := S.b) (x := fun i => S.c i (ofAdd 1)) ⟨S.one, S.univ⟩) _ R.π R.cont R.surj hin).1
    (by omega) γ, hin γ⟩⟩, fun W => Finset.mem_image.trans (exists_congr fun i => ⟨fun a => a.2 ▸ l i, fun a => ⟨Finset.mem_univ _, Subtype.ext (SetLike.ext fun z => ?_)⟩⟩)⟩
  exact mem_place_iff_of_coordinate_vanishes (cuspCoordinate_ne_zero t i) (l i) a (adjoin_le_adjoin_cuspCoordinate i (g.ge trivial))
theorem exists_lift_of_cusp_permutation (hι : Nonempty (k →+* PadicAlgCl p)) (σ : k ≃+* k) (s : σ x = x) {w} (hw : w = u ∨ w = algebraMap k _ x / u) : ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ u = w := by
  obtain ⟨R⟩ := rep_ex T
  obtain ⟨v, D, rfl, t, g, G, hD⟩ := exists_model_maximal_tower H hι R
  have v0 : v ≠ 0 := cuspCoordinate_ne_zero (x := x) t 0
  have x0 : algebraMap k R.M x ≠ 0 := by simpa using H.1
  have vv : algebraMap k R.M x / (algebraMap k R.M x / v) = v := by field
  obtain ⟨a, a1, a2, rfl⟩ : ∃ a : RingAut R.M, (∀ c, a (algebraMap k _ c) = algebraMap k _ (σ c)) ∧ (a v = v ∨ a v = algebraMap k _ x / v) ∧ R.j (a v) = w := by
    obtain rfl | rfl := hw
    · exact (exists_semilinear_ringAut_of_generators t g t g σ).imp fun a h => ⟨h.1, .inl h.2, by rw [h.2]⟩
    · have m : v ∈ k⟮algebraMap k R.M x / v⟯ := by
        have := div_mem (IntermediateField.algebraMap_mem _ x) (mem_adjoin_simple_self k (algebraMap k R.M x / v))
        rwa [vv] at this
      exact (exists_semilinear_ringAut_of_generators (w := algebraMap k _ x / v) t g (fun a => t (by
        have := (isAlgebraic_algebraMap x).mul a.inv
        rwa [← div_eq_mul_inv, vv] at this)) (top_le_iff.1 (g.ge.trans (adjoin_simple_le_iff.2 m))) σ).imp fun a h => ⟨h.1, .inr h.2, by rw [h.2, map_div₀, R.j.commutes]⟩
  have K : ∀ b : RingAut R.M, b (algebraMap k _ x) = algebraMap k _ x → (b v = v ∨ b v = algebraMap k _ x / v) → ∀ U W : Place k R.M, W.1.comap (b : R.M →+* R.M) = U.1 → W ∈ D → U ∈ D :=
    fun b b1 b2 U W e m => by
      obtain ⟨i, m⟩ := (hD W).1 m
      simp only [hD, ← valuation_map_lt_one_iff_of_comap_eq₂ _ e, map_cuspCoordinate, RingHom.coe_coe, b1]
      obtain b2 | b2 := b2 <;> rw [b2]
      · exact ⟨i, m⟩
      · exact ⟨i - 2, valuation_cu_involution_lt_one H.1 v0 _ (by rwa [sub_add_cancel])⟩
  have ax : a (algebraMap k _ x) = algebraMap k _ x := by rw [a1, s]
  have hΨ := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure R.M) (AlgebraicClosure R.M) a
  generalize IsAlgClosure.equivOfEquiv (AlgebraicClosure R.M) (AlgebraicClosure R.M) a = Ψ at hΨ
  obtain ⟨τ, κ, h1, h2, -⟩ := (towerMapsRestrictExtend_holds k Q T T R R).1 Ψ (mem_range_iff_of_ringAut_lift _ Ψ a hΨ) fun w => by
    rw [R.img, R.img]
    exact ⟨kernel_field_stable_of_permutes_points G Ψ a hΨ (fun c => ⟨σ.symm c, by rw [a1]; simp⟩) (K a ax a2) w, fun h => kernel_field_stable_of_permutes_points G Ψ.symm a.symm (fun m => by rw [Ψ.symm_apply_eq, hΨ]; simp)
      (fun c => ⟨σ c, by rw [← a1]; simp⟩) (K a.symm (a.symm_apply_eq.2 ax.symm) (a2.imp (fun e => a.symm_apply_eq.2 e.symm) fun e => a.symm_apply_eq.2 (by rw [map_div₀, ax, e, vv])))
      _ (by simpa using h)⟩
  have e : ∀ m, τ (R.j m) = R.j (a m) := fun m => R.ι.injective (by rw [h1, R.ovr, R.ovr, hΨ])
  exact ⟨τ, κ, ⟨fun c => by rw [← R.j.commutes, e, a1, R.j.commutes], h2, by simp⟩, e v⟩
omit H
theorem cusp_permutation_lift_of_coordinateRoots (km : ProPGrothendieck.FourPuncturedLine.G.CoordinateRootsInTower₂) : ProPGrothendieck.FourPuncturedLine.G.LF := by
  intro p _ k Q _ _ _ _ _ _ S T x u P hp hι H
  have fu := (tower_mem_fixedField_top_iff T u).1 (cuspCoordinate_mem_fixedField H 0)
  have u0 : u ≠ 0 := cuspCoordinate_ne_zero (x := x) H.2.2.1 0
  have x0 : algebraMap k T.KK x ≠ 0 := by simpa using H.1
  refine ⟨fun σ s => ?_, ?_⟩
  · have A : ∀ {τ κ B} i, T.LiesOverWithActionFixing σ τ κ B → τ u = u → ∃ g, ∀ z, T.af g (τ z) ∈ (P i).1 ↔ z ∈ (P i).1 := fun i o e => exists_moves_cusp_place_after_lift H o (by rw [map_cuspCoordinate, e, o.1, s]; exact H.2.2.2.2.2 i)
    refine ⟨?_, fun τ κ i o => ?_⟩
    · obtain ⟨τ, κ, o, e⟩ := exists_lift_of_cusp_permutation H hι σ s (.inl rfl)
      obtain ⟨g, hg⟩ := A 3 o e
      refine ⟨T.af g * τ, MulAut.conj g * κ, ⟨fun c => (congrArg _ (o.1 c)).trans (T.lin.1 _ _), fun d z => ?_, fun z m => ?_⟩, hg⟩
      · show T.af _ (τ _) = T.af _ (T.af _ (τ z))
        rw [o.2.1, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp
      · rw [Finset.mem_singleton.1 m]
        exact (congrArg _ e).trans (fu g)
    have Y := fun w => MarkedSurfaceGroups.yn_holds k Q T p (P i) (S.c i).toMonoidHom σ τ κ w (S.c i).continuous (H.2.2.2.2.1.1 i) ⟨o.1, o.2.1, by simp⟩
    by_cases c : PreservesValuationSubring₃ τ (P i).1
    · exact ⟨1, Y 1 fun z => by simpa using c z, fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := A i o (o.2.2 u (by simp))
      exact ⟨g⁻¹, Y _ fun z => by simpa using hg z, fun a => (c a).elim⟩
  obtain ⟨τ, κ, o, e⟩ := exists_lift_of_cusp_permutation H hι (.refl k) rfl (.inr rfl)
  have tc : ∀ i, τ (cu u (algebraMap k _ x) i) = cu (algebraMap k _ x / u) (algebraMap k _ x) i := fun i => by rw [map_cuspCoordinate, e, o.1]; rfl
  refine ⟨τ, κ, o, e, fun i => ?_⟩
  obtain ⟨g, hg⟩ := exists_moves_cusp_place_after_lift H o (i := i) (j := i + 2) (tc i ▸ valuation_cu_involution_lt_one H.1 u0 i (H.2.2.2.2.2 _))
  have cy : ProcyclicUniformWeights.Cyc (S.c (i + 2) (ofAdd 1)) ≤ (S.c (i + 2)).toMonoidHom.range := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem ⟨_, rfl⟩)
    (isCompact_range (S.c (i + 2)).continuous).isClosed
  obtain ⟨a, ha⟩ : g * κ (S.c i (ofAdd 1)) * g⁻¹ ∈ (S.c (i + 2)).toMonoidHom.range := cy ((H.2.2.2.2.1.1 _ _).1 (((T.af g).surjective.comp τ.surjective).forall.2 fun z => by
      rw [Function.comp_apply, ← branchedGaloisCover_action_mul, inv_mul_cancel_right, branchedGaloisCover_action_mul, ← o.2.1, hg, hg]
      exact (H.2.2.2.2.1.1 _ _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) z))
  obtain rfl : a = ofAdd 1 := by
    refine toAdd.injective (sub_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun m => ?_))
    have n0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    obtain ⟨ζ, y, pr, hy⟩ := km p k Q S T x u P hp hι H m
    have z0 := pr.ne_zero n0
    obtain ⟨y1, y2⟩ := hy 0 (by decide)
    obtain ⟨φ, hφ⟩ := exists_character_of_root₂ n0 (y1 ▸ u0) (y1 ▸ cuspCoordinate_mem_fixedField H 0)
    have r := congrArg φ S.one
    simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, map_mul, map_one, one_mul, mul_one, Fin.reduceSucc] at r
    rw [((hφ _).2 ζ).1 (y2 0 (by decide)), ((hφ _).2 1).1 (by simpa using y2 1 (by decide)), ((hφ (S.c 3 _)).2 1).1 (by simpa using y2 3 (by decide)), one_mul, mul_one] at r
    have y3 : T.af (S.c 2 (ofAdd 1)) (y 0)⁻¹ = ζ • (y 0)⁻¹ := by rw [map_inv₀, ((hφ _).2 _).2 (eq_inv_of_mul_eq_one_right r), smul_inv₀, inv_inv]
    obtain ⟨Y, Z, c, h1, h2, h3, h4⟩ : ∃ (Y Z : T.KK) (c : k), Y ^ p ^ m = cu u (algebraMap k _ x) i ∧ T.af (S.c i (ofAdd 1)) Y = ζ • Y ∧
        cu (algebraMap k _ x / u) (algebraMap k _ x) i = algebraMap k _ c * Z ^ p ^ m ∧ T.af (S.c (i + 2) (ofAdd 1)) Z = ζ • Z := by
      obtain ⟨a1, a2⟩ := hy 1 (by decide)
      obtain ⟨b1, b2⟩ := hy 3 (by decide)
      fin_cases i
      · exact ⟨y 0, (y 0)⁻¹, x, y1, y2 0 (by decide), by rw [inv_pow, y1]; exact div_eq_mul_inv _ _, y3⟩
      · exact ⟨y 1, y 3 / y 0, -1, a1, a2 1 (by decide), by rw [div_pow, y1, b1]; simp [cu]; field, by simp [b2 3 (by decide), y2 3 (by decide), smul_div_assoc]⟩
      · exact ⟨(y 0)⁻¹, y 0, x⁻¹, by rw [inv_pow, y1]; rfl, y3, by rw [y1]; simp [cu]; field, y2 0 (by decide)⟩
      · exact ⟨y 3, y 1 / y 0, -x, b1, b2 3 (by decide), by rw [div_pow, y1, a1]; simp [cu]; field, by simp [a2 1 (by decide), y2 1 (by decide), smul_div_assoc]⟩
    have w0 : τ Y ^ p ^ m ≠ 0 := by rw [← map_pow, h1]; simpa using cuspCoordinate_ne_zero H.2.2.1 i
    rw [← tc, ← h1, map_pow] at h3
    have Z0 : Z ^ p ^ m ≠ 0 := right_ne_zero_of_mul (h3 ▸ w0)
    obtain ⟨b, hb⟩ := exists_algebraMap_eq_of_pow_eq₂ (z := τ Y / Z) (x := c) n0 (by rw [div_pow, h3, mul_div_cancel_right₀ _ Z0])
    rw [eq_div_iff ((pow_ne_zero_iff n0).1 Z0)] at hb
    obtain ⟨ψ, hψ⟩ := exists_character_of_root₂ n0 w0 ((tower_mem_fixedField_top_iff T _).2 fun d => by rw [← map_pow, h1, tc, map_cuspCoordinate, map_div₀, T.lin.1, fu])
    have e1 := ((hψ (S.c (i + 2) (ofAdd 1))).2 ζ).1 (by rw [← hb, map_mul, T.lin.1, h4, mul_smul_comm])
    have e2 := ((hψ (κ (S.c i (ofAdd 1)))).2 ζ).1 (by rw [← o.2.1, h2, Algebra.smul_def, Algebra.smul_def, map_mul, o.1]; rfl)
    have e3 : ψ (S.c (i + 2) a) = ζ := (congrArg ψ ha).trans (by rw [map_mul, map_mul, e2, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul])
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (a.toAdd - 1))
    generalize (a.toAdd - 1).appr m = n at hq
    obtain rfl : a = ofAdd 1 ^ n * ofAdd q ^ p ^ m * ofAdd 1 := toAdd.injective (by simp; linear_combination hq)
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, (hψ _).1, mul_one, mul_eq_right₀ z0, pr.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff] at e3
    have z : ((p : ZMod (p ^ m))) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    simp [e3, z]
  exact (isConj_iff.2 ⟨g, ha.symm⟩).symm
end ProPGrothendieck.FourPuncturedLine.G
