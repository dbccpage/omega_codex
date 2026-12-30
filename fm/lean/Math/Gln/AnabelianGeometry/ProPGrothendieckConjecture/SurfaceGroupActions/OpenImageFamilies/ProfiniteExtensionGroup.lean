import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem isGalois_fixedField_of_isAlgebraic (F K : Type) [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] (H : Subgroup (K ≃ₐ[F] K)) : IsGalois (fixedField H) K := by
  have key : ∀ z : K, IsIntegral (fixedField H) z ∧ (minpoly (fixedField H) z).Separable ∧ Splits ((minpoly (fixedField H) z).map (algebraMap _ K)) := fun z => by
    have fin : (Set.range fun f : H => f.1 z).Finite := ((minpoly F z).rootSet_finite K).subset (by
      rintro _ ⟨f, rfl⟩
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
    set s := fin.toFinset with hs
    have mem : ∀ w : K, w ∈ s ↔ ∃ f : H, f.1 z = w := fun w => by simp only [s, Set.Finite.mem_toFinset, Set.mem_range]
    set P : K[X] := ∏ w ∈ s, (X - C w) with hP
    have hPm : P.Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C w
    have himg : ∀ f : H, s.image f.1 = s := fun f => by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨g, rfl⟩ := (mem w').1 hw'
        exact (mem _).2 ⟨f * g, rfl⟩
      · rw [Finset.card_image_of_injective _ f.1.injective]
    have hmap : ∀ f : H, P.map (f.1 : K →+* K) = P := fun f => by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      conv_rhs => rw [← himg f]
      rw [Finset.prod_image fun a _ b _ h => f.1.injective h]
      rfl
    have hl : P ∈ lifts (algebraMap (fixedField H) K) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      refine ⟨⟨P.coeff n, (mem_fixedField_iff _ _).2 fun f hf => ?_⟩, rfl⟩
      have := congrArg (fun q : K[X] => q.coeff n) (hmap ⟨f, hf⟩)
      simpa [coeff_map] using this
    obtain ⟨Q, hQ, -, hm⟩ := lifts_and_degree_eq_and_monic hl hPm
    have hz : aeval z Q = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hQ, hP, eval_prod]
      exact Finset.prod_eq_zero ((mem z).2 ⟨1, rfl⟩) (by simp)
    have hs : Q.Separable := (separable_map (algebraMap _ K)).1 (by rw [hQ, hP]; exact separable_prod_X_sub_C_iff'.2 (Set.injOn_id _))
    have hsp : Splits (Q.map (algebraMap _ K)) := by rw [hQ, hP]; exact Splits.prod fun w _ => Splits.X_sub_C w
    have hd := minpoly.dvd _ z hz
    exact ⟨⟨Q, hm, by rwa [aeval_def] at hz⟩, hs.of_dvd hd, hsp.of_dvd (hm.map _).ne_zero (Polynomial.map_dvd _ hd)⟩
  exact isGalois_iff.2 ⟨⟨fun z => (key z).2.1⟩, normal_iff.2 fun z => ⟨(key z).1, (key z).2.2⟩⟩
theorem exists_profinite_galoisGroup_ringAut (F K : Type) [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
    (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (Φ : E →* RingAut K), Function.Injective Φ ∧ (∀ z, IsOpen {e | Φ e z = z}) ∧
    ∀ τ : RingAut K, (∃ e, Φ e = τ) ↔ ∀ c, τ (algebraMap F K c) = algebraMap F K c := by
  have := isGalois_fixedField_of_isAlgebraic F K ⊤
  refine ⟨K ≃ₐ[fixedField (⊤ : Subgroup (K ≃ₐ[F] K))] K, _, _, inferInstance, inferInstance, inferInstance, inferInstance, MonoidHom.mk' (fun e => e.toRingEquiv) fun _ _ => rfl,
    fun a b h => AlgEquiv.ext fun z => DFunLike.congr_fun h z, fun z => CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z z, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨e, rfl⟩ c
    exact e.commutes (algebraMap F _ c)
  · exact ⟨AlgEquiv.ofRingEquiv (f := τ) fun c => (mem_fixedField_iff _ _).1 c.2 (AlgEquiv.ofRingEquiv (f := τ) h) trivial, rfl⟩
theorem isAlgebraic_of_mem_algebraicClosure {F K : Type} (M : Type) [Field F] [Field K] [Field M] [Algebra F K] [Algebra M K] [Algebra.IsAlgebraic M K]
    (h : ∀ m, algebraMap M K m ∈ algebraicClosure F K) : Algebra.IsAlgebraic F K := by
  have : Algebra.IsAlgebraic (algebraicClosure F K) K := ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := M) z).map_of_comp_eq
    ((algebraMap M K).codRestrict (algebraicClosure F K) h) (RingHom.id K) (RingHom.ext fun _ => rfl)).isAlgebraic⟩
  exact Algebra.IsAlgebraic.trans F (algebraicClosure F K) K
theorem modelGroup_of_ev : PlaceValuesAndConjugacy → ProPGrothendieck.SurfaceActionWeightCriterion.ModelGroup := by
  intro _ p _ Y X T t B hF ht hB hl
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  have : IsAlgClosure ℚ_[p]⟮t⟯ X.Ω := ⟨inferInstance, this⟩
  let F := adjoin ℚ_[p]⟮t⟯ (B : Set T.KK)
  have aM : ∀ z ∈ fx X.Ω T.af ⊤, z ∈ algebraicClosure F T.KK := fun z hz => by
    rw [← hB] at hz
    induction hz using adjoin_induction with
    | mem x h => exact (algebraicClosure F T.KK).algebraMap_mem ⟨x, subset_adjoin _ _ h⟩
    | algebraMap x => exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) x).algebraMap.tower_top F)
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ a => exact inv_mem a
    | mul _ _ _ _ a b => exact mul_mem a b
  have : Algebra.IsAlgebraic F T.KK := by
    have := tower_isGalois_fixedField_top T
    exact isAlgebraic_of_mem_algebraicClosure (fx X.Ω T.af ⊤) fun z => aM z z.2
  obtain ⟨E, _, _, _, _, _, _, Φ, hi, ho, hΦ⟩ := exists_profinite_galoisGroup_ringAut F T.KK
  have hm : ∀ τ : RingAut T.KK, (∃ e, Φ e = τ) ↔ (∀ c : ℚ_[p]⟮t⟯, τ (algebraMap X.Ω _ c) = algebraMap X.Ω _ c) ∧ ∀ z ∈ B, τ z = z := fun τ => by
    rw [hΦ]
    refine ⟨fun h => ⟨fun c => h (algebraMap _ F c), fun z hz => h ⟨z, subset_adjoin _ _ hz⟩⟩, fun h ⟨c, hc⟩ => ?_⟩
    show τ c = c
    induction hc using adjoin_induction with
    | mem x k => exact h.2 x k
    | algebraMap x => exact h.1 x
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  have h1 := fun e => (hm (Φ e)).1 ⟨e, rfl⟩
  have ai := (algebraMap X.Ω T.KK).injective
  have : ∀ e, ∃ s : X.Au, ∀ c, Φ e (algebraMap X.Ω _ c) = algebraMap X.Ω _ (s c) := fun e =>
    ⟨((AlgEquiv.ofRingEquiv (R := ℚ_[p]⟮t⟯) (f := Φ e) (h1 e).1).restrictNormal X.Ω).restrictScalars _, fun c =>
      (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (R := ℚ_[p]⟮t⟯) (f := Φ e) (h1 e).1) X.Ω c).symm⟩
  choose π0 hπ using this
  let π : E →* X.Au := MonoidHom.mk' π0 fun a b => AlgEquiv.ext fun c => ai (by rw [AlgEquiv.mul_apply, ← hπ, ← hπ, ← hπ, map_mul, RingAut.mul_apply])
  have kM : ∀ e, ∀ z ∈ fx X.Ω T.af ⊤, Φ e z ∈ fx X.Ω T.af ⊤ := fun e z hz => by
    rw [← hB] at hz ⊢
    induction hz using adjoin_induction with
    | mem x h => rw [(h1 e).2 x h]; exact subset_adjoin _ _ h
    | algebraMap x => rw [hπ]; exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | inv _ _ a => rw [map_inv₀]; exact inv_mem a
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  choose κ0 hκ using fun e => exists_mulAut_of_preserves_fixedField T.inj T.lin.2 (Φ e) fun z => by
    rw [← tower_mem_fixedField_top_iff, ← tower_mem_fixedField_top_iff]
    exact ⟨fun h => by simpa [← RingAut.mul_apply, ← map_mul] using kM e⁻¹ _ h, kM e z⟩
  have hκ' : ∀ e d, T.af (κ0 e d) = Φ e * T.af d * (Φ e)⁻¹ := fun e d => by
    rw [eq_mul_inv_iff_mul_eq]; exact RingEquiv.ext fun z => (hκ e d z).symm
  let κ : E →* MulAut Y.Q := MonoidHom.mk' κ0 fun a b => MulEquiv.ext fun d => T.inj (by
    rw [MulAut.mul_apply, hκ', hκ', hκ', map_mul]; group)
  choose j0 hj using fun q => (hm (T.af q)).2 ⟨fun c => T.lin.1 q _, fun z hz => (tower_mem_fixedField_top_iff T z).1 (hB ▸ subset_adjoin _ _ hz) q⟩
  let j : Y.Q →* E := MonoidHom.mk' j0 fun a b => hi (by rw [map_mul, hj, hj, hj, map_mul])
  have πj : ∀ q, π (j q) = 1 := fun q => AlgEquiv.ext fun c => ai ((hπ _ c).symm.trans (by rw [show Φ (j q) = _ from hj q]; exact T.lin.1 q c))
  let Z : Ac Y := {
    E := E
    j := j
    κ := κ
    pr := X.res.comp π
    con := ⟨continuous_of_isLocallyConstant_action hi ho j0 fun z => by simpa only [hj] using isLocallyConstant_orbit_map₂ T.lin.2 z, fun a b h => T.inj (by rw [← hj, ← hj]; exact congrArg Φ h),
      CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun e c => Filter.mem_of_superset (((isLocallyConstant_orbit_map₂ ho (algebraMap X.Ω _ (X.c c))).isOpen_fiber _).mem_nhds (show _ = Φ e _ from rfl)) fun y hy =>
        X.c.injective (ai (by
          show algebraMap _ _ (X.c (X.res (π0 y) c)) = algebraMap _ _ (X.c (X.res (π0 e) c))
          rw [c_res_eq_apply_c, c_res_eq_apply_c, ← hπ, ← hπ]; exact hy))⟩
    inn := fun e q => ⟨hi (by
      rw [map_mul, map_mul, map_inv]
      show Φ (j0 (κ0 e q)) = Φ e * Φ (j0 q) * _
      rw [hj, hj, hκ']), by rw [MonoidHom.comp_apply, πj, map_one]⟩ }
  refine ⟨Z, π, Φ, ⟨hF, fun e => ⟨hπ e, hκ e, by simp⟩, hj, ho, le_antisymm (fun e he => ?_) ?_, rfl⟩, le_antisymm ?_ fun s hs => ?_, fun e => (h1 e).2⟩
  · obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (Φ e) fun z hz => by
      rw [← tower_mem_fixedField_iff, ← hB] at hz
      induction hz using adjoin_induction with
      | mem x k => exact (h1 e).2 x k
      | algebraMap x => rw [hπ, show π0 e = 1 from he]; rfl
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b]
    exact ⟨d, hi ((hj d).trans hd)⟩
  · rintro _ ⟨q, rfl⟩
    exact πj q
  · rintro _ ⟨e, rfl⟩
    refine mem_Fx_iff_forall_apply_eq.2 fun x hx => ai ?_
    rw [show x = t from hx]
    exact (hπ e t).symm.trans ((h1 e).1 ⟨t, mem_adjoin_simple_self _ _⟩)
  · obtain ⟨τ, -, h2, -, h3⟩ := hl s hs
    obtain ⟨e, rfl⟩ := (hm τ).2 ⟨fun ⟨c, hc⟩ => by
      rw [h2]
      congr 1
      show s c = c
      induction hc using adjoin_induction with
      | mem x k => exact mem_Fx_iff_forall_apply_eq.1 hs x k
      | algebraMap x => exact s.commutes x
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b], h3⟩
    exact ⟨e, AlgEquiv.ext fun c => ai ((hπ e c).symm.trans (h2 c))⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
