import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.RootsPrimeToP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem exists_profinite_hom_range_eq_fixing (hp : p ≠ 2) (X : ClosedCurveField p) {t : X.Ω} (ht : Transcendental (Qb p) t) (S : Set X.Ω) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : TotallyDisconnectedSpace E) (ι : E →* X.Au),
    Tendsto ι (𝓝 1) (nearOneFilter₂ X) ∧ ∀ s, s ∈ X.PointwiseFixingSubgroup (insert t S) ↔ ∃ e, ι e = s := by
  let F := IntermediateField.adjoin ℚ_[p] (insert t S)
  have al := ((ev_holds₂ p X hp).2 t ht).1
  have : Algebra.IsAlgebraic F X.Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le
    (A := (IntermediateField.adjoin ℚ_[p] {t}).toSubalgebra) (B := F.toSubalgebra) (IntermediateField.adjoin.mono _ _ _ (by simp))⟩
  have : IsAlgClosure F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  refine ⟨X.Ω ≃ₐ[F] X.Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, .mk' (fun e => e.restrictScalars ℚ_[p]) fun _ _ => rfl,
    fun A ⟨T, f, k⟩ => mem_map.2 (mem_of_superset ((eventually_all_finite f).2 fun z _ =>
    (stabilizer_isOpen_of_isIntegral (K := F) z).mem_nhds (Subgroup.one_mem _)) fun e he => k _ (mem_Fx_iff_forall_apply_eq.2 he)), fun s => ⟨fun hs => ⟨{ s with commutes' := fun z => ?_ }, rfl⟩, ?_⟩⟩
  · have : F ≤ IntermediateField.fixedField (X.PointwiseFixingSubgroup (insert t S)) := IntermediateField.adjoin_le_iff.2 fun y hy g => mem_Fx_iff_forall_apply_eq.1 g.2 y hy
    exact this z.2 ⟨s, hs⟩
  · rintro ⟨e, rfl⟩
    exact mem_Fx_iff_forall_apply_eq.2 fun z hz => e.commutes ⟨z, IntermediateField.subset_adjoin _ _ hz⟩
theorem exists_compact_group_conj_stable {Y : ClosedProPSurfaceGroup p} (st : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (sy' : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) {X : ClosedCurveField p} (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) (S₀ : Set X.Ω) (f₀ : S₀.Finite) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : TotallyDisconnectedSpace E) (k : E →* MulAut Y.Q) (S : Set X.Ω), S.Finite ∧ S₀ ⊆ S ∧
      (∀ κ, κ ∈ A.GaloisInducedAutomorphisms S ∧ IsTrivialOnHoms p O κ ↔ ∃ e, k e = κ) ∧ (∀ e, ActsTriviallyOnFrattiniQuotient p O (k e)) ∧ (∀ u, Continuous fun e => k e u) ∧ ∀ κ ∈ A.GaloisInducedAutomorphisms S, ∃ c : E →* E, ∀ e, k (c e) = κ * k e * κ⁻¹ := by
  have hp := Y.odd
  obtain ⟨⟨d, y, l, H⟩, -⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y st sy' ch
  obtain ⟨N, hN⟩ := exists_openSubgroup_trivialOnFrattini H sy'.1 ch
  obtain ⟨⟨-, uq, nr, -⟩⟩ : Nonempty _ := ⟨galoisActionAndLayers_holds p X hp Y.Q A tg⟩
  obtain ⟨S, fS, hS⟩ := (nr N).1
  obtain ⟨E, _, _, _, _, _, ι, ti, hι⟩ := exists_profinite_hom_range_eq_fixing hp X A.mp.rc.1 (S ∪ S₀)
  choose κ g1 g2 using fun e => hS (ι e) (Fx_le_Fx_of_subset (Set.subset_union_left.trans (Set.subset_insert _ _)) ((hι _).2 ⟨e, rfl⟩))
  have sm := fun e => hN _ (g1 e).1 (g2 e)
  obtain ⟨k, rfl⟩ : ∃ k : E →* MulAut Y.Q, ⇑k = κ := ⟨.mk' κ fun a b => uq _ _ _ (g1 _) (map_mul ι a b ▸ galoisAction_mul (g1 a) (g1 b)), rfl⟩
  have km : ∀ e, ∀ u ∈ O, k e u ∈ O := fun e u => ((sm e).2.1 u).2
  have kc : ∀ u, Continuous fun e => k e u := fun u => continuous_iff_continuousAt.2 fun g => by
    have kt : Tendsto (k · u) (𝓝 1) (𝓝 u) := tendsto_nhds.2 fun W w hu => by
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (w.preimage (continuous_const_mul u)) (by simpa using hu)
      exact (ti.eventually (p := fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ U.toOpenSubgroup) (nr U.toOpenSubgroup).1).mono fun e ⟨κ', a, b⟩ => by simpa [uq _ _ _ a (g1 e)] using hU (b u)
    exact (((g1 g).1.tendsto u).comp (kt.comp ((continuous_const_mul g⁻¹).tendsto' _ _ (inv_mul_cancel g)))).congr fun a => by simp
  have gl : ∀ κ ∈ A.GaloisInducedAutomorphisms (insert A.t (S ∪ S₀)), ∃ e, k e = κ := fun κ ⟨s, a, b⟩ => ((hι s).1 a).imp fun e q => uq _ _ _ (q ▸ g1 e) b
  let T : Subgroup E :=
    { carrier := {e | ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → ∀ u ∈ O, l (k e u) = l u}
      one_mem' := fun _ _ _ _ => by simp
      mul_mem' := fun {a b} s t l z u m => by rw [map_mul, MulAut.mul_apply, s l z _ (km b u m), t l z u m]
      inv_mem' := fun {a} s l z u m => by rw [← s l z _ (km a⁻¹ u m)]; simp }
  have : T.Normal := ⟨fun n s g l z u m => by simpa using s _ (dp_comp ch (g1 g).1 z) _ (km g⁻¹ u m)⟩
  have : CompactSpace T := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    show IsClosed {e | ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → ∀ u ∈ O, l (k e u) = l u}
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun l (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) => isClosed_biInter fun u m => isClosed_eq (z.2.1.comp_continuous (kc u) fun e => km e u m) continuous_const))
  refine ⟨T, _, _, inferInstance, inferInstance, inferInstance, k.comp T.subtype, _, (fS.union f₀).insert A.t, Set.subset_union_right.trans (Set.subset_insert _ _), fun κ => ⟨fun ⟨a, b⟩ => ?_, ?_⟩,
    fun e => sm e, fun u => (kc u).comp continuous_subtype_val, fun κ a => ?_⟩
  · obtain ⟨e, rfl⟩ := gl κ a
    exact ⟨⟨e, b.2⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨⟨_, (hι _).2 ⟨e, rfl⟩, g1 e⟩, (g1 e).1, e.2⟩
  · obtain ⟨g, rfl⟩ := gl κ a
    exact ⟨(MulAut.conjNormal g).toMonoidHom, fun e => by simp⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h} (H : analyticCocycleFamilyData p O x i) (en : EnumeratesComplementOfPair₂ i e)
include H en
theorem actionMatrix_inv_scalar_of_isTrivialOnHoms_inv {n : MulAut Q} (t : IsTrivialOnHoms p O n⁻¹) (s : ActsByScalars p O n) (ψ : CharacterSpace₂ p O) : ∃ a : ℂ_[p], my O x i e n⁻¹ ψ.1 = a • 1 := by
  obtain ⟨a, s⟩ := s ψ
  refine ⟨a * _, .trans ?_ ((congrArg (a • ·) (actionMatrix_one_eq_smul_one H.U en ψ.2.1)).trans (smul_smul _ _ _))⟩
  ext j k
  obtain ⟨b, f⟩ := s _ (H.U.k ψ.2.1 i (e k))
  have f' : ∀ j, kc O x i ψ.1 (e k) (n (x j)) = a * kc O x i ψ.1 (e k) (x j) + b * (ψ.1 (x j) - 1) := fun j => eq_add_of_sub_eq' (f _ (H.U.m j))
  rw [Matrix.smul_apply, my_apply, my_apply, character_comp_eq_of_tv H t]
  show signedCocycleCoordinates x i e ψ.1 (kc O x i ψ.1 (e k) ∘ n) j = a * signedCocycleCoordinates x i e ψ.1 (kc O x i ψ.1 (e k)) j
  simp only [signedCocycleCoordinates, Function.comp, f']
  ring
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
theorem galois_conj_matrix_eq_smul {X : ClosedCurveField p} {A : Cu X Q} {F : Type} [Field F] [Algebra (AnalyticFunctionAlgebra₂ p O) F] [IsFractionRing (AnalyticFunctionAlgebra₂ p O) F] {σ : A.E → F ≃+* F} {m : A.E → GL (Fin r) F}
    (km : ∀ g, (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ g (algebraMap _ _ φ) = algebraMap _ _ φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (g.1.2 u) = X.res g.1.1 • ψ.1 u) → φ'.1 ψ' = X.res g.1.1 • φ.1 ψ) ∧
      ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), (m g).1 = a.map (algebraMap _ _) ∧ ∀ ψ j k, (a j k).1 ψ = my O x i e g.1.2 ψ.1 j k)
    (g : A.E) {n : MulAut Q} (tn : IsTrivialOnHoms p O n) (tn' : IsTrivialOnHoms p O (g.1.2 * n * g.1.2⁻¹)) {a a' : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)}
    (ha : ∀ ψ, a.map (·.1 ψ) = my O x i e n ψ.1) (ha' : ∀ ψ, a'.map (·.1 ψ) = my O x i e (g.1.2 * n * g.1.2⁻¹) ψ.1) :
    ∃ c : F, (m g).1 * (a.map (algebraMap _ F)).map (σ g) * (m g)⁻¹.1 = c • a'.map (algebraMap _ F) := by
  have ch := H.ch
  have := H.dm
  let w : Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, H.W u⟩
  have d0 : algebraMap _ F ((w (x i) - 1) ^ 2) ≠ 0 := by
    obtain ⟨ξ, k⟩ := H.d
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (pow_ne_zero _ fun e => k (sub_eq_zero.1 (congrFun (congrArg Subtype.val e) ξ)))
  obtain ⟨⟨s, κ⟩, ga⟩ := g
  obtain ⟨k1, M, eM, hM⟩ := km ⟨⟨s, κ⟩, ga⟩
  choose τ t1 t2 using k1
  have kc : Continuous κ := ga.1
  have K : ((w (x i) - 1) ^ 2) • (M * a.map τ) = ((w (κ (x i)) - 1) ^ 2) • (a' * M) := matrix_ext_of_map_apply fun ψ => by
    let ξ : CharacterSpace₂ p O := ⟨fun u => galoisExtendCompletion (X.res s)⁻¹ (ψ.1 (κ u)), dp_z0 (dp_gal (galoisExtendCompletion_continuous _) (dp_comp ch kc ψ.2.1)), fun u k => (congrArg _ (ψ.2.2 _ (mt (ch κ kc u).1 k))).trans (map_zero _)⟩
    have e1 : (fun u => galoisExtendCompletion (X.res s) (ξ.1 u)) = ψ.1 ∘ κ := funext fun u => smul_inv_smul (X.res s) (ψ.1 (κ u))
    have e2 : (a.map τ).map (·.1 ψ) = my O x i e n (ψ.1 ∘ κ) := by
      ext i j
      rw [← e1, actionMatrix_ringHom_comp_character H.U ch tn.1 ξ.2.1 (galoisExtendCompletion_continuous _), ← ha]
      exact t2 _ ξ ψ fun u => (congrFun e1 u).symm
    have e3 : M.map (·.1 ψ) = my O x i e κ ψ.1 := by ext i j; exact hM ψ i j
    have e4 := actionMatrix_mul_eq_smul_actionMatrix H.U en ch tn'.1 kc (dp_sym kc) ψ.2.1
    rw [character_comp_eq_of_tv H tn', show ψ.1 _ = ψ.1 (x i) from congrFun (character_comp_eq_of_tv H tn' ψ) _, inv_mul_cancel_right] at e4
    rw [matrix_map_eval_smul, matrix_map_eval_smul, matrix_map_eval_mul, matrix_map_eval_mul, e2, e3, ha', e4, actionMatrix_mul_eq_smul_actionMatrix H.U en ch kc tn.1 (dp_sym tn.1) ψ.2.1, smul_smul, smul_smul, mul_comm]
    rfl
  have K' := congrArg (Matrix.map · (algebraMap _ F)) K
  simp only [matrix_map_smul_ringHom, Matrix.map_mul] at K'
  have e5 : (a.map (algebraMap _ F)).map (σ ⟨⟨s, κ⟩, ga⟩) = (a.map τ).map (algebraMap _ F) := by ext i j; exact t1 _
  rw [← eM] at K'
  exact ⟨_, by rw [e5, (eq_inv_smul_iff₀ d0).2 K', smul_smul, smul_mul_assoc, Units.mul_inv_cancel_right]⟩
end ProPGrothendieck.HyperbolicCurves
