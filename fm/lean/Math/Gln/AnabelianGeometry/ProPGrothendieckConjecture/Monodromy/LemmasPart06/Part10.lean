import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function Multiplicative ProPGrothendieck.CharacterVariety ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
theorem rk_of (fa : FormsOnDisc) (ta : TA) (sh : FormPartsFromBelow) (cn : D.PointsOfFlatLemma) : SurfaceRankStatement := by
  rintro p hp Y U g x o s e S c ⟨ce, se, -⟩
  classical
  choose C hC using fun a : U => (cn p 2).2 (ℤ_[p] ∙ p ^ c • (e a).toAdd, e0 p 2)
  refine ⟨(∑ a ∈ S, C a + 1) * (2 * g), fun n O g' h x' τ ⟨le, mO, ct, st, k⟩ s' => ?_⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have oN : IsOpen (O.subgroupOf U : Set U) := by
    convert isOpen_iInter_of_finite fun i => (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-n : ℤ) (NeZero.ne (p : ℝ)))).preimage ((continuous_apply i).comp ce)
    ext y; simp [Subgroup.mem_subgroupOf, mO, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]; rfl
  have ke : e.ker ≤ O.subgroupOf U := fun y i => (mO y).2 (by simp [show e y = 1 from i])
  have : (O.subgroupOf U).Normal := ⟨fun y i z => (mO (z * y * z⁻¹)).2 (by simpa using (mO y).1 i)⟩
  have oO : IsOpen (O : Set Y.Q) := Subgroup.map_subgroupOf_eq_of_le le ▸ o.isOpenMap_subtype_val _ oN
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  obtain ⟨fi, sh⟩ := sh p U _ oN ((Abelianization.commutator_subset_ker e).trans ke)
  have mf := fun {ψ} => fi.mem_toFinset (a := ψ)
  let T := fi.toFinset.filter (¬ Gd S c ·)
  let r := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion le)
  have t : ∀ T' ⊆ fi.toFinset, FiniteDimensional ℂ_[p] ↥(T'.sup fun ψ => (ContinuousTwistedCocycles ψ).map r) ∧ finrank ℂ_[p] ↥(T'.sup fun ψ => (ContinuousTwistedCocycles ψ).map r) ≤ T'.card * (2 * g) := fun T' => T'.cons_induction_on (fun _ => by rw [Finset.sup_empty]; exact ⟨inferInstance, by simp⟩) fun ψ T' _ i j => by
    obtain ⟨j, j'⟩ := Finset.cons_subset.1 j
    obtain ⟨_, i⟩ := i j'
    have inj : Injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] x).domRestrict (ContinuousTwistedCocycles ψ)) := ((ta p Y U g x o s).2.2.1 ψ (continuous_of_continuousAt_one ψ (continuousAt_const.congr (mem_of_superset (oN.mem_nhds (one_mem _)) fun y m => (mf.1 j m).symm)))).1.2.1.injective
    have := FiniteDimensional.of_injective _ inj
    rw [Finset.sup_cons, Finset.card_cons, add_mul, add_comm]
    exact ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank ..).trans (add_le_add ((Submodule.finrank_map_le ..).trans (by simpa [two_mul] using LinearMap.finrank_le_finrank_of_injective inj)) i)⟩
  obtain ⟨_, t⟩ := t T (Finset.filter_subset ..)
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun i y => zC p ((τ y).toAdd i))
  have z : ContinuousTwistedCocycles (1 : O →* ℂ_[p]) ≤ .span _ (Set.range fun i y => zC p ((τ y).toAdd i)) ⊔ T.sup fun ψ => (ContinuousTwistedCocycles ψ).map r := fun l m => by
    obtain ⟨d, d1, d2⟩ := sh (fun y => l ⟨y.1, y.2⟩) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun u v => (continuous_and_cocycle_of_mem_Zc₂ m).2 ⟨_, u.2⟩ ⟨_, v.2⟩⟩)
    rw [show l = ∑ ψ ∈ fi.toFinset, r (d ψ) from funext fun y => (d2 ⟨⟨y, le y.2⟩, y.2⟩).trans ((finsum_mem_eq_finite_toFinset_sum _ fi).trans (Finset.sum_apply y _ fun ψ => r (d ψ)).symm)]
    refine sum_mem fun ψ i => (em (Gd S c ψ)).elim (fun j => Submodule.mem_sup_left ?_) fun j => Submodule.mem_sup_right (Finset.le_sup (f := fun ψ => (ContinuousTwistedCocycles ψ).map r) (Finset.mem_filter.2 ⟨i, j⟩) ⟨_, (d1 ψ (mf.1 i)).1, rfl⟩)
    have a := (d1 ψ (mf.1 i)).1
    obtain ⟨ξ, q⟩ := (fa p h O τ (r (d ψ)) ct st).1.1 ⟨Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ a).1.comp (continuous_inclusion le), fun u v => ((continuous_and_cocycle_of_mem_Zc₂ a).2 ⟨u, le u.2⟩ ⟨v, le v.2⟩).trans (by rw [show ψ ⟨u, le u.2⟩ = 1 from mf.1 i u.2]; rfl)⟩,
      fun y w => (k y ⟨y, le y.2⟩ rfl).1 w ψ (mf.1 i) j _ a⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨ξ, funext fun y => (Finset.sum_apply ..).trans (q y).symm⟩
  have := Submodule.finiteDimensional_of_le z
  have b := LinearMap.finrank_le_finrank_of_surjective (f := (LinearMap.funLeft ℂ_[p] ℂ_[p] x').domRestrict (ContinuousTwistedCocycles (1 : O →* ℂ_[p]))) fun w => let ⟨d, m, q⟩ := ((ta p Y O g' x' oO s').2.2.1 1 continuous_const).1.2.2 (show mu _ w = 0 by simp [mu]); ⟨⟨d, m⟩, q⟩
  refine le_trans (by simpa [two_mul] using b) ((Submodule.finrank_mono z).trans ((Submodule.finrank_add_le_finrank_add_finrank ..).trans (add_le_add ((finrank_range_le_card _).trans_eq (Fintype.card_fin h))
    (t.trans ((Nat.mul_le_mul_right _ ?_).trans_eq (mul_right_comm _ (p ^ n) _))))))
  have : Inhabited (D.Pt p 2) := ⟨e0 p 2⟩
  choose! ev e1 e2 using fun (ψ : U →* ℂ_[p]) (i : ψ ∈ fi.toFinset) => show ∃ ev : D.Pt p 2, IsPointOfLevel ev n ∧ ∀ y, ev (th p (e y).toAdd) = ψ y by
    obtain ⟨f, q⟩ : ∃ f : _ →* ℂ_[p]ˣ, ∀ y, f (e y) = ψ.toHomUnits y := ⟨_, e.liftOfRightInverse_comp_apply _ (rightInverse_surjInv se) ⟨ψ.toHomUnits, fun y m => Units.ext (mf.1 i (ke m))⟩⟩
    exact (existsUnique_point_of_character ((Units.coeHom _).comp f) (MonoidHom.ext (se.forall.2 fun y => by simpa [q] using mf.1 i (x := y ^ p ^ n) ((mO (y ^ p ^ n)).2 (by simp))))).exists.imp fun _ => .imp_right fun w y => (w _).trans (congrArg Units.val (q y))
  have P := pow_pos hp.out.pos n
  refine (Finset.card_le_card (t := insert 1 (S.biUnion fun a => fi.toFinset.filter fun ψ => ψ a ^ p ^ c = 1 ∧ ψ a ≠ 1)) fun ψ i => ?_).trans ((Finset.card_insert_le ..).trans (add_one_mul _ (p ^ n) ▸ add_le_add (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun a _ => ?_).trans_eq (Finset.sum_mul S C (p ^ n)).symm)) P))
  · obtain ⟨i, j⟩ := Finset.mem_filter.1 i
    simpa [Gd, -Set.Finite.mem_toFinset, i, or_iff_not_imp_left] using j
  obtain i | i := eq_or_ne (e a) 1
  · exact (Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun ψ j w => w.2 (mf.1 j (ke i)))).trans_le zero_le
  refine le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul ((Set.ncard_coe_finset _).symm.trans_le (Set.ncard_le_ncard_of_injOn ev (fun ψ j => ?_) (fun ψ j ψ' j' q => MonoidHom.ext fun y => by rw [← e2 ψ (Finset.mem_filter.1 j).1, q, e2 ψ' (Finset.mem_filter.1 j').1])
    ((Set.finite_of_ncard_ne_zero (((cn p 2).1 n).trans_ne (NeZero.ne _))).subset fun _ => (·.1)))) (Nat.pow_le_pow_right hp.out.pos (Nat.le_mul_of_pos_left _ (Submodule.one_le_finrank_iff.2 (mt Submodule.span_singleton_eq_bot.1 (smul_ne_zero (NeZero.ne _) i)))))) ((hC a n).trans_eq (by ring))) P
  obtain ⟨j, w, -⟩ := Finset.mem_filter.1 j
  refine ⟨e1 ψ j, ⟨n, e1 ψ j⟩, fun v m => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.mem_span_singleton.1 m
  rw [origin_groupLike, ev_th_eq_of_pow_dvd_sub (e1 ψ j) (b := v.appr n • p ^ c • (e a).toAdd) fun i => by simpa [← sub_mul] using (Ideal.mem_span_singleton.1 (v.appr_spec n)).mul_right _, groupElement_nsmul, groupElement_nsmul, map_pow, map_pow, e2 ψ j, w, one_pow]
end ProPGrothendieck.MonodromyTensorLemmas.P
