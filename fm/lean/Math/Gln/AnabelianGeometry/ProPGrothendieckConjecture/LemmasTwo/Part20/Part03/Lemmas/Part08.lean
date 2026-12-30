import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.PermutationOfCusps

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open IntermediateField ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.A.P
open scoped commutatorElement
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {Y : CurveTowers.A.P.Su p} {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Y.Q} {T : BranchedGaloisCover (Qb p) Y.Q} {ε : T.KK →ₐ[Qb p] Ω}
theorem exists_model_containing_finset (G : HyperbolicCurves.IsProPCurveGroup p C h) (t : brT h T ε) (Z : Finset Ω) (hZ : ∀ z ∈ Z, z ∈ M) (ka : ∀ γ : RingAut Ω, (∀ z ∈ Z, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) →
    ∀ u ∈ h.ker, ∃ v ∈ h.ker, ∀ z, v.1 (γ z) = γ (u.1 z)) : ∃ N, CurveTowers.A.P.IsModelSubfield T N ∧ ∀ z ∈ Z, ∃ w ∈ N, ε w = z := by
  classical
  have := G.1.2.2.2.1
  have e := map_fixedField_top_eq G t
  obtain ⟨S, hS⟩ := G.1.1
  let B := (Z ∪ S).preimage ε ε.injective.injOn
  obtain ⟨N, hN⟩ : ∃ N, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) T.KK (algebraMap _ _ c)) := ⟨_, rfl⟩
  have zm : ∀ z ∈ Z ∪ S, z ∈ M := fun z m => (Finset.mem_union.1 m).elim (hZ z) fun o => hS.le (subset_adjoin _ _ o)
  have n1 : ∀ z ∈ Z ∪ S, ∃ w ∈ N, ε w = z := fun z m => by
    obtain ⟨w, -, rfl⟩ := e.ge (zm z m)
    exact ⟨w, hN.ge (Subfield.subset_closure (.inl (Finset.mem_preimage.2 m))), rfl⟩
  have n2 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  refine ⟨N, ⟨⟨B, hN⟩, le_antisymm (adjoin_le_iff.2 (hN.trans_le ((Subfield.closure_le (t := (fx (Qb p) T.af ⊤).toSubfield)).2 ?_))) fun z m => (apply_mem_map_intermediateField_iff₂ (ε := ε)).1 ?_, ?_⟩,
    fun z m => n1 z (Finset.mem_union_left _ m)⟩
  · rintro z (m | ⟨c, rfl⟩)
    · exact apply_mem_map_intermediateField_iff₂.1 (e.ge (zm _ (Finset.mem_preimage.1 m)))
    · exact IntermediateField.algebraMap_mem _ _
  · refine (hS.ge.trans (adjoin_le_iff.2 fun y o => ?_)) (e.le (apply_mem_map_intermediateField_iff₂.2 m))
    obtain ⟨w, a, rfl⟩ := n1 y (Finset.mem_union_right _ o)
    exact apply_mem_map_intermediateField_iff₂.2 (subset_adjoin _ _ a)
  let _ : Algebra T.KK Ω := ε.toRingHom.toAlgebra
  have le : M ≤ (algebraicClosure N Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).map_of_comp_eq
      (((algebraMap (Qb p) T.KK).comp (algebraMap ℚ_[p] _)).codRestrict N n2) (algebraMap (Qb p) Ω) (RingHom.ext fun c => ε.commutes _)).isAlgebraic := hS.ge.trans (adjoin_le_iff.2 fun y o => by
    obtain ⟨w, a, rfl⟩ := n1 y (Finset.mem_union_right _ o)
    exact (algebraicClosure N Ω).algebraMap_mem ⟨w, a⟩)
  have := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) (algebraicClosure N Ω) fun a => le a.2
  have : IsAlgClosure N Ω := ⟨inferInstance, .trans N (algebraicClosure N Ω) Ω⟩
  have : Normal N (IsScalarTower.toAlgHom N T.KK Ω).fieldRange := normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨z, m, rfl⟩
    refine (t.2 (σ z)).1 fun u o => ?_
    obtain ⟨v, c, b⟩ := ka σ.symm.toRingEquiv (fun z m => let ⟨w, a, b⟩ := n1 z (Finset.mem_union_left _ m); b ▸ σ.symm.commutes ⟨w, a⟩) (fun c => ε.commutes _ ▸ σ.symm.commutes ⟨_, n2 c⟩) u o
    have := b (σ z)
    rw [show σ.symm.toRingEquiv (σ z) = z from σ.symm_apply_apply z, (t.2 z).2 m v c] at this
    exact (σ.eq_symm_apply.1 this).symm
  exact .of_algEquiv (h := this) (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom N T.KK Ω)).symm
end
theorem tw_holds : TowerAtEachPlace := by
  intro p _ Y K Ω E _ _ _ _ _ _ _ _ X ι c t
  refine c fun F _ _ _ M C h mc lo => ?_
  have : Pf Y.Q := {}
  obtain ⟨G, x0, y0, ne⟩ := CurveTowers.A.q2_gh mc
  have := G.1.2.2.2.1
  obtain ⟨g, n, S, V, T, ε, m, bt, gn⟩ := exists_surface_tower_genus Y.odd G
  have iv : ∀ U, IsPlaceTrivialOnConstants (Qb p) U → AbsoluteGenusZero.InertiaImage h U = {1} := fun U u => by
    have a : AbsoluteGenusZero.InertiaImage h U ∈ CuspGroups₄ X.S := mc.2.2.2.2.2.ge ⟨U, u, rfl⟩
    rcases a with e | ⟨i, -⟩
    · exact e
    · exact i.elim0
  have k3 := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S (u := x0) (v := y0) fun o => ne (commutatorElement_eq_one_iff_mul_comm.1 o)
  obtain rfl : n = 0 := by
    by_contra n0
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero n0⟩
    have e1 : S.c i (Multiplicative.ofAdd 1) = 1 := by
      have a : S.c i (Multiplicative.ofAdd 1) ∈ AbsoluteGenusZero.InertiaImage h (V i) := (m.1 i).2.1.ge ⟨_, rfl⟩
      rwa [iv _ (m.1 i).1] at a
    exact one_ne_zero (Multiplicative.ofAdd.injective (((CuspidalExtension.unitriangular_CU_holds p g n Y.Q S (by omega)).2.2 i).1 (e1.trans (map_one _).symm)))
  obtain rfl : g = Y.g := (OrbifoldSurfaceGroup.surfaceMarkingGenusComparison_holds p g Y.g 0 Y.Q S X.S).1
  let Z : CurveTowers.A.P.Su p := { Q := Y.Q, g := Y.g, nn := fun _ => 2, odd := Y.odd, pro := Y.pro, sf := ⟨fun _ => le_rfl, (CuspidalExtension.unitriangular_CU_holds p _ _ _ X.S (by omega)).1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact X.S.dense⟩ }
  have auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g := ⟨gn, fun O d mv => by
    obtain ⟨U, u, e⟩ := (place_comap_and_exists_conj h.ker (isClosed_eq G.2.1 continuous_const) ε bt.2).1 O.1 (place_of_algebraMap_mem_of_ne_top O.2.1 O.2.2)
    have a := (Kv_iff_mem_Iv (Y := Z) G bt u e d).1 fun a => (mv a).symm
    rwa [iv U u] at a⟩
  obtain ⟨B, -, hB, lo'⟩ := CurveTowers.A.exists_actsAsExtensionElement_of_fixes mc (SetLike.ext X.ex) lo ∅ (by simp)
  obtain ⟨N, md, nz⟩ := exists_model_containing_finset (Y := Z) G bt B (fun z o => hB.le (subset_adjoin _ _ o)) fun γ a b u o => by
    obtain ⟨e, -, xr⟩ := lo' γ a b
    obtain ⟨v, v1, v2⟩ := xr u
    refine ⟨v, X.inj ?_, v1⟩
    change X.j (h v) = e * X.j (h u) * e⁻¹ at v2
    rw [show h u = 1 from o, map_one, mul_one, mul_inv_cancel] at v2
    exact v2.trans (map_one _).symm
  refine t T N auxiliaryFullCondition md fun τ => ?_
  let _ : Algebra T.KK F := ε.toRingHom.toAlgebra
  have := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) ε.fieldRange fun a => (bt.2 _).1 fun s _ => s.1.commutes a
  have : IsAlgClosure T.KK F := ⟨inferInstance, ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := ε.fieldRange) z).map_of_comp_eq (AlgEquiv.ofInjectiveField ε).symm.toRingHom (.id F)
    (RingHom.ext fun w => congrArg Subtype.val ((AlgEquiv.ofInjectiveField ε).apply_symm_apply w))).isAlgebraic⟩⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : RingAut F, ∀ w, γ (ε w) = ε (τ w) := ⟨_, IsAlgClosure.equivOfEquiv_algebraMap F F τ.toRingEquiv⟩
  have nq : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => md.1.elim fun B e => e.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  obtain ⟨e, ⟨r, r1, r2⟩, xr⟩ := lo' γ (fun z o => by
    obtain ⟨w, a, rfl⟩ := nz z o
    exact (hγ w).trans (congrArg ε (τ.commutes ⟨w, a⟩))) fun c => by
    rw [← ε.commutes]
    exact (hγ _).trans (congrArg ε (τ.commutes ⟨_, nq c⟩))
  refine ⟨e, fun y => ε.injective ?_, fun d d' dd a => ε.injective ?_⟩
  · calc ε (algebraMap (Qb p) T.KK (ι (X.π.toMonoidHom e y))) = algebraMap (Qb p) F (r (ι y)) := (ε.commutes _).trans (congrArg _ (r2 y))
      _ = γ (algebraMap (Qb p) F (ι y)) := (r1 _).symm
      _ = γ (ε (algebraMap (Qb p) T.KK (ι y))) := congrArg γ (ε.commutes _).symm
      _ = _ := hγ _
  · obtain ⟨u, rfl⟩ := G.2.2.1 d
    obtain ⟨v, v1, v2⟩ := xr u
    obtain rfl : h v = d' := X.inj (v2.trans dd.symm)
    calc ε (τ (T.af (h u) a)) = γ (ε (T.af (h u) a)) := (hγ _).symm
      _ = γ (u.1 (ε a)) := congrArg γ (bt.1 u a)
      _ = v.1 (γ (ε a)) := (v1 _).symm
      _ = v.1 (ε (τ a)) := congrArg v.1 (hγ a)
      _ = ε (T.af (h v) (τ a)) := (bt.1 v _).symm
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
