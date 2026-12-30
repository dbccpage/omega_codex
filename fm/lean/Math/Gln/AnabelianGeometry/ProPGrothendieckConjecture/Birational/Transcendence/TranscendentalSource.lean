import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PurityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.RootOrder

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem pt_gt (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (ι : k →+* ℚ_[p]) : ∀ (n : ℕ) (L : Type) [Field L], IsGaloisOrFiniteTower k n L → HyperbolicCurves.IsGaloisTowerOverSubPadic p n L
  | 0, L, _, ⟨_, _⟩ => OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p k L ⟨ℚ_[p], _, _, fg_top _ _, ⟨ι⟩⟩ (fg_top _ _)
  | n + 1, L, _, ⟨M, _, _, a, t⟩ => by
    rcases a with a | a
    · exact ⟨M, _, _, a, pt_gt p k ι n M t⟩
    · exact ⟨L, _, _, inferInstance, HyperbolicCurves.gt_of_fg_extension n M L (pt_gt p k ι n M t) (fg_top _ _)⟩
theorem base_field_conditions_of_tower (ts : TowerGivesGroupChain) (p n : ℕ) [Fact p.Prime] (X : Fd) (h : X.HasTowerConstantField p n) : HyperbolicCurves.IsGaloisTowerOverSubPadic p n X.L ∧ HyperbolicCurves.MissesAlgebraicNumber X.L := by
  obtain ⟨c, t | t⟩ := h
  · obtain ⟨i, _, _, a, -⟩ := ts ℚ X.L (AlgebraicClosure X.L) n t
    obtain rfl : i = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    exact ⟨pt_gt p ℚ (algebraMap _ _) n _ t, (HyperbolicCurves.nonclosedMissesAlgebraic_holds p X.L c).1 a⟩
  · obtain ⟨i, _, _, a, -⟩ := ts ℚ_[p] X.L (AlgebraicClosure X.L) n t
    exact ⟨pt_gt p ℚ_[p] (.id _) n _ t, (HyperbolicCurves.nonclosedMissesAlgebraic_holds p X.L c).2 a⟩
theorem pt_tr {K Ω Ω' : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω]
    (F' : IntermediateField K Ω') [Algebra.IsAlgebraic F' Ω'] (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) (α : (Ω ≃ₐ[F] Ω) ≃ₜ* (Ω' ≃ₐ[F'] Ω')) (fg : F'.FG) (tr : Algebra.trdeg K F' ≠ 0)
    (h : ∀ s, ∀ x y : algebraicClosure K Ω', (y : Ω') = α s x → (e y : Ω) = s (e x)) : Algebra.trdeg K F ≠ 0 := fun o => tr (by
  have : IsAlgClosure F' Ω' := ⟨inferInstance, inferInstance⟩
  have : IsGalois F' Ω' := {}
  have : Algebra.IsAlgebraic K F := trdeg_eq_zero_iff.1 o
  have al : Algebra.IsAlgebraic K Ω := .trans K F Ω
  obtain ⟨S, hS⟩ := fg
  have le : ∀ x ∈ F', x ∈ adjoin (algebraicClosure K Ω') (S : Set Ω') := fun x m =>
    (adjoin_le_iff (F := K) (T := (adjoin (algebraicClosure K Ω') (S : Set Ω')).restrictScalars K)).2 (subset_adjoin (algebraicClosure K Ω') _) (hS.ge m)
  have tp : adjoin (algebraicClosure K Ω') (S : Set Ω') = ⊤ := eq_top_iff.2 fun x _ => by
    let M : IntermediateField F' Ω' := (adjoin (algebraicClosure K Ω') (S : Set Ω')).toSubfield.toIntermediateField fun y => le _ y.2
    show x ∈ M
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, mem_fixedField_iff]
    intro s' m
    obtain ⟨s, rfl⟩ := α.surjective s'
    have : s = 1 := AlgEquiv.ext fun z => by
      obtain ⟨y, q⟩ := e.surjective ⟨z, mem_algebraicClosure_iff.2 (al.1 z)⟩
      have := h s y y ((mem_fixingSubgroup_iff _ _).1 m _ ((adjoin (algebraicClosure K Ω') (S : Set Ω')).algebraMap_mem y)).symm
      rw [q] at this
      exact this.symm
    rw [this, map_one]
    rfl
  have : Algebra.IsAlgebraic (algebraicClosure K Ω') Ω' := ⟨fun x => HyperbolicCurves.rootOrder_holds 2 _ Ω' one_lt_two ⟨S, tp⟩ x fun n => IsAlgClosed.exists_pow_nat_eq x (by positivity)⟩
  have : Algebra.IsAlgebraic K Ω' := .trans K (algebraicClosure K Ω') Ω'
  exact trdeg_eq_zero)
theorem pt_one (ts : TowerGivesGroupChain) (ik : IK) (q4 : Q4) (p n : ℕ) [Fact p.Prime] (X : Fd) (p2 : p ≠ 2) (c : HaveTowerConstantFields p n X X) : P4 X.L := by
  intro Ω Ω' _ _ _ _ _ _ F _ F' _ e α fg fg' tr h
  obtain ⟨g, m⟩ := base_field_conditions_of_tower ts p n X ⟨c.1, c.2.2.imp (·.1) (·.1)⟩
  have d := pt_tr F F' e α fg' tr h
  exact q4 p n X.L Ω Ω' F F' e α fg d fg' tr p2 g m h (ik p n (.mk X.L Ω F fg d) (.mk X.L Ω' F' fg' tr) α c)
theorem pt_of (ts : TowerGivesGroupChain) (ik : IK) (q4 : Q4) : TowerConstantFieldsCondition := fun p n _ X Y p2 ⟨a, b, c⟩ =>
  ⟨pt_one ts ik q4 p n X p2 ⟨a, a, c.imp (fun x => ⟨x.1, x.1⟩) fun x => ⟨x.1, x.1, x.2.2.1, x.2.2.1⟩⟩,
    pt_one ts ik q4 p n Y p2 ⟨b, b, c.imp (fun x => ⟨x.2, x.2⟩) fun x => ⟨x.2.1, x.2.1, x.2.2.2, x.2.2.2⟩⟩⟩
end ProPGrothendieck.Birational₂
