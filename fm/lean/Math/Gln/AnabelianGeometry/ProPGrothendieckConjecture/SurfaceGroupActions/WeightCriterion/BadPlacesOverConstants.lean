import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
theorem totallyDisconnectedSpace_of_extension {Q E G : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [Group G] [TopologicalSpace G] [TotallyDisconnectedSpace G] (j : Q →* E) (π : E →* G) (hj : Continuous j) (hi : Function.Injective j) (hπ : Continuous π)
    (hk : π.ker = j.range) : TotallyDisconnectedSpace E := by
  refine ⟨fun t _ ht x hx y hy => ?_⟩
  have h1 : IsTotallyDisconnected (Set.range j) := (hj.isClosedEmbedding hi).isEmbedding.isTotallyDisconnected_range.2 inferInstance
  have h2 : IsPreconnected ((fun z => x⁻¹ * z) '' t) := ht.image _ (by fun_prop)
  have h3 : (fun z => x⁻¹ * z) '' t ⊆ Set.range j := by
    rintro _ ⟨z, hz, rfl⟩
    have : π x = π z := (ht.image π hπ.continuousOn).subsingleton ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
    have h4 : x⁻¹ * z ∈ π.ker := by simp [MonoidHom.mem_ker, this]
    rw [hk] at h4; exact h4
  exact mul_left_cancel (h1 _ h3 h2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
theorem exists_mulAut_conj_of_normal_range {Q E : Type} [Group Q] [Group E] (j : Q →* E) (hi : Function.Injective j) (hn : j.range.Normal) :
    ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ := by
  refine ⟨(MulAut.congr (MonoidHom.ofInjective hi)).symm.toMonoidHom.comp MulAut.conjNormal, fun e q => ?_⟩
  exact MonoidHom.apply_ofInjective_symm hi _
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K X.Ω] [IsScalarTower ℚ_[p] K X.Ω]
theorem isAlgebraic_iff_isAlgebraic_padic (x : X.Ω) : IsAlgebraic K x ↔ IsAlgebraic ℚ_[p] x :=
  ⟨fun h => h.restrictScalars ℚ_[p], fun h => h.tower_top K⟩
theorem pl_iff_pl_padic (V : X.ValuationRings) : IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants ℚ_[p] V := by simp only [IsPlaceTrivialOnConstants, isAlgebraic_iff_isAlgebraic_padic]
theorem spectralNorm_eq_norm_const (c : algebraicClosure K X.Ω) (a : Qb p) (h : c = X.c a) : spectralNorm K _ c = ‖a‖ := by
  let _ : NontriviallyNormedField K := ⟨by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[p])
    exact ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩⟩
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let i : Qb p →+* algebraicClosure K X.Ω := X.c.codRestrict _ fun a => mem_algebraicClosure_iff.2 ((isAlgebraic_iff_isAlgebraic_padic X K _).2 (isAlgebraic_padic_iff_mem_Cs.2 ⟨a, rfl⟩))
  let _ := spectralNorm.normedField K (algebraicClosure K X.Ω)
  obtain rfl : c = i a := Subtype.ext h
  refine spectralNorm_unique_field_norm_ext (K := ℚ_[p]) (f := (NormedField.toAbsoluteValue _).comp i.injective) (fun x => ?_) a
  have : i (algebraMap _ _ x) = algebraMap K _ (algebraMap _ _ x) := Subtype.ext (by
    show algebraMap (Qb p) X.Ω _ = algebraMap K X.Ω _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  show spectralNorm K _ (i _) = _
  rw [this, spectralNorm_extends, norm_algebraMap']
variable {K} (F : IntermediateField K X.Ω)
theorem exists_finite_restrictScalars_eq_adjoin (hF : F.FG) : ∃ S : Set X.Ω, S.Finite ∧ F.restrictScalars ℚ_[p] = adjoin ℚ_[p] S := by
  obtain ⟨S, rfl⟩ := hF
  obtain ⟨T, hT⟩ := intermediateField_fg_of_finiteDimensional (⊤ : IntermediateField ℚ_[p] K)
  refine ⟨algebraMap K X.Ω '' T ∪ S, (T.finite_toSet.image _).union S.finite_toSet, le_antisymm (fun x hx => ?_) (adjoin_le_iff.2 ?_)⟩
  · rw [mem_restrictScalars] at hx
    induction hx using adjoin_induction with
    | mem x hx => exact subset_adjoin _ _ (.inr hx)
    | algebraMap c =>
      have : c ∈ adjoin ℚ_[p] (T : Set K) := hT ▸ trivial
      have h2 : algebraMap K X.Ω c ∈ (adjoin ℚ_[p] (T : Set K)).map (IsScalarTower.toAlgHom ℚ_[p] K X.Ω) := ⟨c, this, rfl⟩
      rw [adjoin_map] at h2
      exact adjoin.mono _ _ _ Set.subset_union_left h2
    | add x y _ _ h1 h2 => exact add_mem h1 h2
    | inv x _ h1 => exact inv_mem h1
    | mul x y _ _ h1 h2 => exact mul_mem h1 h2
  · rintro x (⟨c, -, rfl⟩ | hx)
    · exact IntermediateField.algebraMap_mem (adjoin K (S : Set X.Ω)) c
    · exact subset_adjoin K _ hx
def galoisInclusionHom : (X.Ω ≃ₐ[F] X.Ω) →* X.Au := MonoidHom.mk' (fun s => (s.restrictScalars K).restrictScalars ℚ_[p]) fun _ _ => rfl
omit [FiniteDimensional ℚ_[p] K] in
theorem mem_fx_iff_exists_galoisInclusionHom {S : Set X.Ω} (hS : F.restrictScalars ℚ_[p] = adjoin ℚ_[p] S) (s : X.Au) : s ∈ X.PointwiseFixingSubgroup S ↔ ∃ t, galoisInclusionHom X F t = s := by
  rw [mem_Fx_iff_forall_apply_eq]
  constructor
  · intro h
    exact ⟨{ s.toRingEquiv with commutes' := fun x => ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv S s.commutes h x (hS ▸ x.2) }, rfl⟩
  · rintro ⟨t, rfl⟩ x hx
    have : x ∈ F.restrictScalars ℚ_[p] := hS ▸ subset_adjoin _ _ hx
    exact t.commutes ⟨x, this⟩
omit [FiniteDimensional ℚ_[p] K] in
theorem continuous_res_comp_galoisInclusionHom [Algebra.IsAlgebraic F X.Ω] : Continuous (X.res.comp (galoisInclusionHom X F)) := by
  classical
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact ⟨S.image X.c, fun s hs => hS _ fun x hx => X.c.injective ((c_res_eq_apply_c _ _).trans (hs _ (Finset.mem_image_of_mem _ hx)))⟩
theorem valuation_sub_lt_one_off_bad_places {S : Set X.Ω} (hS : F.restrictScalars ℚ_[p] = adjoin ℚ_[p] S) {D} (hC : Cv F D) :
    adjoin (Qb p) S ≠ ⊥ ∧ (∃ D' : Set (ValuationSubring (adjoin (Qb p) S)), D'.Finite ∧ ∀ V : X.ValuationRings, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ↔ IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap _ _) ∉ D') ∧
    ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants K V → ∀ s : X.Ω ≃ₐ[F] X.Ω, galoisInclusionHom X F s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → galoisInclusionHom X F s • V = V → ∀ y ∈ V, V.valuation (s y - y) < 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : IsAlgClosed (algebraicClosure K X.Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨-, -, -, h4, -, T, -, -, -, hT, -⟩ := geometricGroup_comparison p K X.Ω F D hC
  have h1 : ∀ x ∈ F, x ∈ adjoin (Qb p) S := fun x hx =>
    (adjoin_le_iff.2 (subset_adjoin (Qb p) S) : adjoin ℚ_[p] S ≤ (adjoin (Qb p) S).restrictScalars ℚ_[p]) (hS ▸ hx)
  have h2 : ∀ x ∈ adjoin (Qb p) S, x ∈ CurvesBelowTowersStatements.GeometricFunctionField F := fun x hx => by
    induction hx using adjoin_induction with
    | mem x hx => exact subset_adjoin _ _ (show x ∈ F.restrictScalars ℚ_[p] from hS ▸ subset_adjoin _ _ hx)
    | algebraMap c => exact (CurvesBelowTowersStatements.GeometricFunctionField F).algebraMap_mem ⟨_, mem_algebraicClosure_iff.2 ((isAlgebraic_iff_isAlgebraic_padic X K _).2 (isAlgebraic_padic_iff_mem_Cs.2 ⟨c, rfl⟩))⟩
    | add x y _ _ h1 h2 => exact add_mem h1 h2
    | inv x _ h1 => exact inv_mem h1
    | mul x y _ _ h1 h2 => exact mul_mem h1 h2
  refine ⟨fun h => ?_, ⟨{U | ∃ V : X.ValuationRings, IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap F _) ∈ D ∧ V.comap (algebraMap _ _) = U}, ?_, fun V => ?_⟩, fun V v s hs h => ?_⟩
  · have : Algebra.IsAlgebraic K F := ⟨fun x => by
      obtain ⟨a, ha⟩ := mem_bot.1 (h ▸ h1 x x.2)
      exact IntermediateField.isAlgebraic_iff.2 ((isAlgebraic_iff_isAlgebraic_padic X K _).2 (isAlgebraic_padic_iff_mem_Cs.2 ⟨a, ha⟩))⟩
    have h3 := hC.2.1
    rw [trdeg_eq_zero] at h3
    exact zero_ne_one h3
  · let i : adjoin (Qb p) S →+* CurvesBelowTowersStatements.GeometricFunctionField F := (algebraMap _ X.Ω).codRestrict _ fun x => h2 x x.2
    refine (((T.finite_toSet.image Subtype.val).insert ⊤).image fun U => U.comap i).subset ?_
    rintro _ ⟨V, v, hV, rfl⟩
    refine ⟨V.comap (algebraMap _ _), ?_, rfl⟩
    by_cases h : V.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField F) _) = ⊤
    · exact .inl h
    · exact .inr ⟨⟨_, fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), h⟩, (hT _).2 hV, rfl⟩
  · rw [← pl_iff_pl_padic X K]
    refine and_congr_right fun v => not_congr ⟨fun h => ⟨V, v, h, rfl⟩, fun ⟨V', _, h, e⟩ => ?_⟩
    convert h using 1
    ext x
    exact (SetLike.ext_iff.1 e ⟨x, h1 x x.2⟩).symm
  · exact (h4 V v ⟨s, (mem_Ge_iff_fixes_algebraic F s).2 fun x hx => mem_Fx_iff_forall_apply_eq.1 hs x (isAlgebraic_padic_iff_mem_Cs.1 ((isAlgebraic_iff_isAlgebraic_padic X K x).1 hx))⟩).1 fun z => (smul_valuationSubring_eq_iff₂.1 h z).symm
end
end ProPGrothendieck.SurfaceActionWeightCriterion
