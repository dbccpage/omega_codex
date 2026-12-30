import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.GaloisFixedElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveFibreBaseExtension

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.MarkedLine IntermediateField
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {D : Set (ValuationSubring F)}
theorem exists_place_isOpen_fixingSubgroup_constants (cv : ProPGrothendieck.Cv F D) : ∃ W : ValuationSubring Ω, (ProPGrothendieck.IsPlaceTrivialOnConstants K W ∧ W.comap (algebraMap F Ω) ∉ D) ∧
    IsOpen (fixingSubgroup (Ω ≃ₐ[F] Ω) {c | IsAlgebraic K c ∧ ∀ b : Ω ≃ₐ[F] Ω, (∀ y, b y ∈ W ↔ y ∈ W) → b c = c} : Set (Ω ≃ₐ[F] Ω)) := by
  have := cv.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨t, n⟩ := (trdeg_ne_zero_iff.1 (cv.2.1 ▸ one_ne_zero)).1
  replace n : Transcendental K t.1 := fun a => n (isAlgebraic_iff.2 a)
  have := isAlgebraic_over_simple_adjoin ((hs_tr F).symm.trans cv.2.1) n
  obtain ⟨ζ, h⟩ := (rootsOfUnity_holds 2 Ω).1
  obtain ⟨-, -, e⟩ := ti_holds₂ 2 K Ω K⟮t.1⟯ (AdjoinSimple.gen K t.1) ζ rfl (mt isAlgebraic_iff.1 n) h
  choose V v1 v2 using fun a : K => (e _ (isAlgebraic_algebraMap a)).1
  obtain ⟨a, o⟩ : ∃ a, (V a).comap (algebraMap F Ω) ∉ D := by_contra fun o => Set.infinite_range_of_injective (f := fun a => (V a).comap (algebraMap F Ω))
    (fun a b q => HasValueAtPlace₄.uniq (v1 a) (v2 a) (((place_comap_and_hasValueAtPlace_comap_iff F _).2 t b).1 ((congrArg (HasValueAtPlace₄ · t b) q).mpr (((place_comap_and_hasValueAtPlace_comap_iff F _).2 t b).2 (v2 b))))) (cv.2.2.2.2.subset (by rintro _ ⟨a, rfl⟩; exact not_not.1 (not_exists.1 o a)))
  refine ⟨V a, ⟨v1 a, o⟩, ?_⟩
  have al : ∀ (s : Ω ≃ₐ[F] Ω) x, IsAlgebraic K x → IsAlgebraic K (s x) := fun s x i => i.algHom (s.toAlgHom.restrictScalars K)
  choose g hg using fun s : Ω ≃ₐ[F] Ω => ((e _ (isAlgebraic_algebraMap a)).2 _ (v1 a) (v2 a)).1 ((V a).comap (s : Ω →+* Ω))
    ⟨fun z => (v1 a).1 (top_unique fun y _ => by simpa using z.ge (ValuationSubring.mem_top (s.symm y))), fun x i => (v1 a).2 _ (al s x i)⟩
    ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (v2 a)).imp_right fun w z => w ((congrArg (· ∈ V a) (s.commutes (t - algebraMap K F a)⁻¹)).mp z)))
  replace hg : ∀ (s : Ω ≃ₐ[F] Ω) y, s ((g s).1 y) ∈ V a ↔ y ∈ V a := hg
  generalize hH : _root_.fixingSubgroup (Ω ≃ₐ[F] Ω) (_ : Set Ω) = H
  have m : ∀ s, s ∈ H ↔ ∀ c, IsAlgebraic K c ∧ (∀ b : Ω ≃ₐ[F] Ω, (∀ y, b y ∈ V a ↔ y ∈ V a) → b c = c) → s c = c := fun s => hH ▸ _root_.mem_fixingSubgroup_iff _
  obtain ⟨T, hT⟩ := cv.1
  have : FiniteDimensional K⟮t.1⟯ (adjoin K⟮t.1⟯ (T : Set Ω)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have le : F ≤ (adjoin K⟮t.1⟯ (T : Set Ω)).restrictScalars K := hT.ge.trans (adjoin_le_iff.2 (subset_adjoin _ _))
  have ky : ∀ s u, (g s).1.symm.toAlgHom.comp (adjoin K⟮t.1⟯ (T : Set Ω)).val = (g u).1.symm.toAlgHom.comp (adjoin K⟮t.1⟯ (T : Set Ω)).val → s * u⁻¹ ∈ H := fun s u q => (m _).2 fun c i => by
    have := i.2 (s * .ofRingEquiv (f := (g s * (g u)⁻¹).1.toRingEquiv) (fun y => (g s).1.eq_symm_apply.1 (DFunLike.congr_fun q ⟨y, le y.2⟩).symm) * u⁻¹) fun y =>
      (hg s _).trans ((hg u _).symm.trans (iff_of_eq (congrArg (· ∈ V a) ((congrArg u ((g u).1.apply_symm_apply _)).trans (u.apply_symm_apply y)))))
    exact (congrArg s ((hs_mem _).1 (g s * (g u)⁻¹).2 _ (al u⁻¹ c i.1))).symm.trans this
  have : Finite (_ ⧸ H) := Finite.of_injective (fun q => (g q.out⁻¹).1.symm.toAlgHom.comp (adjoin K⟮t.1⟯ (T : Set Ω)).val) fun q q' e => by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    simpa using ky _ _ e
  have := H.finiteIndex_of_finite_quotient
  refine H.isOpen_of_isClosed_of_finiteIndex ?_
  rw [show (H : Set _) = ⋂ c, ⋂ _ : IsAlgebraic K c ∧ (∀ b : Ω ≃ₐ[F] Ω, (∀ y, b y ∈ V a ↔ y ∈ V a) → b c = c), {s : Ω ≃ₐ[F] Ω | s c ∈ ({c} : Set Ω)} from Set.ext fun s => by simpa using m s]
  exact isClosed_iInter fun c => isClosed_iInter fun _ => (HigherDimensionalSources.isClopen_apply_mem c _).isClosed
theorem exists_rational_point_after_finite_extension (cv : ProPGrothendieck.Cv F D) : ∃ (A : Type) (_ : Field A) (_ : Algebra K A) (_ : Algebra A Ω) (_ : IsScalarTower K A Ω) (_ : FiniteDimensional K A) (M : IntermediateField A Ω) (D₁ : _)
    (ι : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[F] Ω)), ProPGrothendieck.Cv M D₁ ∧ (∀ U : ValuationSubring Ω, (ProPGrothendieck.IsPlaceTrivialOnConstants A U ∧ U.comap (algebraMap M Ω) ∉ D₁) ↔ ProPGrothendieck.IsPlaceTrivialOnConstants K U ∧ U.comap (algebraMap F Ω) ∉ D) ∧ Continuous ι ∧ (∀ s, (ι s).toRingEquiv = s.toRingEquiv) ∧ (∀ s ∈ Ge F, ∃ t ∈ Ge M, ι t = s) ∧ ∃ W, LiesOverRationalPointOutside M D₁ W := by
  have := cv.2.2.2.1
  obtain ⟨W, w, o⟩ := exists_place_isOpen_fixingSubgroup_constants cv
  obtain ⟨A, _, _, _, _, _, M, D₁, cm, hD, le, hs⟩ := TowerLevels₃.exists_curve_fixedField_of_isOpen cv _ o
  simp only [_root_.mem_fixingSubgroup_iff, Set.mem_ofPred_eq, AlgEquiv.smul_def] at hs
  have := cm.2.2.2.1
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let ι : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[F] Ω) := .mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le _ x.2⟩) fun _ _ => rfl
  have of : ∀ U : ValuationSubring Ω, (ProPGrothendieck.IsPlaceTrivialOnConstants A U ∧ U.comap (algebraMap M Ω) ∉ D₁) ↔ ProPGrothendieck.IsPlaceTrivialOnConstants K U ∧ U.comap (algebraMap F Ω) ∉ D := fun U => and_congr (and_congr_right fun _ => forall_congr' fun x => imp_congr_left ⟨(·.restrictScalars K), (·.tower_top A)⟩) (hD U).not
  refine ⟨A, _, _, _, ‹_›, ‹_›, M, D₁, ι, cm, of, continuous_of_continuousAt_one _ fun U hU => ?_, fun _ => rfl, fun s m => ?_, W, ((of W).2 w).1, ((of W).2 w).2, fun f m v => ?_⟩
  · rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun s h => hS _ h⟩
  · exact ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => (hs s).1 (fun c i => (hs_mem s).1 m c i.1) x x.2, (hs_mem _).2 fun c i => (hs_mem s).1 m c (i.restrictScalars K), rfl⟩
  obtain ⟨⟨c, i⟩, l⟩ := (rationalPointDecomposition_holds K Ω F D W cv).1 w.1 f v
  rw [mem_algebraicClosure_iff] at i
  have := hs_gal M
  obtain ⟨x, rfl⟩ := exists_eq_coe_of_forall_galois_fixed M c fun s => (hs (ι s)).2 (fun x m => s.commutes ⟨x, m⟩) c ⟨i, fun b q => by
    have := W.valuation.map_sub_lt l (FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ W b q _ ▸ l)
    rw [map_sub b, (hs b).1 (fun c i => i.2 b q) f m, sub_sub_sub_cancel_left] at this
    exact sub_eq_zero.1 (eq_zero_of_isAlgebraic_of_place_valuation_lt_one w.1 ((i.algHom (b.toAlgHom.restrictScalars K)).sub i) this)⟩
  obtain ⟨d, rfl⟩ := cm.2.2.1.le (mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 (i.tower_top A)))
  exact ⟨d, l⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
