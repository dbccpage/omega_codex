import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FamilyConstruction

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
theorem proPTowerField_subset_of_aeval_eq (p : ℕ) [Fact p.Prime] {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K Ω] [Algebra F Ω] (t : Ω) [Algebra.IsAlgebraic K⟮t⟯ Ω] [Algebra.IsAlgebraic F⟮t⟯ Ω]
    (al : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic F x) {f : K[X]} {g : F[X]} (e : aeval t f = aeval t g) : ProPTowerField p t f ⊆ ProPTowerField p t g := by
  rintro z h _ ⟨s, m, rfl⟩
  let φ : Ge F⟮t⟯ →* Ge K⟮t⟯ := .mk' (fun s => ⟨AlgEquiv.ofRingEquiv (f := s.1.toRingEquiv) fun x => ringEquiv_fixes_adjoin_of_fixes_generators _ {t} (fun c => s.2 ⟨_, (al _).1 (isAlgebraic_algebraMap c)⟩)
    (by rintro _ rfl; exact s.1.commutes (AdjoinSimple.gen F _)) x x.2, fun x => s.2 ⟨x, (al _).1 x.2⟩⟩) fun _ _ => rfl
  have c : Continuous φ := continuous_induced_rng.2 (AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun s x => Filter.mem_of_superset (continuous_subtype_val.continuousAt
    (((stabilizer_isOpen_of_isIntegral (K := F⟮t⟯) x).leftCoset s.1).mem_nhds (mem_own_leftCoset _ _))) fun y ⟨v, a, b⟩ => (DFunLike.congr_fun b x).symm.trans (congrArg s.1 a))
  have k : ∀ {K : Type} [Field K] [Algebra K Ω] (f : K[X]) (V : ValuationSubring Ω), (V.comap (algebraMap K⟮t⟯ Ω)).valuation (aeval (AdjoinSimple.gen K t) f) = 1 ↔ V.valuation (aeval t f) = 1 := fun f V =>
    (SurfaceActionWeightCriterion.valuation_comap_isEquiv _ V).eq_one_iff_eq_one.trans (by rw [Valuation.comap_apply, ← aeval_algebraMap_apply]; rfl)
  refine h _ ⟨φ s, Subgroup.mem_sInf.2 fun U ⟨a, b, ⟨n, d⟩, u⟩ => Subgroup.mem_sInf.1 m (U.comap φ) ⟨a.comap _, b.preimage c, ⟨n, (U.index_comap_of_surjective fun s => ?_).trans d⟩,
    fun V v w s => u V ⟨v.1, fun x y => v.2 x ((al x).1 y)⟩ (fun y => y ((k f V).2 (e ▸ (k g V).1 (not_not.1 w)))) (φ s)⟩, rfl⟩
  exact ⟨⟨AlgEquiv.ofRingEquiv (f := s.1.toRingEquiv) fun x => ringEquiv_fixes_adjoin_of_fixes_generators _ {t} (fun c => s.2 ⟨_, (al _).2 (isAlgebraic_algebraMap c)⟩)
    (by rintro _ rfl; exact s.1.commutes (AdjoinSimple.gen K _)) x x.2, fun x => s.2 ⟨x, (al _).2 x.2⟩⟩, rfl⟩
theorem family_baseChange_holds : ConstantBaseChange₂ := by
  intro p _ K Ω _ _ _ _ _ t _ _ _ _ a F _ _ _ _ _ f
  have : Algebra.IsAlgebraic F⟮t⟯ Ω := ⟨fun x => (a.1 x).ringHom_of_comp_eq (inclusion (adjoin_simple_le_iff (K := F⟮t⟯.restrictScalars K).2 (mem_adjoin_simple_self F t))).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl⟩
  have al : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic F x := fun x => ⟨(·.tower_top F), (·.restrictScalars K)⟩
  exact (proPTowerField_subset_of_aeval_eq p t al (aeval_map_algebraMap F t f).symm).antisymm (proPTowerField_subset_of_aeval_eq p t (fun x => (al x).symm) (aeval_map_algebraMap F t f))
theorem family_baseChange_of_proPGroup (_ : NormalClosedSubgroupCover) : ConstantBaseChange₂ := family_baseChange_holds
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
