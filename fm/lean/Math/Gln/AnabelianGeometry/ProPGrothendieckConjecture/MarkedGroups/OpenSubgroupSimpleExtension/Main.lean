import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.NormaliserEquivalence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
open ProPGrothendieck.SenTheoryCharts (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : HigherBaseExtension Z)
theorem Sp_simpleExtension_field : IsSubPadic p W.F := by
  let _ : Algebra ℚ_[p] W.Ω := ((algebraMap (Qb p) W.Ω).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  let L := adjoin ℚ_[p] ((Finset.univ.image W.t ∪ W.S : Finset W.Ω) : Set W.Ω)
  have : Algebra.EssFiniteType ℚ_[p] L := essFiniteType_iff.2 ⟨_, rfl⟩
  have h : (algebraMap W.F W.Ω).fieldRange ≤ L.toSubfield := W.gen ▸ Subfield.closure_le.2 (by
    rintro _ ((⟨i, rfl⟩ | h) | ⟨c, rfl⟩)
    exacts [subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp [show _ ∈ W.S from h]), L.algebraMap_mem c])
  exact ⟨L, inferInstance, inferInstance, fg_top _ _, ⟨(algebraMap W.F W.Ω).codRestrict L fun a => h ⟨a, rfl⟩⟩⟩
theorem exists_continuous_restriction_to_constants₄ : ∃ r : (W.Ω ≃ₐ[W.F] W.Ω) →* padicAbsGaloisGroup p, Continuous r ∧ ∀ e, r (W.π e) = Z.pr e := by
  let r := W.π.liftOfSurjective W.con.2.1 ⟨Z.pr, W.con.2.2 ▸ by rintro _ ⟨q, rfl⟩; exact (Z.inn 1 q).2⟩
  have hr : ∀ e, r (W.π e) = Z.pr e := fun e => W.π.liftOfRightInverse_comp_apply _ _ _ e
  exact ⟨r, (W.con.1.isClosedMap.isQuotientMap W.con.1 W.con.2.1).continuous_iff.2 (Z.con.2.2.congr fun e => (hr e).symm), hr⟩
theorem openSubgroup_eq_group_of_simple_extension (H : Subgroup (W.Ω ≃ₐ[W.F] W.Ω)) (o : IsOpen (H : Set (W.Ω ≃ₐ[W.F] W.Ω))) : ∃ (N : IntermediateField W.F W.Ω) (S : Finset W.Ω), (∀ s, s ∈ H ↔ ∀ x ∈ N, s x = x) ∧
    (algebraMap N W.Ω).fieldRange = Subfield.closure (Set.range W.t ∪ S ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) W.Ω (algebraMap _ _ c)) := by
  have := charZero_ambient_field W
  have : CharZero W.F := (algebraMap W.F W.Ω).charZero
  have : IsAlgClosure W.F W.Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois W.F W.Ω := {}
  obtain ⟨N, rfl⟩ : ∃ N : IntermediateField _ W.Ω, N.fixingSubgroup = H := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite N).1 o
  obtain ⟨a, ha⟩ := Field.exists_primitive_element W.F N
  have e := congrArg IntermediateField.lift ha
  rw [lift_adjoin_simple, lift_top] at e
  refine ⟨N, insert a.1 W.S, fun s => IntermediateField.mem_fixingSubgroup_iff _ _, ?_⟩
  have h1 : (algebraMap N W.Ω).fieldRange = N.toSubfield := Subfield.ext fun x => ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have h2 := congrArg IntermediateField.toSubfield e
  rw [h1, ← h2, adjoin_toSubfield, Subfield.closure_union, ← RingHom.coe_fieldRange, Subfield.closure_eq, W.gen, ← Subfield.closure_union, Finset.coe_insert]
  congr 1
  rw [Set.union_singleton, Set.union_insert, Set.insert_union]
theorem openSubgroup_simpleExtension_holds : ClosedGroupLawOverCoverings := by
  intro p _ Y₀ Z₀ W _ x
  refine ⟨Sp_simpleExtension_field W, ?_⟩
  rintro Y E _ _ _ _ _ j π κ ⟨jc, ji, πc, πo, πk, hκ⟩ ce ⟨k, fk, cu⟩
  obtain ⟨N, S, hs, gen⟩ := openSubgroup_eq_group_of_simple_extension W _ πo
  obtain ⟨r, rc, hr⟩ := exists_continuous_restriction_to_constants₄ W
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π jc ji πc πk
  let π' : E →* (W.Ω ≃ₐ[N] W.Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have su : Function.Surjective π' := fun s => by
    obtain ⟨e, he⟩ := (hs (s.restrictScalars W.F)).2 fun x u => s.commutes ⟨x, u⟩
    exact ⟨e, AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 he x⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨B, hB⟩ := hU
    have : {t : W.Ω ≃ₐ[W.F] W.Ω | ∀ x ∈ B, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨B, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hB _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  have rs : ∀ s c, s (algebraMap (Qb p) W.Ω c) = algebraMap _ _ (r s c) := W.con.2.1.forall.2 fun e c => hr e ▸ W.pr e c
  have de : ∀ y e, e ∈ ((W.De y).map W.π).comap π ↔ MovesPointTo₃ (π e) (r (π e)) y y := fun y e => by
    obtain ⟨f, hf⟩ := W.con.2.1 (π e)
    refine ⟨fun ⟨g, a, b⟩ => ?_, fun h => ⟨f, (W.de y f).2 (by rwa [← hr, hf]), hf⟩⟩
    rw [← b, hr]
    exact (W.de y g).1 a
  let Z : Ac Y := { E := E, j := j, κ := κ, pr := r.comp π, con := ⟨jc, ji, rc.comp πc⟩,
                    inn := fun e q => ⟨hκ e q, by rw [MonoidHom.comp_apply, show π (j q) = 1 from πk.ge ⟨q, rfl⟩, map_one]⟩ }
  let V : HigherBaseExtension Z :=
    { Ω := W.Ω, F := N, d := W.d, t := W.t, S := S, π := π', De := fun y => ((W.De y).map W.π).comap π, tb := W.tb, con := ⟨ct, su, kr⟩, gen := gen
      pr := fun e => rs (π e)
      de := de
      unr := fun y e he h1 => by
        have h := (de y e).1 he
        rw [show r (π e) = 1 from h1] at h
        obtain ⟨f, h2, h3⟩ := ce (π e) ⟨y, h⟩ ⟨e, rfl⟩
        obtain ⟨q, h4⟩ : e * f⁻¹ ∈ j.range := πk.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel])
        refine ⟨q, MulEquiv.ext fun u => ji ?_⟩
        have : κ e = κ (j q) := by rw [h4, map_mul, map_inv, h3, inv_one, mul_one]
        show j (κ e u) = j (q * u * q⁻¹)
        rw [this, hκ, map_mul, map_mul, map_inv] }
  refine TowerLevels₃.familyTower_holds p Y W.Ω N E j π' κ (m_emb W) ⟨jc, ji, ct, by rw [π'.range_eq_top.2 su]; exact isOpen_univ, kr, hκ⟩
    (OpenSubgroupCriterionThirdCase.DN_of_decompositionGroupConj_WD_KD OpenSubgroupCriterionThirdCase.decompositionGroupConj_holds₂ OpenSubgroupCriterionThirdCase.oneFibre_WD_holds OpenSubgroupCriterionThirdCase.oneFibre_KD_holds p Y Z V x ((normaliser_condition_iff p Y Z _ (OpenSubgroupCriterionThirdCase.decompositionGroupConj_holds₂ p Y Z V x).1).1 ⟨k, fk, ?_⟩))
  obtain ⟨Ω', _, _, _, M, θ, h, a, b, c, d, R⟩ := cu
  refine ⟨Ω', _, _, ‹_›, M, θ, h, a, b, c, d, fun s σ c u w => R s σ c u ?_⟩
  obtain ⟨e, m, v, y⟩ := w
  refine ⟨e, ?_, y⟩
  rw [v]
  exact ⟨(de x e).1 m, rs (π e)⟩
end ProPGrothendieck.MarkedSurfaceGroups
