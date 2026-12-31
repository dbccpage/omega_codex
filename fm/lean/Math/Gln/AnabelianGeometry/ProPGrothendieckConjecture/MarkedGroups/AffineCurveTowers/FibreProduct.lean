import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenSubgroupIntegralElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.FunctionFieldEmbedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.IntegralElementsPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointTransitivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SignPullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open scoped Pointwise
theorem exists_function_with_poles_at_places {K Ω : Type} [Field K] [Infinite K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {D} (h : ProPGrothendieck.Cv F D) :
    ∃ t ∈ F, Transcendental K t ∧ ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → t ∈ V → V.comap (algebraMap F Ω) ∉ D := by
  classical
  have := h.2.2.2.1
  have : Finite D := h.2.2.2.2
  let c : Submodule K F := (algebraicClosure K F).toSubalgebra.toSubmodule
  let P : Option D → Submodule K F := fun o => o.elim c fun U => if k : U.1 ≠ ⊤ ∧ ∀ a, algebraMap K F a ∈ U.1 then
    Subalgebra.toSubmodule { U.1.toSubring with algebraMap_mem' := k.2 } else c
  have nc : c ≠ ⊤ := fun e => by
    have : Algebra.IsAlgebraic K F := ⟨fun x => mem_algebraicClosure_iff.1 (e.ge trivial : x ∈ c)⟩
    have h3 := h.2.1
    rw [trdeg_eq_zero] at h3
    exact zero_ne_one h3
  have : ⋃ o, (P o : Set F) ≠ Set.univ := fun e => by
    obtain ⟨_ | U, k⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ e
    · exact nc k
    · simp only [P, Option.elim] at k
      split_ifs at k with l
      · exact l.1 (eq_top_iff.2 fun x _ => k.ge (show x ∈ (⊤ : Submodule K F) from trivial))
      · exact nc k
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 this
  rw [Set.mem_iUnion, not_exists] at ht
  refine ⟨t, t.2, fun a => ht none (mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 a)), fun V v tV m => ht (some ⟨_, m⟩) ?_⟩
  have k : V.comap (algebraMap F Ω) ≠ ⊤ ∧ ∀ a, algebraMap K F a ∈ V.comap (algebraMap F Ω) := by
    refine ⟨fun e => v.1 (eq_top_iff.2 fun x _ => ?_), fun a => v.2 _ (isAlgebraic_algebraMap a)⟩
    have : IsIntegral V x := IsIntegral.map_of_comp_eq ((algebraMap F Ω).codRestrict V fun y => (e.ge trivial : y ∈ V.comap _)) (RingHom.id Ω) rfl
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact y.2
  simp only [P, Option.elim, dif_pos k]
  exact tV
theorem exists_fibreProduct_conj_compatible {Q E G H : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group H] (j : Q →* E) (π : E →* H) (ρ : G →* H) (cj : Continuous j)
    (c : IsClosed {x : E × G | π x.1 = ρ x.2}) (k : π.ker = j.range) : ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
      (j' : Q →* E') (f : E' →* E) (π' : E' →* G), Continuous j' ∧ Continuous π' ∧ π'.ker = j'.range ∧ (∀ q, f (j' q) = j q) ∧
      (∀ e s, π e = ρ s → ∃ x, f x = e ∧ π' x = s) ∧ (∀ e, π (f e) = ρ (π' e)) ∧ ∀ e q r, f e * j q * (f e)⁻¹ = j r → e * j' q * e⁻¹ = j' r := by
  let D : Subgroup (E × G) := (π.comp (MonoidHom.fst _ _)).eqLocus (ρ.comp (MonoidHom.snd _ _))
  have : CompactSpace D := isCompact_iff_compactSpace.1 c.isCompact
  let j' : Q →* D := (j.prod 1).codRestrict D fun q => (k.ge ⟨q, rfl⟩ : π (j q) = 1).trans ρ.map_one.symm
  refine ⟨D, inferInstance, inferInstance, inferInstance, this, inferInstance, j', (MonoidHom.fst _ _).comp D.subtype, (MonoidHom.snd _ _).comp D.subtype,
    (cj.prodMk continuous_const).subtype_mk _, continuous_snd.comp continuous_subtype_val, Subgroup.ext fun e => ⟨fun h => ?_, ?_⟩, fun _ => rfl,
    fun e s h => ⟨⟨(e, s), h⟩, rfl, rfl⟩, fun e => e.2, fun e q r h => Subtype.ext (Prod.ext h ?_)⟩
  · have h' : e.1.2 = 1 := h
    obtain ⟨q, hq⟩ := k.le (show π e.1.1 = 1 from (show π e.1.1 = ρ e.1.2 from e.2).trans (by rw [h', map_one]))
    exact ⟨q, Subtype.ext (Prod.ext hq h'.symm)⟩
  · rintro ⟨q, rfl⟩
    rfl
  · show e.1.2 * 1 * e.1.2⁻¹ = (1 : G)
    simp
theorem curvesToAllDimensions_holds : CurvesToAllDimensions := by
  intro p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g n a b x j π u hp hC hs hpro hj hi hπ ho hk hu hx mo _ d hd H
  classical
  have := hC.2.2.2.1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := .of_algebraMap_eq fun _ => rfl
  let c : Qb p →ₐ[ℚ_[p]] Ω := IsAlgClosed.lift
  let _ : Algebra (Qb p) Ω := c.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun x => (c.commutes x).symm
  have h0 : Algebra.trdeg (Qb p) Ω = 1 := by
    have h1 := trdeg_add_eq ℚ_[p] (Qb p) (A := Ω)
    rwa [← trdeg_add_eq ℚ_[p] K (A := Ω), ← trdeg_add_eq K F (A := Ω), hC.2.1, trdeg_eq_zero (R := ℚ_[p]) (A := Qb p),
      trdeg_eq_zero (R := ℚ_[p]) (A := K), trdeg_eq_zero (R := F), zero_add, zero_add, add_zero] at h1
  let X : ClosedCurveField p := { Ω := Ω, dim := h0, ζ := ζ, ep := hζ }
  obtain ⟨S, hS, hF⟩ := exists_finite_restrictScalars_eq_adjoin X F hC.1
  obtain ⟨-, -, h4⟩ := valuation_sub_lt_one_off_bad_places X F hF hC
  obtain ⟨t, tF, tt, tD⟩ := exists_function_with_poles_at_places hC
  obtain ⟨Ω', _, _, _, i, A, F', ρ, rfl, al, td, rr, ir, v, vv, hv⟩ := puncturedLineTimesAffine_of_inputs m_cl m_no p X hp t ∅ d
    (fun h => tt ((isAlgebraic_iff_isAlgebraic_padic X K t).2 (isAlgebraic_padic_iff_mem_Cs.2 (isAlgebraic_Qb_iff_mem_Cs.1 h)))) hd
  have ii : Function.Injective i := i.injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω').injective
  obtain ⟨B, AB, hB, ic⟩ := TowerLevels₃.exists_integral_element_cutting_open_subgroup A ((X.PointwiseFixingSubgroup S).comap ρ) (by
    have : ((X.PointwiseFixingSubgroup S).comap ρ : Set (Ω' ≃ₐ[adjoin ℚ_[p] (A : Set Ω')] Ω')) = ⋂ z ∈ S, {s | s (i z) = i z} := Set.ext fun s => by
      simp only [SetLike.mem_coe, Subgroup.mem_comap, mem_Fx_iff_forall_apply_eq, Set.mem_iInter, Set.mem_ofPred_eq, ← ir, ii.eq_iff]
    rw [this]
    exact hS.isOpen_biInter fun z _ => isOpen_stabilizer_algEquiv _ _)
  have le : adjoin ℚ_[p] (A : Set Ω') ≤ adjoin ℚ_[p] (B : Set Ω') := adjoin.mono _ _ _ AB
  have := hs_alg le
  have := isGalois_of_isAlgClosed_of_charZero (adjoin ℚ_[p] (B : Set Ω'))
  let ι : (Ω' ≃ₐ[adjoin ℚ_[p] (B : Set Ω')] Ω') →* (Ω' ≃ₐ[adjoin ℚ_[p] (A : Set Ω')] Ω') :=
    .mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩) fun _ _ => rfl
  have mι : ∀ s, ∃ r, galoisInclusionHom X F r = ρ (ι s) := fun s => (mem_fx_iff_exists_galoisInclusionHom X F hF _).1 ((hB _).2 fun x u => s.commutes ⟨x, u⟩)
  have cl : IsClosed {x : E × (Ω' ≃ₐ[adjoin ℚ_[p] (B : Set Ω')] Ω') | ((galoisInclusionHom X F).comp π) x.1 = (ρ.comp ι) x.2} := by
    have : {x : E × (Ω' ≃ₐ[adjoin ℚ_[p] (B : Set Ω')] Ω') | ((galoisInclusionHom X F).comp π) x.1 = (ρ.comp ι) x.2} = ⋂ z : Ω, (fun x => (π x.1 z, x.2 (i z))) ⁻¹' {y | i y.1 = y.2} := Set.ext fun x => by
      rw [Set.mem_iInter]
      exact AlgEquiv.ext_iff.trans (forall_congr' fun z => ii.eq_iff.symm.trans (Eq.congr_right (ir (ι x.2) z)))
    rw [this]
    exact isClosed_iInter fun z => ⟨((isLocallyConstant_algEquiv_apply z).comp_continuous (hπ.comp continuous_fst)).prodMk ((isLocallyConstant_algEquiv_apply (i z)).comp_continuous continuous_snd) _ᶜ⟩
  obtain ⟨E', _, _, _, _, _, j', f, π', cj, cπ, kπ, fj, li, h, cn⟩ := exists_fibreProduct_conj_compatible j _ _ hj cl (hk ▸ Subgroup.ext fun e => by
    simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff]; rfl)
  have hz : ∀ e z, i (π (f e) z) = π' e (i z) := fun e z => (congrArg (fun s : X.Au => i (s z)) (h e)).trans (ir _ z)
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin ℚ_[p] (B : Set Ω')) Ω' ≃+* integralClosure (Algebra.adjoin ℚ_[p] (A : Set Ω')) Ω', ∀ y, (φ y).1 = y.1 := TowerLevels₃.exists_ringEquiv_of_mem_iff_subalgebra ic
  refine H Ω' Q E' _ B _ g n a b x j' π' u rfl rfl hs hpro cj (fun y z e => hi (by rw [← fj, e, fj])) cπ (fun s => ?_) kπ (fun m mm s k => ?_)
    (fun o => ⟨(hx o).1, (hx o).2.1, fun e => ?_⟩) rfl rfl ?_ (by_mono ?_ mo)
  · obtain ⟨r, k⟩ := mι s
    obtain ⟨e, rfl⟩ := ho r
    exact (li e s k).imp fun _ => And.right
  · have nm : (m.comap φ.symm).IsMaximal := Ideal.comap_isMaximal_of_equiv φ.symm
    have k' : ∀ y z : integralClosure (Algebra.adjoin ℚ_[p] (A : Set Ω')) Ω', z.1 = ι s y → z - y ∈ m.comap φ.symm := φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact k y w a
    obtain ⟨r, l⟩ := mι s
    obtain ⟨v1, v2, -⟩ := vv.le ⟨_, nm, rfl⟩
    have v3 := (pl_iff_pl_padic X K _).2 v1
    obtain ⟨e, rfl, w⟩ := hu _ ⟨v3, tD _ v3 v2⟩ r (h4 _ v3 r (l ▸ (hv _ nm _).2 k')
      (l ▸ (hv _ nm _).1 fun y z e => ⟨fun u => by simpa using sub_mem u (k' y z e), fun u => by simpa using add_mem (k' y z e) u⟩))
    obtain ⟨y, rfl, rfl⟩ := li e s l
    exact ⟨y, rfl, fun q => mul_inv_eq_iff_eq_mul.1 (cn y q q (mul_inv_eq_iff_eq_mul.2 (w q)))⟩
  · obtain ⟨q, k⟩ := (hx o).2.2 (f e)
    rw [CurvesBelowTowersStatements.chi_eq p (i : X.Ω →+* Ω') (π (f e)).toRingEquiv (π' e).toRingEquiv (hz e)]
    exact ⟨q, cn _ _ _ k⟩
  · have h1 := trdeg_add_eq ℚ_[p] (adjoin ℚ_[p] (B : Set Ω')) (A := Ω')
    rwa [← trdeg_add_eq ℚ_[p] (adjoin ℚ_[p] (A : Set Ω')) (A := Ω'), td, trdeg_eq_zero (A := Ω'), trdeg_eq_zero (A := Ω'), add_zero, add_zero] at h1
  · rintro k ⟨e, ge, w⟩
    obtain ⟨s, l⟩ := rr.ge (show galoisInclusionHom X F (π e) ∈ X.PointwiseFixingSubgroup {t} from mem_Fx_iff_forall_apply_eq.2 fun z o => by
      rw [o]; exact (π e).commutes ⟨t, tF⟩)
    have sB := (hB s).1 (show ρ s ∈ X.PointwiseFixingSubgroup S from (mem_fx_iff_exists_galoisInclusionHom X F hF _).2 ⟨_, l.symm⟩)
    obtain ⟨y, rfl, o⟩ := li e (.ofRingEquiv (f := s.toRingEquiv) fun x => sB x x.2) l.symm
    refine ⟨y, (mem_Ge_iff_fixes_algebraic _ _).2 fun z az => ?_, fun q => (cn y q _ (w q).symm).symm⟩
    let _ : Algebra (Qb p) Ω' := ((i : X.Ω →+* Ω').comp X.c).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) Ω' := .of_algebraMap_eq fun a => (i.commutes a).symm.trans (congrArg i (IsScalarTower.algebraMap_apply _ (Qb p) _ a))
    obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (az.tower_top (Qb p)).isIntegral))
    exact (hz y (X.c a)).symm.trans (congrArg i ((mem_Ge_iff_fixes_algebraic _ _).1 ge _ ((isAlgebraic_iff_isAlgebraic_padic X K _).2 (isAlgebraic_padic_iff_mem_Cs.2 ⟨a, rfl⟩))))
end ProPGrothendieck.MarkedSurfaceGroups
