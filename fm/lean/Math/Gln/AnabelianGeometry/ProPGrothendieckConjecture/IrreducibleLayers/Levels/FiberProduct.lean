import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.BaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.GenusTwoFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.FibreProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Main

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.MarkedSurfaceGroups
open scoped Pointwise
theorem exists_fiber_product_extension {Q E G H : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group H] (j : Q →* E) (π : E →* H) (ρ : G →* H) (cj : Continuous j)
    (c : IsClosed {x : E × G | π x.1 = ρ x.2}) (k : π.ker = j.range) : ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
      (j' : Q →* E') (f : E' →* E) (π' : E' →* G), Continuous j' ∧ Continuous f ∧ Continuous π' ∧ π'.ker = j'.range ∧ (∀ q, f (j' q) = j q) ∧
      (∀ e s, π e = ρ s → ∃ x, f x = e ∧ π' x = s) ∧ (∀ e, π (f e) = ρ (π' e)) ∧ ∀ e q r, f e * j q * (f e)⁻¹ = j r → e * j' q * e⁻¹ = j' r := by
  let D : Subgroup (E × G) := (π.comp (MonoidHom.fst _ _)).eqLocus (ρ.comp (MonoidHom.snd _ _))
  have : CompactSpace D := isCompact_iff_compactSpace.1 c.isCompact
  let j' : Q →* D := (j.prod 1).codRestrict D fun q => (k.ge ⟨q, rfl⟩ : π (j q) = 1).trans ρ.map_one.symm
  refine ⟨D, inferInstance, inferInstance, inferInstance, this, inferInstance, j', (MonoidHom.fst _ _).comp D.subtype, (MonoidHom.snd _ _).comp D.subtype,
    (cj.prodMk continuous_const).subtype_mk _, continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val, Subgroup.ext fun e => ⟨fun h => ?_, ?_⟩, fun _ => rfl,
    fun e s h => ⟨⟨(e, s), h⟩, rfl, rfl⟩, fun e => e.2, fun e q r h => Subtype.ext (Prod.ext h ?_)⟩
  · have h' : e.1.2 = 1 := h
    obtain ⟨q, hq⟩ := k.le (show π e.1.1 = 1 from (show π e.1.1 = ρ e.1.2 from e.2).trans (by rw [h', map_one]))
    exact ⟨q, Subtype.ext (Prod.ext hq h'.symm)⟩
  · rintro ⟨q, rfl⟩
    rfl
  · show e.1.2 * 1 * e.1.2⁻¹ = (1 : G)
    simp
theorem hyperbolicCurveExample_of_IK (ik : ProPGrothendieck.IR.IK) : ProPGrothendieck.IR.HyperbolicCurveExample := by
  intro q iq d hq hd H
  refine SurfaceGroupOuterActions.K.onePuncture_FL1_and_ML1.2 q 2 iq.out hq le_rfl ?_
  intro p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π u hp hC hs hpro hj hi hπ ho hk hu cu u1 hx e1 e2 mo
  have G := SurfaceGroupOuterActions.K.onePuncture_FL1_and_ML1.1 p K Ω Q E F D g a b j π u hp hC hs hpro hj hi hπ ho hk hu cu u1 hx mo
  subst e1 e2
  have : T2Space Q := .of_injective_continuous hi hj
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
  let X : SenTheoryCharts.ClosedCurveField p := { Ω := Ω, dim := h0, ζ := ζ, ep := hζ }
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
  obtain ⟨E', _, _, _, _, _, j', f, π', cj, cf, cπ, kπ, fj, li, h, cn⟩ := exists_fiber_product_extension j _ _ hj cl (hk ▸ Subgroup.ext fun e => by
    simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff]; rfl)
  have hz : ∀ e z, i (π (f e) z) = π' e (i z) := fun e z => (congrArg (fun s : X.Au => i (s z)) (h e)).trans (ir _ z)
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin ℚ_[p] (B : Set Ω')) Ω' ≃+* integralClosure (Algebra.adjoin ℚ_[p] (A : Set Ω')) Ω', ∀ y, (φ y).1 = y.1 := TowerLevels₃.exists_ringEquiv_of_mem_iff_subalgebra ic
  have ij : Function.Injective j' := fun y z e => hi (by rw [← fj, e, fj])
  have su : Function.Surjective π' := fun s => by
    obtain ⟨r, k⟩ := mι s
    obtain ⟨e, rfl⟩ := ho r
    exact (li e s k).imp fun _ => And.right
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j' ij (kπ ▸ inferInstance)
  obtain ⟨N, mo⟩ := mo
  refine punctured_genus_two_not_Op ik hp H Ω' Q E' _ B _ j' π' rfl rfl cj ij cπ su kπ (fun m mm s k => ?_) a b u hpro hs cu u1
    (Gm_base_change hp (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p _ _ (Sp_padic₂ p) (fg_top_iff.2 (essFiniteType_iff.2 ⟨B, rfl⟩))) ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 su]; exact isOpen_univ, kπ, hκ⟩ su hi G
      (i : X.Ω →+* Ω') f cf fj hz) ?_ ⟨N, fun y1 y2 y3 y4 => ?_⟩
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
  · have h1 := trdeg_add_eq ℚ_[p] (adjoin ℚ_[p] (B : Set Ω')) (A := Ω')
    rwa [← trdeg_add_eq ℚ_[p] (adjoin ℚ_[p] (A : Set Ω')) (A := Ω'), td, trdeg_eq_zero (A := Ω'), trdeg_eq_zero (A := Ω'), add_zero, add_zero] at h1
  · obtain ⟨e, k, ge, w, w'⟩ := mo y1 y2 y3 y4
    obtain ⟨s, l⟩ := rr.ge (show galoisInclusionHom X F (π e) ∈ X.PointwiseFixingSubgroup {t} from mem_Fx_iff_forall_apply_eq.2 fun z o => by
      rw [o]; exact (π e).commutes ⟨t, tF⟩)
    have sB := (hB s).1 (show ρ s ∈ X.PointwiseFixingSubgroup S from (mem_fx_iff_exists_galoisInclusionHom X F hF _).2 ⟨_, l.symm⟩)
    obtain ⟨y, rfl, o⟩ := li e (.ofRingEquiv (f := s.toRingEquiv) fun x => sB x x.2) l.symm
    refine ⟨y, k, (mem_Ge_iff_fixes_algebraic _ _).2 fun z az => ?_, fun q => (cn y q _ (w q).symm).symm, w'⟩
    let _ : Algebra (Qb p) Ω' := ((i : X.Ω →+* Ω').comp X.c).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) Ω' := .of_algebraMap_eq fun a => (i.commutes a).symm.trans (congrArg i (IsScalarTower.algebraMap_apply _ (Qb p) _ a))
    obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (az.tower_top (Qb p)).isIntegral))
    exact (hz y (X.c a)).symm.trans (congrArg i ((mem_Ge_iff_fixes_algebraic _ _).1 ge _ ((isAlgebraic_iff_isAlgebraic_padic X K _).2 (isAlgebraic_padic_iff_mem_Cs.2 ⟨a, rfl⟩))))
end ProPGrothendieck.IR
