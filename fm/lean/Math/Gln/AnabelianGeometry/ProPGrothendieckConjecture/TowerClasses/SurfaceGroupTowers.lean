import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Forms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.Statement
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (GaloisSemidirectProduct Pre0 SplitWeightOneHoms)
variable (p : ℕ) [Fact p.Prime]
def ConjugationStatement : Prop := ∀ (X : Base p) (A : Arith X) (T : RamifiedPretower A) (f : GaloisSemidirectProduct A), ∃ (T' : RamifiedPretower A) (φ : T.KK ≃+* T'.KK),
    (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s)) ∧
    φ T.x = T'.x ∧ (∀ e : GaloisSemidirectProduct A, f * e * f⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
    (∀ (e : T.E) (e' : T'.E), (e' : GaloisSemidirectProduct A) = f * e * f⁻¹ → ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
    (∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p f.right * ((f.right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ SplitWeightOneHoms A V' ↔ w ∈ SplitWeightOneHoms A V) ∧ ∀ g, T'.IsSplitFormOfHom V' w' (φ g) ↔ T.IsSplitFormOfHom V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.HasOpenTowerGroup → T'.HasOpenTowerGroup)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
export _root_.AbsoluteGrothendieck.CrossedProductTowers.DE (gaussFieldNormedSpace padicComplexResidue isSemilinearOverExtension derivation_map_eq_map_dx_mul norm_cast_sub_le_inv_pow_of_toZModPow_eq logDerivModFiniteDimAtPlaces_liesOverInfty logDerivModFiniteDimAtPlaces_invertedCoord_zero isCompatibleRootsOfUnity_eps₄ algebraMap_epsK_eq_eps zmod_eq_of_eps_pow_val_mul_eq)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.DE (exists_valuationSubring_comap_eq₁₆ tendsto_semilinearOverExtension_sum_smul_both norm_algebraMap_padicComplex_eq tendsto_inv_prime_pow_zero₂ isSemilinearOverExtension_padicComplexResidue compatible_roots_pow_prime_pow_eq exists_norm_logDeriv_sub_le_mul_of_norm_ord_le not_liesOverInfty_of_placeInInvertedCoord)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.KummerOrders₃
export _root_.AbsoluteGrothendieck.CrossedProductTowers.KU (algClosureRootOfUnity_pow_val_add congruentToConstant_zpow)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.KummerOrders₃
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (ratFuncCoeffAutomorphism ratFuncCoeffAutomorphism_C ratFuncCoeffAutomorphism_X algebraMap_galois_apply_eq_smul exists_algebraMap_eq_of_fixed_by_open chi_inv_mul_mul_conj coe_sum_smul_intermediate logFormPullbackAt_add_mul logFormPullbackAt_single_sum_smul logFormPullbackAt_coordinate_change)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (logFormPullbackAt_matrix_iff logFormPullbackAt_mono logFormPullbackAt_sum logFormPullbackAt_semilinear_transport logFormPullbackAt_single_transport exists_derivation_extension_of_isSeparable form_chi_mul_smul linearIndependent_coe_intermediate om_openSubgroupNhds ordw_nonneg_of_resF_eq_zero)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (neg_one_le_ordw_sum_smul resF_sum_smul absGalois_smul_add absGalois_smul_chi absGalois_smul_mul absGalois_smul_smul isScalarTower_intermediate chi_inv_mul_inv_smul_chi_mul_smul absGalois_smul_vec_one continuous_zc_weightOneForms)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (zc_injective_weightOneForms)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.E3
export _root_.AbsoluteGrothendieck.CrossedProductTowers.E3 (e3_chi_mul e3_chi_one e3_coord e3_fixed_tr e3_gl homogenizeRatios homogenizeRatios_eval homogenizeRatios_hom e3_pow_mem ratFunc_ringHom_ext_const_X)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.E3 (e3_smul_chi e3_smul_mul galois_smul_mul_padicComplex e3_smul_one)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.E3
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.CrossedProductTowerH
export _root_.AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives (om)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.CrossedProductTowerH

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem exists_place_comap_eq₈ (T : RamifiedPretower A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₁₆ (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

theorem towerAction_eq_act_inl_of_mem₃ {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = T.act ⟨SemidirectProduct.inl d, hd⟩ z := dif_pos hd

theorem towerAction_mul₅ {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : d * d' ∈ T.D := T.D.mul_mem hd hd'
  rw [towerAction_eq_act_inl_of_mem₃ h, towerAction_eq_act_inl_of_mem₃ hd, towerAction_eq_act_inl_of_mem₃ hd']
  have : (⟨SemidirectProduct.inl (d * d'), h⟩ : T.E) = ⟨SemidirectProduct.inl d, hd⟩ * ⟨SemidirectProduct.inl d', hd'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]
  rfl

theorem towerAction_one₆ (T : Pre0 A) (z : T.KK) : T.a 1 z = z := by
  have h : (1 : X.F) ∈ T.D := T.D.one_mem
  rw [towerAction_eq_act_inl_of_mem₃ h]
  have : (⟨SemidirectProduct.inl 1, h⟩ : T.E) = 1 := Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]
  rfl

theorem towerAction_inv_apply {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d⁻¹ (T.a d z) = z := by
  rw [← towerAction_mul₅ (T.D.inv_mem hd) hd, inv_mul_cancel, towerAction_one₆]

theorem towerAction_apply_inv {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← towerAction_mul₅ hd (T.D.inv_mem hd), mul_inv_cancel, towerAction_one₆]

theorem eq_of_towerAction_eq₂ {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) :
    d = d' := by
  have h1 : T.act ⟨SemidirectProduct.inl d, hd⟩ = T.act ⟨SemidirectProduct.inl d', hd'⟩ := by
    ext z; rw [← towerAction_eq_act_inl_of_mem₃ hd, ← towerAction_eq_act_inl_of_mem₃ hd']; exact h z
  have h2 := congrArg Subtype.val (T.faith h1)
  exact SemidirectProduct.inl_injective h2

theorem towerAction_eq_self_of_mem_fixedField₂ {T : Pre0 A} {V : Subgroup X.F} {d : X.F} (hd : d ∈ T.D ⊓ V) (z : T.KK) (hz : z ∈ T.M V) :
    T.a d z = z := hz d hd

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
def hasTrivialPlaceStabilizer₂ (T : Pre0 A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) : Prop := ∀ d, d ∈ V → T.SplitTowerMapsPlace d O O → d = 1

theorem procyclic_one_eq_singleton₃ : (Cyc (1 : X.F) : Set X.F) = {1} := by
  unfold Cyc
  rw [Subgroup.topologicalClosure_coe]
  have : ((Subgroup.zpowers (1 : X.F)) : Set X.F) = {1} := by
    rw [Subgroup.zpowers_one_eq_bot]; rfl
  rw [this, closure_singleton]

theorem generator_eq_one_iff_hasTrivialPlaceStabilizer {T : Pre0 A} {V : Subgroup X.F} {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν = 1 ↔ hasTrivialPlaceStabilizer₂ T V O := by
  constructor
  · rintro rfl d hd hM
    have := (h.1 d).2 ⟨hd, hM⟩
    have h2 : d ∈ (Cyc (1 : X.F) : Set X.F) := this
    rw [procyclic_one_eq_singleton₃] at h2
    exact h2
  · intro hS
    have hν : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
    obtain ⟨h1, h2⟩ := (h.1 ν).1 hν
    exact hS ν h1 h2

theorem hasTrivialPlaceStabilizer_of_translate {T : Pre0 A} {V : Subgroup X.F} {O O' : Place (Qb p) T.KK} {d0 : X.F} (hd0 : d0 ∈ V)
    (hM : T.SplitTowerMapsPlace d0 O O') (hS : hasTrivialPlaceStabilizer₂ T V O) : hasTrivialPlaceStabilizer₂ T V O' := by
  intro d hd hMd
  have hD0 : d0 ∈ T.D := hM.1
  have hD : d ∈ T.D := hMd.1
  have hD0i : d0⁻¹ ∈ T.D := T.D.inv_mem hD0
  have he : d0⁻¹ * d * d0 = 1 := by
    refine hS _ (V.mul_mem (V.mul_mem (V.inv_mem hd0) hd) hd0) ⟨T.D.mul_mem (T.D.mul_mem hD0i hD) hD0, fun z => ?_⟩
    rw [towerAction_mul₅ (T.D.mul_mem hD0i hD) hD0, towerAction_mul₅ hD0i hD]
    have k1 := hM.2 z
    have k2 := hMd.2 (T.a d0 z)
    have k3 := hM.2 (T.a d0⁻¹ (T.a d (T.a d0 z)))
    rw [towerAction_apply_inv hD0] at k3
    rw [k1, k2, k3]
  have : d = d0 * (d0⁻¹ * d * d0) * d0⁻¹ := by group
  rw [this, he]; group

theorem exists_translate_of_comap_eq (hGal : GaloisTheoryStatement p) {T : Pre0 A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O O' : Place (Qb p) T.KK} (h : O.1.comap (algebraMap (T.M V) T.KK) = O'.1.comap (algebraMap (T.M V) T.KK)) :
    ∃ d ∈ V, T.SplitTowerMapsPlace d O O' := by
  refine ((hGal X A T V hV).2.2.2.2.2.2.1 O O').1 fun z hz => ?_
  have := congrArg (fun S : ValuationSubring (T.M V) => (⟨z, hz⟩ : T.M V) ∈ S) h
  simpa using this

def deB (T : Pre0 A) (V : Subgroup X.F) : Set (Place (Qb p) (T.M V)) :=
  {b | ∃ (O : Place (Qb p) T.KK) (ν : X.F), O.1.comap (algebraMap (T.M V) T.KK) = b.1 ∧ T.Gen V O ν ∧ ν ≠ 1}

theorem generator_ne_one_of_mem_branchSet₃ (hGal : GaloisTheoryStatement p) {T : Pre0 A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {b : Place (Qb p) (T.M V)} (hb : b ∈ deB T V) {O : Place (Qb p) T.KK} {ν : X.F}
    (hO : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (hν : T.Gen V O ν) : ν ≠ 1 := by
  obtain ⟨O', ν', hO', hν', hne⟩ := hb
  intro h1
  have hS := (generator_eq_one_iff_hasTrivialPlaceStabilizer hν).1 h1
  obtain ⟨d, hd, hM⟩ := exists_translate_of_comap_eq hGal hV (hO.trans hO'.symm)
  exact hne ((generator_eq_one_iff_hasTrivialPlaceStabilizer hν').2 (hasTrivialPlaceStabilizer_of_translate hd hM hS))

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem exists_finset_coset_representatives₅ (T : Pre0 A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ R : Finset X.F, (∀ r ∈ R, r ∈ T.D) ∧ ∀ d ∈ T.D, ∃ r ∈ R, d * r⁻¹ ∈ V := by
  classical
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  let _ : Fintype (X.F ⧸ V) := Fintype.ofFinite _
  let f : X.F ⧸ V → X.F := fun c =>
    if h : ∃ r ∈ T.D, (r : X.F ⧸ V) = c then (Classical.choose h)⁻¹ else 1
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro r hr
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [f]
    split_ifs with h
    · exact T.D.inv_mem (Classical.choose_spec h).1
    · exact T.D.one_mem
  · intro d hd
    have h : ∃ r ∈ T.D, (r : X.F ⧸ V) = ((d⁻¹ : X.F) : X.F ⧸ V) := ⟨d⁻¹, T.D.inv_mem hd, rfl⟩
    refine ⟨f (d⁻¹ : X.F), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [f, dif_pos h, inv_inv]
    have h2 := (Classical.choose_spec h).2
    rw [QuotientGroup.eq] at h2
    have : d * Classical.choose h = ((Classical.choose h)⁻¹ * d⁻¹)⁻¹ := by group
    rw [this]
    exact V.inv_mem h2

theorem branchSet_finite (T : RamifiedPretower A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    (deB T.toPre0 V).Finite := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  obtain ⟨R, hR1, hR2⟩ := exists_finset_coset_representatives₅ T.toPre0 V hV
  let P : X.F × Place (Qb p) T.KK → Set (Place (Qb p) (T.M V)) := fun q =>
    {b | ∀ z : T.M V, z ∈ b.1 ↔ T.a q.1⁻¹ (z : T.KK) ∈ q.2.1}
  have hsub : ∀ q, (P q).Subsingleton := by
    intro q b hb b' hb'
    apply Subtype.ext
    ext z
    rw [hb z, hb' z]
  refine ((R ×ˢ S : Finset _).finite_toSet.biUnion fun q _ => (hsub q).finite).subset ?_
  rintro b ⟨O, ν, hO, hν, hne⟩
  have hν' : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
  obtain ⟨hνV, hM⟩ := (hν.1 ν).1 hν'
  have hD : ν ∈ T.D := hM.1
  obtain ⟨O0, hO0, e, he1, he2⟩ := hS O ⟨_, hD⟩ rfl
    (fun h => hne (SemidirectProduct.inl_injective (congrArg Subtype.val h)))
    (fun z => by rw [← towerAction_eq_act_inl_of_mem₃ hD]; exact hM.2 z)
  have he : (e : GaloisSemidirectProduct A) = SemidirectProduct.inl (e : GaloisSemidirectProduct A).left := by
    refine SemidirectProduct.ext rfl ?_
    rw [he1]; rfl
  set d := (e : GaloisSemidirectProduct A).left
  have hdD : d ∈ T.D := by
    show SemidirectProduct.inl d ∈ T.E
    rw [← he]; exact e.2
  have hact : ∀ z, T.act e z = T.a d z := by
    intro z; rw [towerAction_eq_act_inl_of_mem₃ hdD]; congr 2; exact Subtype.ext he
  obtain ⟨r, hr, hrV⟩ := hR2 d hdD
  have hrD := hR1 r hr
  refine Set.mem_biUnion (x := (r, O0)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hr, hO0⟩)) ?_
  intro z
  have hvD : d * r⁻¹ ∈ T.D := T.D.mul_mem hdD (T.D.inv_mem hrD)
  have h1 : T.a (d * r⁻¹)⁻¹ (z : T.KK) = z := towerAction_eq_self_of_mem_fixedField₂ ⟨T.D.inv_mem hvD, V.inv_mem hrV⟩ _ z.2
  have h2 : (d⁻¹ : X.F) = r⁻¹ * (d * r⁻¹)⁻¹ := by group
  have h3 : T.a d⁻¹ (z : T.KK) = T.a r⁻¹ (z : T.KK) := by
    rw [h2, towerAction_mul₅ (T.D.inv_mem hrD) (T.D.inv_mem hvD), h1]
  have h4 := he2 (T.a d⁻¹ (z : T.KK))
  rw [hact, towerAction_apply_inv hdD] at h4
  rw [← h3, h4, ← hO]
  rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
def negBranchDivisor₇ (T : RamifiedPretower A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V) :=
  ∑ b ∈ (branchSet_finite T V hV).toFinset, Finsupp.single b (-1)

open Classical in
theorem negBranchDivisor_apply₆ (T : RamifiedPretower A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (b : Place (Qb p) (T.M V)) :
    negBranchDivisor₇ T V hV b = if b ∈ deB T.toPre0 V then -1 else 0 := by
  unfold negBranchDivisor₇
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (branchSet_finite T V hV).toFinset b (fun _ => (-1 : ℤ))]
  simp

theorem simple_pole_iff_mem_negBranchDivisor_space (hGal : GaloisTheoryStatement p) (T : RamifiedPretower A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (z : T.M V) :
    (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) ↔ z ∈ FunctionFieldAdelesRiemannRoch.WW (negBranchDivisor₇ T V hV) := by
  classical
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    refine Or.inr fun b => ?_
    obtain ⟨O, hO⟩ := exists_place_comap_eq₈ T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    rw [negBranchDivisor_apply₆]
    by_cases hb : b ∈ deB T.toPre0 V
    · rw [if_pos hb]; exact (h b O ν hO hν).1
    · rw [if_neg hb]
      refine (h b O ν hO hν).2 ?_
      by_contra hne
      exact hb ⟨O, ν, hO, hν, hne⟩
  · intro h b O ν hO hν
    rcases h with h | h
    · subst h; simp [FunctionFieldAdelesRiemannRoch.ordw_zero_eq_zero]
    have h1 := h b
    rw [negBranchDivisor_apply₆] at h1
    by_cases hb : b ∈ deB T.toPre0 V
    · rw [if_pos hb] at h1
      exact ⟨h1, fun h1' => absurd h1' (generator_ne_one_of_mem_branchSet₃ hGal hV hb hO hν)⟩
    · rw [if_neg hb] at h1
      exact ⟨by omega, fun _ => h1⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_basis_forms_with_simple_poles (hGal : GaloisTheoryStatement p) (T : RamifiedPretower A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) :
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧ ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z) := by
  set D := negBranchDivisor₇ T V hV
  set W := Submodule.span (Qb p) (FunctionFieldAdelesRiemannRoch.WW D)
  have hfin : FiniteDimensional (Qb p) W := ((FunctionFieldAdelesRiemannRoch.riemannRochTheorem_holds (Qb p) (T.M V)) D).2.1
  have hset : (W : Set (T.M V)) = FunctionFieldAdelesRiemannRoch.WW D := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).2.2 D).2
  let b := Module.finBasis (Qb p) W
  refine ⟨Module.finrank (Qb p) W, fun i => (b i : T.M V), ?_, fun z => ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · have hspan : Submodule.span (Qb p) (Set.range fun i => (b i : T.M V)) = W := by
      have : (Set.range fun i => (b i : T.M V)) = W.subtype '' Set.range b := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hspan, simple_pole_iff_mem_negBranchDivisor_space hGal T V hV z, ← hset]
    rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
variable (α : k)
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] (α : k)
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] (α : k)
end
variable {k : Type} [NormedField k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [Algebra k F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open Filter Topology
noncomputable section
variable {k L M : Type} [Field k] [NontriviallyNormedField L] [CompleteSpace L] [Algebra k L]
  [AddCommGroup M] [Module k M]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] [CharZero k] {M : Type} [Field M] [Algebra (RatFunc k) M] [Algebra k M]
  [IsScalarTower k (RatFunc k) M] [FiniteDimensional (RatFunc k) M] {C : Type} [Field C]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem gHom_and_tendsto_logDeriv (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hPnt : Pnt_Cut p) (T : Pre0 A)
    (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (l : X.F → ℤ_[p]) (hl : IsHom p V l)
    (f : ℕ → T.M V) (s : ℕ → T.KK) (hf : ∀ j, f j ≠ 0 ∧ s j ^ (p ^ j) = (f j : T.KK) ∧
      ∀ d ∈ T.D ⊓ V, T.a d (s j) = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s j)
    (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) (L : Subfield G.CC) (x0 : G.CC)
    (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin n → G.CC → G.CC)
    (hs : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hx : io T.x ∉ G.C')
    (hxL : io T.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    (hEv : G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)) :
    G.IsContinuousHomOnOpenSubgroup (fun σ => ![l (q σ)]) ∧ ∀ k, Tendsto (fun j => io ((dx (Qb p) (T.M V) (f j) / f j : T.M V) : T.KK) *
      D k (io T.x)) atTop (𝓝 (G.hy (fun σ => ![l (q σ)]) 0 k * G.θ k)) := by
  obtain ⟨T0, hT0, hq⟩ := hEv
  let W : Subgroup G.De :=
    { carrier := {σ | ∀ s ∈ T0, σ.1 s = s}
      mul_mem' := fun {a b} ha hb s hs => by
        show a.1 (b.1 s) = s
        rw [hb s hs, ha s hs]
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {a} ha s hs => by
        show a.1.symm s = s
        conv_lhs => rw [← ha s hs]
        exact a.1.symm_apply_apply s }
  obtain ⟨-, L', x1, F', hL', -, hW⟩ := hFld.1 n G W ⟨T0, hT0, fun σ h => h⟩
  have hle : ∀ a ∈ G.FF, a ∈ L' := fun a ha => hL'.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  let j : isometricAutFixing L' → G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle a ha)⟩
  have hj : ∀ σ, q (j σ) ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q (j σ)) z) := fun σ =>
    hq (j σ) ((hW (j σ)).1 σ.2.2)
  have hM : ∀ z : T.M V, io z ∈ L' := by
    intro z
    obtain ⟨y, hy, h⟩ := axLemmaBaseField_holds (G.ext hL') (io z) 0 fun σ => by
      rw [(hj σ).2, towerAction_eq_self_of_mem_fixedField₂ (hj σ).1 _ z.2, sub_self, norm_zero]
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h ▸ hy
  have hs0 : ∀ i, io (s i) ≠ 0 := fun i h => by
    have h1 : s i = 0 := (map_eq_zero io).1 h
    have h2 := (hf i).2.1
    rw [h1, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h2
    exact (hf i).1 (Subtype.ext h2.symm)
  have hact : ∀ i (σ : isometricAutFixing L'), σ.1 (io (s i)) =
      G.io (eps p i) ^ (PadicInt.toZModPow i (l (q (j σ)))).val * io (s i) := fun i σ => by
    rw [(hj σ).2, (hf i).2.2 _ (hj σ).1, map_mul, map_pow, hs, algebraMap_epsK_eq_eps]
  have hHom : GaussFieldAbelConverse.Hom L' fun σ => l (q (j σ)) := by
    refine ⟨fun σ τ => ?_, fun i => ⟨{io (s i)}, fun y hy => ?_, fun σ τ h => ?_⟩⟩
    · have : q (j (σ * τ)) = q (j σ) * q (j τ) := by
        refine eq_of_towerAction_eq₂ (hj _).1.1 (T.D.mul_mem (hj _).1.1 (hj _).1.1) fun z => io.injective ?_
        rw [← (hj _).2, towerAction_mul₅ (hj _).1.1 (hj _).1.1, ← (hj σ).2, ← (hj τ).2]
        rfl
      show l _ = _
      rw [this, hl.2 _ (hj _).1.2 _ (hj _).1.2]
    · rw [Finset.mem_singleton.1 hy]
      have hp : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
      refine ⟨Polynomial.X ^ (p ^ i) - Polynomial.C (io (f i)), Polynomial.X_pow_sub_C_ne_zero hp _, fun m => ?_, ?_⟩
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        refine L'.sub_mem ?_ ?_ <;> split_ifs
        exacts [L'.one_mem, L'.zero_mem, hM _, L'.zero_mem]
      · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← map_pow, (hf i).2.1,
          sub_self]
    · refine zmod_eq_of_eps_pow_val_mul_eq G i (hs0 i) ?_
      rw [← hact, ← hact]
      exact h _ (Finset.mem_singleton_self _)
  obtain ⟨⟨D', hD'⟩, h2⟩ := (hHy n 1 G).2.2 L' x1 F' hL'
  obtain ⟨hG, h3⟩ := h2 j (fun σ => ![l (q σ)]) (fun _ => rfl) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hHom
  refine ⟨hG, fun k => ?_⟩
  have hε : isCompatibleRootsOfUnity p fun n => G.io (eps p n) :=
    ⟨by show G.io _ = 1; rw [(isCompatibleRootsOfUnity_eps₄ p).1, map_one],
      fun h => (isCompatibleRootsOfUnity_eps₄ p).2.1 (G.io.injective (h.trans (map_one _).symm)),
      fun n => by show G.io _ ^ p = G.io _; rw [← map_pow, (isCompatibleRootsOfUnity_eps₄ p).2.2]⟩
  have hK : isKummerData (G.ext hL') (fun n => G.io (eps p n)) G.rt (fun i σ => G.κ i (j σ)) :=
    ⟨hε, fun i => ⟨(G.kum i).1, fun σ m => (G.kum i).2 (j σ) m⟩⟩
  have hAp : GaussFieldAbelConverse.Approx (G.ext hL') (fun n => G.io (eps p n)) (fun σ => l (q (j σ))) fun i => io (f i) := by
    choose ρ hρ using fun i => exists_isCompatiblePowRoots (p := p) (io (s i))
    have hf0 : ∀ i, io (f i) ≠ 0 := fun i h => (hf i).1 (Subtype.ext ((map_eq_zero io).1 h))
    have hr : ∀ i, isCompatiblePowRoots p (io (f i)) fun m => ρ i m ^ p ^ i := fun i =>
      ⟨by show ρ i 0 ^ _ = _; rw [(hρ i).1, ← map_pow, (hf i).2.1],
        fun m => by show (ρ i (m + 1) ^ _) ^ p = ρ i m ^ _; rw [← pow_mul, mul_comm, pow_mul, (hρ i).2]⟩
    choose κ hκ using fun i => exists_isKummerMap_of_isCompatiblePowRoots (G.ext hL') hε (hM (f i)) (hf0 i) (hr i)
    refine ⟨_, κ, fun i => ⟨hM _, hf0 i, hr i, hκ i, fun σ => zmod_eq_of_eps_pow_val_mul_eq G i (hs0 i) ?_⟩⟩
    have := hκ i σ i
    simp only [compatible_roots_pow_prime_pow_eq (hρ i).2, (hρ i).1] at this
    rw [← this]
    exact (hact i σ).symm
  have h4 := (((hEta p G.CC (G.ext hL') _ _ _ D' hK hD').1 _ hHom).2.1 _ hAp) k
  rw [h3 D' hD' 0 k]
  refine h4.congr fun i => ?_
  have hxx : io T.x ∈ L' := hM (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
  have e1 : D' k (io T.x) = D k (io T.x) :=
    (((hPnt X A T).2 n G io hs hx).2 L x0 F hL D hxL hD).2.2.1 L' x1 F' hL' D' hD' k _ hxL hxx
  have e2 : D' k (io (f i)) = io (dx (Qb p) (T.M V) (f i) : T.M V) * D' k (io T.x) :=
    derivation_map_eq_map_dx_mul (k := Qb p) (io.comp (algebraMap (T.M V) T.KK)) (D' k)
      (fun a b => (hD' k).2.1 _ (hM a) _ (hM b)) (fun a b => (hD' k).2.2.1 _ (hM a) _ (hM b))
      (fun c => (hD' k).2.2.2.1 _ ((G.memIffMemRangeEmbedding _).2 ⟨_, (hs c).symm⟩)) (f i)
  show D' k (io (f i)) / io (f i) = _
  rw [e2, e1, IntermediateField.coe_div, map_div₀]
  ring

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def kummerFunctionsExist : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) → ∀ (l : X.F → ℤ_[p]), IsHom p V l →
    ∀ j : ℕ, ∃ (F : T.M V) (s : T.KK), F ≠ 0 ∧ s ^ (p ^ j) = (F : T.KK) ∧
      ∀ d ∈ T.D ⊓ V, T.a d s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s

def kummerFunctionOrder : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) → ∀ (l : X.F → ℤ_[p]), IsHom p V l →
    ∀ (j : ℕ) (F : T.M V) (s : T.KK), F ≠ 0 → s ^ (p ^ j) = (F : T.KK) →
      (∀ d ∈ T.D ⊓ V, T.a d s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s) →
      ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        PadicInt.toZModPow j ((FunctionFieldAdelesRiemannRoch.ord b F : ℤ) : ℤ_[p]) = PadicInt.toZModPow j (l ν)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
set_option maxHeartbeats 800000 in
theorem exists_logFormPullbackAt_of_isHom₁₀ (hHy : EtaExistsUnique p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hFld : EtaBoundByIndex p) (apply_eq_root_pow_mul : kummerFunctionsExist p)
    (hOrd : kummerFunctionOrder p) (hGal : GaloisTheoryStatement p)
    (hPnt : Pnt_Cut p) (T : RamifiedPretower A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (m : ℕ) (g : Fin m → T.M V) (hgi : LinearIndependent (Qb p) g)
    (hgs : ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z))
    (l : X.F → ℤ_[p]) (hl : IsHom p V l) : ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν) := by
  classical
  choose f s hf using apply_eq_root_pow_mul X A T.toPre0 V hV l hl
  have ho := fun j => hOrd X A T.toPre0 V hV l hl j (f j) (s j) (hf j).1 (hf j).2.1 (hf j).2.2
  have hl1 : l 1 = 0 := by
    have := hl.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  let S := (branchSet_finite T V hV).toFinset
  have hS : ∀ b, b ∈ S ↔ b ∈ deB T.toPre0 V := fun b => Set.Finite.mem_toFinset _
  have hoff : ∀ j, ∀ Q ∉ S, ‖(FunctionFieldAdelesRiemannRoch.ord Q (f j) : Qb p)‖ ≤ ((p : ℝ)⁻¹) ^ j := by
    intro j Q hQ
    obtain ⟨O, hO⟩ := exists_place_comap_eq₈ T V Q
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    obtain rfl : ν = 1 := by_contra fun h => hQ ((hS Q).2 ⟨O, ν, hO, hν, h⟩)
    have := norm_cast_sub_le_inv_pow_of_toZModPow_eq (ho j Q O 1 hO hν)
    rwa [hl1, map_zero, sub_zero, norm_algebraMap_padicComplex_eq] at this
  obtain ⟨W1, ξ1, f1, p1, r1, b1⟩ := logDerivModFiniteDimAtPlaces_liesOverInfty (k := Qb p) (F := T.M V) S
  obtain ⟨W2, ξ2, f2, p2, r2, b2⟩ := logDerivModFiniteDimAtPlaces_invertedCoord_zero (k := Qb p) (F := T.M V) S
  have hW : W1 ⊓ W2 ≤ Submodule.span (Qb p) (Set.range g) := by
    intro z hz
    refine (hgs z).2 fun b O ν hO hν => ?_
    have hb : ν = 1 → b ∉ S := fun h hb => generator_ne_one_of_mem_branchSet₃ hGal hV ((hS b).1 hb) hO hν h
    by_cases hI : LiesOverInfty b
    · have := p2 z hz.2 b fun h => not_liesOverInfty_of_placeInInvertedCoord 0 b h hI
      exact ⟨this.1, fun h => this.2 (hb h)⟩
    · have := p1 z hz.1 b hI
      exact ⟨this.1, fun h => this.2 (hb h)⟩
  have hsl : ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) →
      isSemilinearOverExtension (Qb p) ℂ_[p] (io.comp (algebraMap (T.M V) T.KK)).toAddMonoidHom := by
    intro n G io hs c z
    show io (algebraMap (T.M V) T.KK (c • z)) = G.io _ * io _
    rw [Algebra.smul_def, map_mul, map_mul, ← hs]
    rfl
  obtain ⟨n0, G0, io0, q0, L0, x0, F0, hL0, D0, hs0, hx0, hxL0, hD0, hEv0⟩ := (hPnt X A T.toPre0).1 V hV
  obtain ⟨hi0, h0⟩ := (hPnt X A T.toPre0).2 n0 G0 io0 hs0 hx0
  obtain ⟨k0, hk0⟩ := (h0 L0 x0 F0 hL0 D0 hxL0 hD0).1
  have t0 := ((gHom_and_tendsto_logDeriv hHy hFld hEta hPnt T.toPre0 V l hl f s hf n0 G0 io0 q0 L0 x0 F0 hL0 D0 hs0 hx0 hxL0 hD0
    hEv0).2 k0).div_const (D0 k0 (io0 T.x))
  simp only [mul_div_cancel_right₀ _ hk0] at t0
  have t1 := t0.sub (exists_norm_logDeriv_sub_le_mul_of_norm_ord_le G0 (io0.comp (algebraMap (T.M V) T.KK)) hs0 hx0 S ξ1 b1 f (fun j => (hf j).1) hoff)
  have t2 := t0.sub (exists_norm_logDeriv_sub_le_mul_of_norm_ord_le G0 (io0.comp (algebraMap (T.M V) T.KK)) hs0 hx0 S ξ2 b2 f (fun j => (hf j).1) hoff)
  obtain ⟨a, ha⟩ := @tendsto_semilinearOverExtension_sum_smul_both (Qb p) ℂ_[p] (T.M V) _ _ _ _ _ _ G0.CC _ (gaussFieldNormedSpace G0) _ (hsl n0 G0 io0 hs0)
    (fun n c y hy h => hi0 n c (fun i => (y i : T.KK))
      (hy.map' ((T.M V).val.toLinearMap.restrictScalars (Qb p)) (LinearMap.ker_eq_bot.2 Subtype.val_injective)) h)
    W1 W2 f1 f2 m g hgi hW (fun j => ξ1 (f j)) (fun j => ξ2 (f j)) (fun j => (r1 _ (hf j).1).1)
    (fun j => (r2 _ (hf j).1).1) _ (t1.congr fun j => sub_sub_cancel _ _) (t2.congr fun j => sub_sub_cancel _ _)
  refine ⟨a, fun n G io q L x1 F hL D hs hx hxL hD hEv => ?_, fun b O ν hO hν => ?_⟩
  · obtain ⟨h1, h2⟩ := gHom_and_tendsto_logDeriv hHy hFld hEta hPnt T.toPre0 V l hl f s hf n G io q L x1 F hL D hs hx hxL hD hEv
    refine ⟨h1, fun k => ?_⟩
    have u1 := (exists_norm_logDeriv_sub_le_mul_of_norm_ord_le G (io.comp (algebraMap (T.M V) T.KK)) hs hx S ξ1 b1 f (fun j => (hf j).1) hoff).add
      (@ha G.CC _ (gaussFieldNormedSpace G) _ (hsl n G io hs)).1
    have u2 := tendsto_nhds_unique (h2 k) ((u1.congr fun j => sub_add_cancel _ _).mul_const (D k (io T.x)))
    rw [zero_add] at u2
    unfold GaussField₂.frm
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul]
    exact u2
  · by_cases hb : b ∈ S
    · have v : Tendsto (fun j => algebraMap (Qb p) ℂ_[p] (FunctionFieldAdelesRiemannRoch.ord b (f j) : Qb p)) atTop (𝓝 (GaussFieldAbelConverse.zc p (l ν))) :=
        tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun j => norm_cast_sub_le_inv_pow_of_toZModPow_eq (ho j b O ν hO hν)) tendsto_inv_prime_pow_zero₂)
      obtain ⟨w1, w2⟩ := ha ℂ_[p] (padicComplexResidue b) (isSemilinearOverExtension_padicComplexResidue b)
      by_cases hI : LiesOverInfty b
      · exact tendsto_nhds_unique w2 (v.congr fun j =>
          congrArg (algebraMap (Qb p) ℂ_[p]) ((r2 _ (hf j).1).2 b hb fun h => not_liesOverInfty_of_placeInInvertedCoord 0 b h hI).symm)
      · exact tendsto_nhds_unique w1 (v.congr fun j => congrArg (algebraMap (Qb p) ℂ_[p]) ((r1 _ (hf j).1).2 b hb hI).symm)
    · obtain rfl : ν = 1 := by_contra fun h => hb ((hS b).2 ⟨O, ν, hO, hν, h⟩)
      rw [hl1, map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dlog_resF_eq_zero_of_isRegularAt b ((FunctionFieldAdelesRiemannRoch.regular_iff b _).2
        (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩) b O 1 hO hν).2 rfl)), map_zero, mul_zero]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.KummerOrders₃
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem kummerFunctionsExist_holds₁₀ : kummerFunctionsExist p := by
  intro X A T V _ hV l hl j
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI := isGalois_over_fixedField T V
  haveI := compactSpace_geometric_inf_of_isOpen T V hV
  haveI : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  let Φ := MulEquiv.ofBijective (splitToGaloisGroup T V) ⟨splitToGaloisGroup_injective T V, splitToGaloisGroup_surjective T V hV⟩
  let χ0 : ↥(T.D ⊓ V) →* Multiplicative (ZMod (p ^ j)) := MonoidHom.mk'
    (fun d => Multiplicative.ofAdd (PadicInt.toZModPow j (l d))) fun a b => by
      rw [Subgroup.coe_mul, hl.2 _ a.2.2 _ b.2.2, map_add, ofAdd_add]
  have h0 : IsOpen (χ0.ker : Set ↥(T.D ⊓ V)) := by
    have hc : Continuous fun d : ↥(T.D ⊓ V) => l d := hl.1.comp_continuous continuous_subtype_val fun d => d.2.2
    have : (χ0.ker : Set ↥(T.D ⊓ V)) = (fun d : ↥(T.D ⊓ V) => l d) ⁻¹' Metric.closedBall 0 ((p : ℝ) ^ (-(j : ℤ))) := by
      ext d
      rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
      rfl
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2
      (Fact.out : p.Prime).ne_zero))).preimage hc
  have h1 : IsOpen ((χ0.comp Φ.symm.toMonoidHom).ker : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
    rw [← isClosed_compl_iff]
    convert (continuous_splitToGaloisGroup T V).isClosedMap _ h0.isClosed_compl using 1
    ext γ
    obtain ⟨d, rfl⟩ := Φ.surjective γ
    refine Iff.trans ?_ (splitToGaloisGroup_injective T V).mem_set_image.symm
    simp
  obtain ⟨s, hs0, hs⟩ := exists_galois_eigenvector _ h1 (fun c => algebraMap (Qb p) (T.M V) (algClosureRootOfUnity p j ^ c.toAdd.val))
    (fun c => (map_ne_zero _).2 (pow_ne_zero _ (epsK_ne_zero p j))) fun c d => by
      rw [toAdd_mul, algClosureRootOfUnity_pow_val_add, map_mul]
  have h2 : ∀ d ∈ T.D ⊓ V, T.a d s =
      algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s := fun d hd => by
    have := hs (Φ ⟨d, hd⟩)
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Φ.symm_apply_apply, ← IsScalarTower.algebraMap_apply,
      map_pow] at this
    exact (splitToGaloisGroup_apply T V ⟨d, hd⟩ s).symm.trans this
  refine ⟨⟨s ^ p ^ j, fun d hd => ?_⟩, s, fun h => pow_ne_zero _ hs0 (congrArg Subtype.val h), rfl, h2⟩
  rw [← splitGeometricRingAut_apply T hd.1, map_pow, splitGeometricRingAut_apply, h2 d hd, mul_pow, ← pow_mul, mul_comm _ (p ^ j), pow_mul, ← map_pow,
    (epsK_isPrimitiveRoot p j).pow_eq_one, map_one, one_pow, one_mul]

theorem kummerFunctionOrder_holds₁₀ : kummerFunctionOrder p := by
  intro X A T V _ hV l _ j F s hF hs ha b O ν hb hν
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain rfl : splitPlaceBelow T V O = b := Subtype.ext hb
  obtain ⟨t, ht, ht'⟩ := exists_isUnif_splitPlaceBelow_parameter T V hV O
  have h0 := ord_spec (splitPlaceBelow T V O) ht hF
  generalize ord (splitPlaceBelow T V O) F = n at h0 ⊢
  have hv : O.1.valuation s ^ p ^ j = O.1.valuation (t : T.KK) ^ n := by
    rw [← map_pow, hs]
    exact valuation_map_eq_zpow_of_comap (algebraMap (T.M V) T.KK) O.1 (x := F) (y := t) ht.1 n h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hs
    exact hF (Subtype.ext hs.symm)
  have hvs : O.1.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have hvt : O.1.valuation (t : T.KK) ≠ 0 := (Valuation.ne_zero_iff _).2 ht'.2.1
  obtain ⟨i, hi, hg⟩ := (Nat.dvd_prime_pow hp).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right n (p ^ j : ℕ)))
  obtain ⟨m, hm⟩ : ((p ^ i : ℕ) : ℤ) ∣ n := hg ▸ Int.gcd_dvd_left n _
  have hB := Int.gcd_eq_gcd_ab n (p ^ j : ℕ)
  rw [hg] at hB
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
  set s1 := s ^ n.gcdA (p ^ (r + i) : ℕ) * (t : T.KK) ^ n.gcdB (p ^ (r + i) : ℕ)
  have h1 : O.1.valuation s1 ^ p ^ (r + i) = O.1.valuation (t : T.KK) ^ p ^ i := by
    rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (n.gcdA _), zpow_mul,
      zpow_natCast, hv, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hvt, mul_comm (n.gcdB _), ← hB,
      zpow_natCast]
  have h2 : O.1.valuation s1 ^ p ^ r = O.1.valuation (t : T.KK) := by
    rw [pow_add, pow_mul] at h1
    exact (pow_left_inj₀ zero_le zero_le (pow_ne_zero _ hp.ne_zero)).1 h1
  have hs1 : s1 ≠ 0 := mul_ne_zero (zpow_ne_zero _ hs0) (zpow_ne_zero _ ht'.2.1)
  have h3 : O.1.valuation (s / s1 ^ m) = 1 := by
    refine (pow_eq_one_iff_of_nonneg zero_le (NeZero.ne (p ^ (r + i)))).1 ?_
    rw [map_div₀, map_zpow₀, div_pow, hv, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, h1,
      ← zpow_natCast, ← zpow_mul, ← hm, div_self (zpow_ne_zero _ hvt)]
  have hν1 := (hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  let ν0 : ↥(T.D ⊓ V) := ⟨ν, hν1.2.1, hν1.1⟩
  have hst : stabilisesValuationRing O.1 (splitToGaloisGroup T V ν0) := fun z => by rw [splitToGaloisGroup_apply]; exact hν1.2.2 z
  obtain ⟨c, hc⟩ : ∃ c : Qb p, congruentToConstant O.1 (s / s1 ^ m) c := by
    obtain ⟨W, hW, h4⟩ := exists_isOpen_mem_fixedField₂ T (s / s1 ^ m)
    haveI := finiteDimensional_fixedField_of_isOpen₅ T hW
    obtain ⟨c, hc⟩ := exists_value_thm (splitPlaceBelow T W O) (g := ⟨_, h4⟩) ((O.1.valuation_le_one_iff _).1 h3.le)
    refine ⟨c, ?_⟩
    have := (comap_valuation_lt_one_iff₆ (algebraMap (T.M W) T.KK) O.1 _).1 hc
    rwa [map_sub, ← IsScalarTower.algebraMap_apply] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    unfold congruentToConstant at hc
    rw [map_zero, sub_zero, h3] at hc
    exact lt_irrefl _ hc
  have h5 := acts_unit O.2.1 hst hc0 hc
  have h6 : actsByConstant O.1 (splitToGaloisGroup T V ν0) (s1 ^ m) (algClosureRootOfUnity p r ^ m) := by
    unfold actsByConstant
    rw [map_zpow₀, ← div_zpow, splitToGaloisGroup_apply]
    exact congruentToConstant_zpow O.2.1 (epsK_ne_zero p r) (hν.2 t s1 r ht' h2) m
  have h7 := actsByConstant_mul O.2.1 h5 h6
  unfold actsByConstant at h7
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ hs1), one_mul, splitToGaloisGroup_apply, ha ν ν0.2, mul_div_cancel_right₀ _ hs0,
    ← map_pow, ← compatible_roots_pow_pow p (algClosureRootOfUnity p) (epsK_succ_pow p) r i, ← zpow_natCast _ (p ^ i), ← zpow_mul, ← hm] at h7
  have h8 := eq_of_congruentToConstant_algebraMap O.2.1 h7
  rw [← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ (epsK_ne_zero p _)), ← zpow_sub₀ (epsK_ne_zero p _),
    (epsK_isPrimitiveRoot p _).zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub] at h8
  rw [map_intCast, h8, Int.cast_natCast, ZMod.natCast_zmod_val]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.KummerOrders₃
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem logFormBasisStatement_of (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatement p)
    (hPnt : Pnt_Cut p) : LogFormBasisStatement p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := exists_basis_forms_with_simple_poles hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    exists_logFormPullbackAt_of_isHom₁₀ hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.KummerOrders₃.kummerFunctionsExist_holds₁₀ p) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.KummerOrders₃.kummerFunctionOrder_holds₁₀ p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := exists_place_comap_eq₈ T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.BranchDivisor
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)
variable {G}
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def IsDualCoordinates {X : Base p} (V : Subgroup X.F) {R : ℕ} (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]) : Prop :=
  (∀ j, b j ∈ V) ∧ (∀ i, IsHom p V fun v => P0 v i) ∧ ∀ w : X.F → ℂ_[p], ContinuousOn w V →
    (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ v ∈ V, w v = form (fun j => w (b j)) (P0 v)

theorem exists_isDualCoordinates₆ (X : Base p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (R : ℕ) (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]), IsDualCoordinates V b P0 := by
  classical
  obtain ⟨h, a, b, hS, -⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p X.hyp.1.2.2.1 X.α X.β X.hyp.2.1 V hV
  choose l hl hlv using AbsoluteGrothendieck.SecondMomentModules.Mod.exists_hom_dual_surfaceGenerators p hS
  have ha : ∀ i, AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b (Fin.castAdd h i) = a i := fun i => Fin.append_left _ _ i
  have hb : ∀ i, AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b (Fin.natAdd h i) = b i := fun i => Fin.append_right _ _ i
  refine ⟨h + h, AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b, fun v i => l i v, fun j => ?_, hl, fun w hc hw v hv => ?_⟩
  · induction j using Fin.addCases with
    | left i => rw [ha]; exact (a i).2
    | right i => rw [hb]; exact (b i).2
  · have key : ∀ j, w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b j) -
        ∑ i, GaussFieldAbelConverse.zc p (l i (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b j)) * w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b i) = 0 := fun j => by
      simp [hlv, apply_ite (GaussFieldAbelConverse.zc p)]
    have h1 := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf (p := p) V hV a b hS
      (fun y : V => w y - ∑ i, GaussFieldAbelConverse.zc p (l i y) * w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b i))
      ⟨(continuousOn_iff_continuous_restrict.1 hc).sub (continuous_finset_sum _ fun i _ =>
        (continuous_zc_weightOneForms.comp (continuousOn_iff_continuous_restrict.1 (hl i).1)).mul continuous_const), fun x y => by
        simp only [Subgroup.coe_mul, hw _ x.2 _ y.2, (hl _).2 _ x.2 _ y.2, map_add, add_mul, Finset.sum_add_distrib]
        ring⟩ (fun i => by rw [← ha]; exact key _) (fun i => by rw [← hb]; exact key _)
    have h2 : w v - ∑ i, GaussFieldAbelConverse.zc p (l i v) * w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b i) = 0 := congrFun h1 ⟨v, hv⟩
    rw [sub_eq_zero] at h2
    rw [h2, form]

theorem isHom_eq_sum_dualCoordinates₂ {X : Base p} {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (h : IsDualCoordinates V b P0) (l : X.F → ℤ_[p]) (hl : IsHom p V l) (v : X.F) (hv : v ∈ V) :
    l v = ∑ j, P0 v j * l (b j) := by
  apply zc_injective_weightOneForms
  rw [h.2.2 (fun v => GaussFieldAbelConverse.zc p (l v)) (continuous_zc_weightOneForms.comp_continuousOn hl.1)
    (fun x hx y hy => by rw [hl.2 x hx y hy, map_add]) v hv]
  simp [form]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {KK Γ : Type} [Field KK] [Algebra (Qb p) KK] {x : KK} {act : Γ → KK → KK} {Q : Set Γ}
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem om_logFormPullbackAt_cxT (hP : Pnt_Cut p) {X : Base p} {A : Arith X} (T : Pre0 A) (x' : T.KK)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (hx' : Dx x' ≠ 0) (Q : Set X.F) {h m : ℕ}
    (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK)
    (hD : LogFormPullbackAt p x' T.a Q c P a g) : LogFormPullbackAt p T.x T.a Q c P a (fun i => g i * Dx x') := by
  refine logFormPullbackAt_coordinate_change T.x x' (Dx x') T.a Q c P a g ?_ hD
  intro n G io hs hx L x0 F hL D hxL hD1
  obtain ⟨-, hP2⟩ := hP X A T
  obtain ⟨-, hP3⟩ := hP2 n G io hs hx
  obtain ⟨-, hB, -, -⟩ := hP3 L x0 F hL D hxL hD1
  obtain ⟨L', x1, F', hL', D', hLL, hB', hD', hag⟩ := hB {x'}
  have hxL' : io T.x ∈ L' := hLL hxL
  obtain ⟨⟨k0, hk0⟩, -, -, hch⟩ := hP3 L' x1 F' hL' D' hxL' hD'
  have hx'L : io x' ∈ L' := hB' x' (Finset.mem_singleton_self _)
  refine ⟨L', x1, F', hL', D', hx'L, fun hC => ?_, hD', fun k => ?_⟩
  · have e := hch Dx hDx x' hx'L k0
    have h0 : D' k0 (io x') = 0 := (hD' k0).2.2.2.1 _ hC
    rw [h0] at e
    have : io (Dx x') = 0 := by
      rcases mul_eq_zero.1 e.symm with h | h
      · exact h
      · exact absurd h hk0
    exact hx' ((map_eq_zero io).1 this)
  · rw [hch Dx hDx x' hx'L k, hag k _ hxL]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
def TwistedConstantsField (T : Pre0 A) (_τ : padicAbsGaloisGroup p) : Type := T.KK

variable (T : Pre0 A) (τ : padicAbsGaloisGroup p)
instance : Field (TwistedConstantsField T τ) := T.iF

instance twistedField_algebra_ratFunc : Algebra (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  ((algebraMap (RatFunc (Qb p)) T.KK).comp (ratFuncCoeffAutomorphism τ).toRingHom).toAlgebra

instance omAlgQ : Algebra (Qb p) (TwistedConstantsField T τ) :=
  ((algebraMap (Qb p) T.KK).comp (τ : Qb p →+* Qb p)).toAlgebra

theorem twistedConstantsField_algebraMap_const (s : Qb p) : algebraMap (Qb p) (TwistedConstantsField T τ) s = (algebraMap (Qb p) T.KK (τ s) : T.KK) := rfl

theorem twistedConstantsField_algebraMap_ratFunc₂ (r : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (TwistedConstantsField T τ) r = (algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism τ r) : T.KK) := rfl

instance twistedField_isScalarTower : IsScalarTower (Qb p) (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    rw [twistedConstantsField_algebraMap_const, twistedConstantsField_algebraMap_ratFunc₂, ratFuncCoeffAutomorphism_C, ← IsScalarTower.algebraMap_apply]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} (A : Arith X)
theorem continuous_outerAction_apply (u : A.G1) : Continuous fun y : X.F => A.ρ1 u y :=
  A.cont.comp (continuous_const.prodMk continuous_id)

def omK (f : GaloisSemidirectProduct A) : X.F ≃* X.F := (A.ρ1 f.right).trans (MulAut.conj f.left)

theorem semidirectConj_apply (f : GaloisSemidirectProduct A) (v : X.F) : omK A f v = f.left * A.ρ1 f.right v * f.left⁻¹ := rfl

theorem outerAction_apply_inv (u : A.G1) (y : X.F) : A.ρ1 u (A.ρ1 u⁻¹ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem outerAction_inv_apply (u : A.G1) (y : X.F) : A.ρ1 u⁻¹ (A.ρ1 u y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem conj_inl_eq_inl_semidirectConj (f : GaloisSemidirectProduct A) (v : X.F) :
    f * SemidirectProduct.inl v * f⁻¹ = SemidirectProduct.inl (omK A f v) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, outerAction_apply_inv, semidirectConj_apply]
  · simp

theorem semidirectConj_symm_apply (f : GaloisSemidirectProduct A) (v : X.F) :
    (omK A f).symm v = A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) := by
  apply (omK A f).injective
  rw [MulEquiv.apply_symm_apply, semidirectConj_apply, outerAction_apply_inv]
  group

theorem inv_conj_inl_eq_inl_semidirectConj_symm (f : GaloisSemidirectProduct A) (v : X.F) :
    f⁻¹ * SemidirectProduct.inl v * f = SemidirectProduct.inl ((omK A f).symm v) := by
  have h := conj_inl_eq_inl_semidirectConj A f ((omK A f).symm v)
  rw [MulEquiv.apply_symm_apply] at h
  rw [← h]
  group

theorem continuous_semidirectConj (f : GaloisSemidirectProduct A) : Continuous (omK A f) :=
  (continuous_const.mul (continuous_outerAction_apply A f.right)).mul continuous_const

theorem continuous_semidirectConj_symm (f : GaloisSemidirectProduct A) : Continuous (omK A f).symm := by
  have : ((omK A f).symm : X.F → X.F) = fun v => A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) :=
    funext (semidirectConj_symm_apply A f)
  rw [this]
  exact (continuous_outerAction_apply A _).comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem semidirect_conj_right₅ (f e : GaloisSemidirectProduct A) : (f * e * f⁻¹).right = f.right * e.right * f.right⁻¹ := by simp

theorem semidirect_conj_left₄ (f e : GaloisSemidirectProduct A) :
    (f * e * f⁻¹).left = omK A f e.left * (f.left * A.ρ1 (f * e * f⁻¹).right f.left⁻¹) := by
  rw [semidirect_conj_right₅]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
    semidirectConj_apply, map_mul, MulAut.mul_apply, outerAction_apply_inv]
  group

theorem semidirect_inl_injective₃ : Function.Injective (SemidirectProduct.inl : X.F → GaloisSemidirectProduct A) :=
  SemidirectProduct.inl_injective

theorem om_openSubgroupNhds (S : Set A.G1) (hS : IsOpen S) (h1 : (1 : A.G1) ∈ S) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → u ∈ S := by
  have ho : IsOpen (Subtype.val '' S : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val S hS
  have hm : (Subtype.val '' S : Set (padicAbsGaloisGroup p)) ∈ 𝓝 (1 : padicAbsGaloisGroup p) := ho.mem_nhds ⟨1, h1, rfl⟩
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 hm
  have := hE
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun u hu => ?_⟩
  obtain ⟨u0, hu0, he⟩ := hsub hu
  rwa [Subtype.ext he] at hu0

theorem exists_openSubgroup_mul_action_inv_mem (y : X.F) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → y * A.ρ1 u y⁻¹ ∈ N := by
  refine om_openSubgroupNhds A {u | y * A.ρ1 u y⁻¹ ∈ N} ?_ ?_
  · exact hN.preimage (continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const)))
  · show y * A.ρ1 1 y⁻¹ ∈ N
    rw [map_one, MulAut.one_apply, mul_inv_cancel]
    exact N.one_mem

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (f : GaloisSemidirectProduct A)
abbrev omS (e : GaloisSemidirectProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

theorem galoisProjection_conj₃ (e : GaloisSemidirectProduct A) : omS (f * e * f⁻¹) = omS f * omS e * (omS f)⁻¹ := by
  simp [omS]

theorem galoisProjection_inv_conj₃ (e : GaloisSemidirectProduct A) : omS (f⁻¹ * e * f) = (omS f)⁻¹ * omS e * omS f := by
  simp [omS]

def omE : Subgroup (GaloisSemidirectProduct A) := T.E.map ((MulAut.conj f : GaloisSemidirectProduct A ≃* GaloisSemidirectProduct A) : GaloisSemidirectProduct A →* GaloisSemidirectProduct A)

theorem mem_conjSubgroup_iff₁₁ (x : GaloisSemidirectProduct A) : x ∈ omE T f ↔ f⁻¹ * x * f ∈ T.E := by
  rw [omE, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

def conjSubgroupEquiv : T.E ≃* omE T f := MulEquiv.subgroupMap (MulAut.conj f) T.E

theorem conjSubgroupEquiv_apply (e : T.E) : ((conjSubgroupEquiv T f e : omE T f) : GaloisSemidirectProduct A) = f * e * f⁻¹ := by
  rfl

theorem conjSubgroupEquiv_symm (e' : omE T f) : (((conjSubgroupEquiv T f).symm e' : T.E) : GaloisSemidirectProduct A) = f⁻¹ * e' * f := by
  have h := conjSubgroupEquiv_apply T f ((conjSubgroupEquiv T f).symm e')
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; group

def conjSubgroupAction : omE T f →* RingAut (TwistedConstantsField T (omS f)⁻¹) := T.act.comp (conjSubgroupEquiv T f).symm.toMonoidHom

theorem conjSubgroupAction_apply (e' : omE T f) (z : T.KK) : conjSubgroupAction T f e' z = T.act ((conjSubgroupEquiv T f).symm e') z := rfl

theorem conjSubgroupAction_iso (e : T.E) (z : T.KK) : conjSubgroupAction T f (conjSubgroupEquiv T f e) z = T.act e z := by
  rw [conjSubgroupAction_apply, MulEquiv.symm_apply_apply]

theorem conjSubgroupAction_algebraMap_const₅ (e' : omE T f) (s : Qb p) :
    conjSubgroupAction T f e' (algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) ((((e' : GaloisSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) s) := by
  rw [twistedConstantsField_algebraMap_const, twistedConstantsField_algebraMap_const, conjSubgroupAction_apply, T.semi]
  congr 1
  have h := galoisProjection_inv_conj₃ f (e' : GaloisSemidirectProduct A)
  simp only [omS] at h
  rw [← conjSubgroupEquiv_symm T f e'] at h
  rw [h, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  congr 2
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem conjSubgroupAction_algebraMap_ratFunc₇ (e' : omE T f) (he : (e' : GaloisSemidirectProduct A).right = 1) (r : RatFunc (Qb p)) :
    conjSubgroupAction T f e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r := by
  rw [twistedConstantsField_algebraMap_ratFunc₂, conjSubgroupAction_apply]
  refine T.fixX _ ?_ _
  rw [conjSubgroupEquiv_symm]
  simp [he]

theorem conjSubgroupAction_injective₈ : Function.Injective (conjSubgroupAction T f) :=
  T.faith.comp (conjSubgroupEquiv T f).symm.injective

theorem isClosed_inl_mem_conjSubgroup₅ : IsClosed {d : X.F | SemidirectProduct.inl d ∈ omE T f} := by
  have h : {d : X.F | SemidirectProduct.inl d ∈ omE T f} =
      (omK A f).symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_conjSubgroup_iff₁₁, inv_conj_inl_eq_inl_semidirectConj_symm]
  rw [h]
  exact T.D_closed.preimage (continuous_semidirectConj_symm A f)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (f : GaloisSemidirectProduct A)
theorem action_right_left_eq_conj (e : GaloisSemidirectProduct A) :
    A.ρ1 f.right e.left = f.left⁻¹ * (f * e * f⁻¹).left * A.ρ1 (f * e * f⁻¹).right f.left := by
  rw [semidirect_conj_left₄, semidirectConj_apply, map_inv]
  group

theorem exists_open_conjSubgroupAction_eq_self₄ (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : omE T f, (e : GaloisSemidirectProduct A).left ∈ N →
      (((e : GaloisSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → conjSubgroupAction T f e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  let N1 : Subgroup X.F := N.comap (A.ρ1 f.right⁻¹).toMonoidHom
  have hN1 : IsOpen (N1 : Set X.F) := hN.preimage (continuous_outerAction_apply A _)
  let N' : Subgroup X.F := N1.comap (MulAut.conj f.left⁻¹).toMonoidHom
  have hN' : IsOpen (N' : Set X.F) :=
    hN1.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨W, hW, hW1⟩ := exists_openSubgroup_mul_action_inv_mem A f.left⁻¹ N1 hN1
  let U' : Subgroup (padicAbsGaloisGroup p) := U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W
  have hU' : IsOpen (U' : Set (padicAbsGaloisGroup p)) :=
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW
  refine ⟨N', U', hN', hU', fun e' h1 h2 => ?_⟩
  rw [conjSubgroupAction_apply]
  have he : (((conjSubgroupEquiv T f).symm e' : T.E) : GaloisSemidirectProduct A) = f⁻¹ * e' * f := conjSubgroupEquiv_symm T f e'
  have he' : (e' : GaloisSemidirectProduct A) = f * ((conjSubgroupEquiv T f).symm e' : GaloisSemidirectProduct A) * f⁻¹ := by rw [he]; group
  refine hz _ ?_ ?_
  · have h3 := action_right_left_eq_conj f (((conjSubgroupEquiv T f).symm e' : T.E) : GaloisSemidirectProduct A)
    rw [← he'] at h3
    have h4 : A.ρ1 f.right (((conjSubgroupEquiv T f).symm e' : T.E) : GaloisSemidirectProduct A).left ∈ N1 := by
      rw [h3]
      have h5 : f.left⁻¹ * (e' : GaloisSemidirectProduct A).left * f.left⁻¹⁻¹ ∈ N1 := h1
      have h6 := hW1 (e' : GaloisSemidirectProduct A).right h2.2
      rw [inv_inv] at h5 h6
      have h7 := N1.mul_mem h5 h6
      convert h7 using 1
      group
    have h8 : A.ρ1 f.right⁻¹ (A.ρ1 f.right (((conjSubgroupEquiv T f).symm e' : T.E) : GaloisSemidirectProduct A).left) ∈ N := h4
    rwa [outerAction_inv_apply] at h8
  · have h9 := galoisProjection_inv_conj₃ f (e' : GaloisSemidirectProduct A)
    rw [← he] at h9
    show omS (((conjSubgroupEquiv T f).symm e' : T.E) : GaloisSemidirectProduct A) ∈ U
    rw [h9]
    have h10 : (omS f)⁻¹ * omS (e' : GaloisSemidirectProduct A) * (omS f)⁻¹⁻¹ ∈ U := h2.1
    rwa [inv_inv] at h10

theorem exists_open_subset_image_conjSubgroup₄ (N' : Subgroup X.F) (hN' : IsOpen (N' : Set X.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : omE T f, (e : GaloisSemidirectProduct A).left ∈ N' ∧ (((e : GaloisSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = τ := by
  let N : Subgroup X.F := N'.comap (omK A f).toMonoidHom
  have hN : IsOpen (N : Set X.F) := hN'.preimage (continuous_semidirectConj A f)
  obtain ⟨U, hU, hU1⟩ := T.img N hN
  obtain ⟨W, hW, hW1⟩ := exists_openSubgroup_mul_action_inv_mem A f.left N' hN'
  refine ⟨U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W,
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun τ hτ => ?_⟩
  obtain ⟨e, he1, he2⟩ := hU1 _ hτ.1
  have he3 : omS (f * (e : GaloisSemidirectProduct A) * f⁻¹) = τ := by
    rw [galoisProjection_conj₃]
    have : omS (e : GaloisSemidirectProduct A) = (omS f)⁻¹ * τ * (omS f)⁻¹⁻¹ := he2
    rw [this]; group
  refine ⟨conjSubgroupEquiv T f e, ?_, ?_⟩
  · rw [conjSubgroupEquiv_apply, semidirect_conj_left₄]
    refine N'.mul_mem he1 (hW1 _ ?_)
    have : omS (f * (e : GaloisSemidirectProduct A) * f⁻¹) ∈ W := he3 ▸ hτ.2
    exact this
  · rw [conjSubgroupEquiv_apply]; exact he3

theorem mem_span_twistedConstantsField₈ (τ : padicAbsGaloisGroup p) (B : Finset T.KK) (z : T.KK)
    (h : z ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK)) :
    (@id (TwistedConstantsField T τ) z) ∈ Submodule.span (RatFunc (Qb p)) (@id (Set (TwistedConstantsField T τ)) (B : Set T.KK)) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have h2 := Submodule.smul_mem (Submodule.span (RatFunc (Qb p)) (@id (Set (TwistedConstantsField T τ)) (B : Set T.KK)))
      ((ratFuncCoeffAutomorphism τ).symm r) hx
    convert h2 using 1
    simp only [id]
    rw [Algebra.smul_def]
    show _ = algebraMap _ T.KK (ratFuncCoeffAutomorphism τ ((ratFuncCoeffAutomorphism τ).symm r)) * x
    rw [RingEquiv.apply_symm_apply]

theorem exists_finset_span_conjSubgroupAction_fixed₂ : ∃ B : Finset (TwistedConstantsField T (omS f)⁻¹), ∀ z : TwistedConstantsField T (omS f)⁻¹,
    (∀ e : omE T f, (e : GaloisSemidirectProduct A).right = 1 → conjSubgroupAction T f e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsField T (omS f)⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    have h := hz (conjSubgroupEquiv T f e) (by rw [conjSubgroupEquiv_apply]; simp [he])
    exact (conjSubgroupAction_iso T f e z).symm.trans h
  exact mem_span_twistedConstantsField₈ T _ B z h1

def conjBarePretower : Pre0 A where
  KK := TwistedConstantsField T (omS f)⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc T _
  iK := omAlgQ T _
  iT := twistedField_isScalarTower T _
  E := omE T f
  act := conjSubgroupAction T f
  faith := conjSubgroupAction_injective₈ T f
  semi := conjSubgroupAction_algebraMap_const₅ T f
  cont := exists_open_conjSubgroupAction_eq_self₄ T f
  img := exists_open_subset_image_conjSubgroup₄ T f
  D_closed := isClosed_inl_mem_conjSubgroup₅ T f
  fixX := conjSubgroupAction_algebraMap_ratFunc₇ T f
  fin := exists_finset_span_conjSubgroupAction_fixed₂ T f

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p}
theorem map_mem_procyclic₄ (φ : X.F →* X.F) (hφ : Continuous φ) (y d : X.F) (hd : d ∈ Cyc y) : φ d ∈ Cyc (φ y) := by
  have hd' : d ∈ closure ((Subgroup.zpowers y : Subgroup X.F) : Set X.F) := hd
  show φ d ∈ closure ((Subgroup.zpowers (φ y) : Subgroup X.F) : Set X.F)
  refine closure_mono ?_ (image_closure_subset_closure_image hφ ⟨d, hd', rfl⟩)
  rintro _ ⟨b, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, by simp⟩

theorem mem_procyclic_trans₄ (y z d : X.F) (hz : z ∈ Cyc y) (hd : d ∈ Cyc z) : d ∈ Cyc y :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hz)
    (Subgroup.isClosed_topologicalClosure _) hd

theorem padicInt_hom_mem_procyclic (e : Multiplicative ℤ_[p] →* X.F) (he : Continuous e) (a : ℤ_[p]) :
    e (Multiplicative.ofAdd a) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  let g : ℤ_[p] → X.F := fun b => e (Multiplicative.ofAdd b)
  have hg : Continuous g := he.comp continuous_ofAdd
  have ha : a ∈ closure (Set.range (Nat.cast : ℕ → ℤ_[p])) := (PadicInt.denseRange_natCast (p := p)).closure_eq ▸ trivial
  show g a ∈ closure ((Subgroup.zpowers (e (Multiplicative.ofAdd 1)) : Subgroup X.F) : Set X.F)
  refine closure_mono ?_ (image_closure_subset_closure_image hg ⟨a, ha, rfl⟩)
  rintro _ ⟨b, ⟨n, rfl⟩, rfl⟩
  refine ⟨n, ?_⟩
  show e (Multiplicative.ofAdd 1) ^ (n : ℤ) = e (Multiplicative.ofAdd (n : ℤ_[p]))
  rw [zpow_natCast, ← map_pow, ← ofAdd_nsmul, nsmul_one]

variable {A : Arith X} (T : RamifiedPretower A) (f : GaloisSemidirectProduct A)
def placeToConjugate (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfConjugate (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have h := O.2.1 (omS f c)
    rw [show algebraMap (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) (omS f c) =
      (algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f c)) : T.KK) from rfl, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at h
    exact h, O.2.2⟩

theorem placeToConjugate_placeOfConjugate (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : placeToConjugate T f (placeOfConjugate T f O) = O := rfl

theorem placeOfConjugate_placeToConjugate (O : Place (Qb p) T.KK) : placeOfConjugate T f (placeToConjugate T f O) = O := rfl

theorem mem_conjBarePretower_geometricPart_iff (d : X.F) : d ∈ (conjBarePretower T.toPre0 f).D ↔ (omK A f).symm d ∈ T.D := by
  show SemidirectProduct.inl d ∈ omE T.toPre0 f ↔ SemidirectProduct.inl _ ∈ T.E
  rw [mem_conjSubgroup_iff₁₁, inv_conj_inl_eq_inl_semidirectConj_symm]

theorem towerAction_eq_act_of_inl_mem₄ {T : Pre0 A} {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := dif_pos h

theorem towerAction_eq_self_of_inl_not_mem {T : Pre0 A} {d : X.F} (h : SemidirectProduct.inl d ∉ T.E) (z : T.KK) :
    T.a d z = z := dif_neg h

theorem conjBarePretower_action_apply (d : X.F) (z : T.KK) : (conjBarePretower T.toPre0 f).a d z = T.a ((omK A f).symm d) z := by
  by_cases h : SemidirectProduct.inl d ∈ omE T.toPre0 f
  · have h' : SemidirectProduct.inl ((omK A f).symm d) ∈ T.E := by
      rw [← inv_conj_inl_eq_inl_semidirectConj_symm, ← mem_conjSubgroup_iff₁₁]; exact h
    have e1 : ((conjSubgroupEquiv T.toPre0 f).symm ⟨_, h⟩ : T.E) = ⟨_, h'⟩ := by
      apply Subtype.ext
      rw [conjSubgroupEquiv_symm]
      exact inv_conj_inl_eq_inl_semidirectConj_symm A f d
    exact (towerAction_eq_act_of_inl_mem₄ (T := conjBarePretower T.toPre0 f) h z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (towerAction_eq_act_of_inl_mem₄ h' z).symm)
  · have h' : SemidirectProduct.inl ((omK A f).symm d) ∉ T.E := by
      rw [← inv_conj_inl_eq_inl_semidirectConj_symm, ← mem_conjSubgroup_iff₁₁]; exact h
    exact (towerAction_eq_self_of_inl_not_mem (T := conjBarePretower T.toPre0 f) h z).trans (towerAction_eq_self_of_inl_not_mem h' z).symm

theorem conjSubgroupAction_finite_ramified_places : ∃ S : Finset (Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) (e : omE T.toPre0 f), (e : GaloisSemidirectProduct A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ conjSubgroupAction T.toPre0 f e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : omE T.toPre0 f,
      (d : GaloisSemidirectProduct A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ conjSubgroupAction T.toPre0 f d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToConjugate T f), fun O e he1 he2 he3 => ?_⟩
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : GaloisSemidirectProduct A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he1]
  have k2 : (conjSubgroupEquiv T.toPre0 f).symm e ≠ 1 := fun h => he2 (by
    have := congrArg (conjSubgroupEquiv T.toPre0 f) h
    rwa [MulEquiv.apply_symm_apply, map_one] at this)
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfConjugate T f O) _ k1 k2 he3
  refine ⟨placeToConjugate T f O0, Finset.mem_image_of_mem _ hO0, conjSubgroupEquiv T.toPre0 f d, ?_, fun z => ?_⟩
  · rw [conjSubgroupEquiv_apply]; simp [hd1]
  · have e2 := conjSubgroupAction_iso T.toPre0 f d z
    refine (hd2 z).trans ?_
    exact iff_of_eq (congrArg (fun y => y ∈ O.1) e2.symm)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : RamifiedPretower A) (f : GaloisSemidirectProduct A)
theorem eq_inl_of_right_eq_one (e : omE T.toPre0 f) (he : (e : GaloisSemidirectProduct A).right = 1) :
    (e : GaloisSemidirectProduct A) = SemidirectProduct.inl (omK A f (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : GaloisSemidirectProduct A).left) := by
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : GaloisSemidirectProduct A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he]
  have k2 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : GaloisSemidirectProduct A) =
      SemidirectProduct.inl (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : GaloisSemidirectProduct A).left :=
    SemidirectProduct.ext rfl (by rw [k1]; rfl)
  rw [← conj_inl_eq_inl_semidirectConj, ← k2, conjSubgroupEquiv_symm]
  group

def conjRamifiedPretower : RamifiedPretower A where
  toPre0 := conjBarePretower T.toPre0 f
  ram := conjSubgroupAction_finite_ramified_places T f

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} (A : Arith X)
def ConjugateCharacterRel (f : GaloisSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v, (omK A f v ∈ V' ↔ v ∈ V) ∧ w' (omK A f v) = chi p (omS f) * omS f • w v

theorem additive_hom_conj_eq₃ (V : Subgroup X.F) (w : X.F → ℂ_[p]) (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v')
    (j a : X.F) (hj : j ∈ V) (ha : a ∈ V) : w (j * a * j⁻¹) = w a := by
  have h1 : w 1 = 0 := by
    have := hw 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have h2 := hw j hj j⁻¹ (V.inv_mem hj)
  rw [mul_inv_cancel, h1] at h2
  rw [hw _ (V.mul_mem hj ha) _ (V.inv_mem hj), hw _ hj _ ha]
  linear_combination -h2

theorem mem_weightOneChar_of_conjugateCharacterRel (f : GaloisSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hVo : IsOpen (V : Set X.F)) (hw : w ∈ SplitWeightOneHoms A V) : w' ∈ SplitWeightOneHoms A V' := by
  have hV' : ∀ v', v' ∈ V' ↔ (omK A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  have hw' : ∀ v', w' v' = chi p (omS f) * omS f • w ((omK A f).symm v') := fun v' => by
    rw [← (hr _).2, MulEquiv.apply_symm_apply]
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p (omS f) * omS f • y :=
      continuous_const.mul (galoisExtendCompletion_continuous (omS f))
    refine ContinuousOn.congr (f := fun v' => chi p (omS f) * omS f • w ((omK A f).symm v')) ?_
      fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp (continuous_semidirectConj_symm A f).continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · let N : Subgroup X.F := V.comap (A.ρ1 f.right⁻¹).toMonoidHom
    have hN : IsOpen (N : Set X.F) := hVo.preimage (continuous_outerAction_apply A _)
    obtain ⟨W, hW, hW1⟩ := exists_openSubgroup_mul_action_inv_mem A f.left⁻¹ N hN
    refine ⟨U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W,
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun u hu v' hv' => ?_⟩
    have hv : (omK A f).symm v' ∈ V := (hV' v').1 hv'
    have hu0 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by
      have h := hu.1
      have h' : (omS f)⁻¹ * (u : padicAbsGaloisGroup p) * (omS f)⁻¹⁻¹ ∈ U := h
      rw [inv_inv] at h'
      simpa [omS] using h'
    obtain ⟨k1, k2⟩ := hU1 _ hu0 _ hv
    have hj : A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) ∈ V := by
      have h := hW1 u hu.2
      rw [inv_inv] at h
      exact h
    have key : (omK A f).symm (A.ρ1 u v') = A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) *
        A.ρ1 (f.right⁻¹ * u * f.right) ((omK A f).symm v') * (A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left))⁻¹ := by
      have e1 : v' = omK A f ((omK A f).symm v') := (MulEquiv.apply_symm_apply _ _).symm
      conv_lhs => rw [e1]
      simp only [semidirectConj_symm_apply, semidirectConj_apply, map_mul, map_inv, MulAut.mul_apply]
      group
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k1) (V.inv_mem hj)
    · rw [hw', key, additive_hom_conj_eq₃ V w ha _ _ hj k1, k2, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul]
      have e2 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) = (omS f)⁻¹ * u * omS f := by simp [omS]
      rw [e2, chi_inv_mul_mul_conj, show omS f * ((omS f)⁻¹ * (u : padicAbsGaloisGroup p) * omS f) = u * omS f by group]
      ring

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} (A : Arith X)
theorem galoisProjection_inv₂ (f : GaloisSemidirectProduct A) : omS f⁻¹ = (omS f)⁻¹ := by simp [omS]

theorem semidirectConj_inv (f : GaloisSemidirectProduct A) (x : X.F) : omK A f⁻¹ x = (omK A f).symm x := by
  apply SemidirectProduct.inl_injective (φ := A.ρ1)
  rw [← conj_inl_eq_inl_semidirectConj, inv_inv, inv_conj_inl_eq_inl_semidirectConj_symm]

theorem conjugateCharacterRel_inv₇ (f : GaloisSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w') :
    ConjugateCharacterRel A f⁻¹ V' V w' w := by
  intro v'
  have h := hr ((omK A f).symm v')
  rw [MulEquiv.apply_symm_apply] at h
  rw [semidirectConj_inv, galoisProjection_inv₂, h.2, chi_inv_mul_inv_smul_chi_mul_smul]
  exact ⟨h.1.symm, rfl⟩

theorem isOpen_of_conjugateCharacterRel₈ (f : GaloisSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : IsOpen (V' : Set X.F) := by
  have e : (V' : Set X.F) = (omK A f).symm ⁻¹' (V : Set X.F) := by
    ext v'
    have h := (hr ((omK A f).symm v')).1
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [e]
  exact hV.preimage (continuous_semidirectConj_symm A f)

theorem mem_weightOneChar_iff_of_conjugateCharacterRel (f : GaloisSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : w' ∈ SplitWeightOneHoms A V' ↔ w ∈ SplitWeightOneHoms A V :=
  ⟨mem_weightOneChar_of_conjugateCharacterRel A f⁻¹ V' V w' w (conjugateCharacterRel_inv₇ A f V V' w w' hr) (isOpen_of_conjugateCharacterRel₈ A f V V' w w' hr hV),
    mem_weightOneChar_of_conjugateCharacterRel A f V V' w w' hr hV⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : RamifiedPretower A) (f : GaloisSemidirectProduct A)
theorem conjRamifiedPretower_coordinate : ((conjRamifiedPretower T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem isHom_comp_semidirectConj_symm (V V' : Subgroup X.F) (hV : ∀ v', v' ∈ V' → (omK A f).symm v' ∈ V) (l : X.F → ℤ_[p])
    (hl : IsHom p V l) : IsHom p V' fun v' => l ((omK A f).symm v') :=
  ⟨hl.1.comp (continuous_semidirectConj_symm A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem om_isHomComp (V V' : Subgroup X.F) (hV : ∀ v, v ∈ V → omK A f v ∈ V') (l : X.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (omK A f v) :=
  ⟨hl.1.comp (continuous_semidirectConj A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem conjRamifiedPretower_action_apply (d : X.F) (z : T.KK) : (conjRamifiedPretower T f).a d z = T.a ((omK A f).symm d) z := conjBarePretower_action_apply T f d z

theorem conjRamifiedPretower_isDifferentialOf (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : T.IsSplitFormOfHom V w g) : (conjRamifiedPretower T f).IsSplitFormOfHom V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omK A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omS f) * omS f • c i, fun v' => P ((omK A f).symm v'),
    fun i => isHom_comp_semidirectConj_symm f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (conjRamifiedPretower T f).KK) (iF' := (conjRamifiedPretower T f).iF) (iK' := (conjRamifiedPretower T f).iK) hE hN (omS f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (conjRamifiedPretower T f).x (conjRamifiedPretower_coordinate T f).symm T.a (conjRamifiedPretower T f).a (T.D ⊓ V) ((conjRamifiedPretower T f).D ⊓ V') (omK A f).symm
      (fun d hd => ⟨(mem_conjBarePretower_geometricPart_iff T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => conjBarePretower_action_apply T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem isDifferentialOf_of_conjRamifiedPretower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : (conjRamifiedPretower T f).IsSplitFormOfHom V' w' g) : T.IsSplitFormOfHom V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omS f)⁻¹ * (omS f)⁻¹ • c i, fun v => P (omK A f v),
    fun i => om_isHomComp f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (conjRamifiedPretower T f).KK) (KK' := T.KK) (iF := (conjRamifiedPretower T f).iF) (iK := (conjRamifiedPretower T f).iK) hE hN (omS f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (conjRamifiedPretower T f).x T.x (conjRamifiedPretower_coordinate T f) (conjRamifiedPretower T f).a T.a ((conjRamifiedPretower T f).D ⊓ V') (T.D ⊓ V) (omK A f)
      (fun d hd => ⟨(mem_conjBarePretower_geometricPart_iff T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((conjRamifiedPretower_action_apply T f (omK A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omK A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem exists_embedding_sum_eq_of_logFormPullbackAt (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g g' : Fin m → T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g') :
    ∃ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC), (∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK),
      LinearIndependent (Qb p) g → ∑ i, G.io (a i) * io (g i) = 0 → a = 0) ∧
      ∑ i, G.io (a i) * io (g i) = ∑ i, G.io (a' i) * io (g' i) := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, hEv⟩ := (hP X A T).1 V hV
  obtain ⟨h1, h2⟩ := (hP X A T).2 n G io hs hx
  obtain ⟨k, hk⟩ := (h2 L x0 F hL D hxL hD).1
  refine ⟨n, G, io, h1, mul_right_cancel₀ hk ?_⟩
  rw [← (H n G io q L x0 F hL D hs hx hxL hD hEv).2 k, ← (H' n G io q L x0 F hL D hs hx hxL hD hEv).2 k]

theorem logFormPullbackAt_unique_form₂ (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {g g' : T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g])
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g']) : g = g' := by
  obtain ⟨n, G, io, -, h⟩ := exists_embedding_sum_eq_of_logFormPullbackAt hP T hV H H'
  exact io.injective (by simpa using h)

theorem logFormPullbackAt_unique_coeff₂ (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g)
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g) : a = a' := by
  obtain ⟨n, G, io, h1, h⟩ := exists_embedding_sum_eq_of_logFormPullbackAt hP T hV H H'
  exact sub_eq_zero.1 (h1 m (a - a') g hg (by simp [sub_mul, Finset.sum_sub_distrib, h]))

theorem derivation_eq_zero_of_coordinate_eq_zero₄ (hP : Pnt_Cut p) (T : Pre0 A) (Dx δ : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1)
    (h0 : δ T.x = 0) (z : T.KK) : δ z = 0 := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, -⟩ := (hP X A T).1 ⊤ isOpen_univ
  have h2 := ((hP X A T).2 n G io hs hx).2
  obtain ⟨L', x1, F', hL', D', hLL, hB, hD', -⟩ := (h2 L x0 F hL D hxL hD).2.1 {z}
  obtain ⟨⟨k, hk⟩, -, -, hch⟩ := h2 L' x1 F' hL' D' (hLL hxL) hD'
  have hz := hB z (Finset.mem_singleton_self z)
  have e := (hch Dx h1 z hz k).symm.trans (hch (Dx + δ) (by simp [h1, h0]) z hz k)
  simpa using io.injective (mul_right_cancel₀ hk e)

theorem derivation_act_coordinate_ne_zero₅ (hP : Pnt_Cut p) (T : Pre0 A) (Dx : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1) (e : T.E) :
    Dx (T.act e T.x) ≠ 0 := by
  let φ : T.KK ≃+* T.KK := T.act e
  have hφ : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK ((omS (e : GaloisSemidirectProduct A)).symm s)) = algebraMap (Qb p) T.KK s :=
    fun s => (T.semi e _).trans (congrArg _ ((omS (e : GaloisSemidirectProduct A)).apply_symm_apply s))
  let l : T.KK →ₗ[Qb p] T.KK :=
    { toFun := fun z => φ (Dx (φ.symm z))
      map_add' := fun a b => by simp
      map_smul' := fun s z => by
        rw [Algebra.smul_def, map_mul, ← hφ s, φ.symm_apply_apply, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hφ, RingHom.id_apply, Algebra.smul_def] }
  let D' : Derivation (Qb p) T.KK T.KK := Derivation.mk' l fun a b => by simp [l]
  have h2 : D' (φ T.x) = 1 := by simp [D', l, h1]
  have h3 := derivation_eq_zero_of_coordinate_eq_zero₄ hP T Dx (D' - D' T.x • Dx) h1 (by simp [h1]) (φ T.x)
  intro h
  have h4 : Dx (φ T.x) = 0 := h
  simp [h2, h4] at h3

theorem semidirectConj_symm_mem_geometricPart_iff (T : Pre0 A) (e : T.E) (d : X.F) : (omK A e).symm d ∈ T.D ↔ d ∈ T.D := by
  show SemidirectProduct.inl _ ∈ T.E ↔ SemidirectProduct.inl d ∈ T.E
  rw [← inv_conj_inl_eq_inl_semidirectConj_symm, T.E.mul_mem_cancel_right e.2, T.E.mul_mem_cancel_left (T.E.inv_mem e.2)]

theorem towerAction_act_comm (T : Pre0 A) (e : T.E) (d : X.F) (z : T.KK) :
    T.a d (T.act e z) = T.act e (T.a ((omK A e).symm d) z) := by
  by_cases h : SemidirectProduct.inl d ∈ T.E
  · have h' : SemidirectProduct.inl ((omK A e).symm d) ∈ T.E := (semidirectConj_symm_mem_geometricPart_iff T e d).2 h
    rw [towerAction_eq_act_of_inl_mem₄ h, towerAction_eq_act_of_inl_mem₄ h', ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← inv_conj_inl_eq_inl_semidirectConj_symm]; group
  · rw [towerAction_eq_self_of_inl_not_mem h, towerAction_eq_self_of_inl_not_mem fun h' => h ((semidirectConj_symm_mem_geometricPart_iff T e d).1 h')]

theorem om_logFormPullbackAt_E (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (T : Pre0 A) (e : T.E) {V V' : Subgroup X.F}
    (hV : ∀ v ∈ V', (omK A e).symm v ∈ V) {h m : ℕ} {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]}
    {a : Fin m → ℂ_[p]} {g : Fin m → T.KK} (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) :
    LogFormPullbackAt p (T.act e T.x) T.a (T.D ⊓ V' : Subgroup X.F) (fun i => chi p (omS (e : GaloisSemidirectProduct A)) * omS (e : GaloisSemidirectProduct A) • c i)
      (fun d => P ((omK A e).symm d)) (fun i => omS (e : GaloisSemidirectProduct A) • a i) fun i => T.act e (g i) :=
  logFormPullbackAt_semilinear_transport hE hN (omS (e : GaloisSemidirectProduct A)) (T.act e) (T.semi e) T.x T.a T.a (T.D ⊓ V : Subgroup X.F)
    (T.D ⊓ V' : Subgroup X.F) (omK A e).symm
    (fun d hd => ⟨(semidirectConj_symm_mem_geometricPart_iff T e d).2 hd.1, hV d hd.2⟩) (towerAction_act_comm T e) c P a g H

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem logFormPullbackAt_iff_dualCoordinates₄ (hH : EtaExistsUnique p) (T : Pre0 A) {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F}
    {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinates V b P0) {m0 : ℕ} {c0 : Fin R → ℂ_[p]} {a0 : Fin m0 → ℂ_[p]}
    {g0 : Fin m0 → T.KK} (h0 : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c0 P0 a0 g0) {w : X.F → ℂ_[p]} {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} (hP : ∀ i, IsHom p V fun v => P v i)
    (hw : ∀ v ∈ V, w v = form c (P v)) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) :
    LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g := by
  rw [show (fun j => w (b j)) = fun j => form c (P (b j)) from funext fun j => hw _ (hb.1 j)]
  exact logFormPullbackAt_matrix_iff hH (fun j => P (b j)) (fun v hv i => isHom_eq_sum_dualCoordinates₂ hb _ (hP i) v hv.2) h0 c a g

theorem exists_open_lift_fixing_coordinate_and_forms₂ (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {m : ℕ} (g : Fin m → T.KK)
    (U0 : Subgroup (padicAbsGaloisGroup p)) (hU0 : IsOpen (U0 : Set (padicAbsGaloisGroup p))) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : T.E, omS (e : GaloisSemidirectProduct A) = σ ∧ σ ∈ U0 ∧
      (e : GaloisSemidirectProduct A).left ∈ V ∧ T.act e T.x = T.x ∧ ∀ i, T.act e (g i) = g i := by
  choose N U hN hU hz using T.cont
  obtain ⟨U1, hU1, h1⟩ := T.img (V ⊓ N T.x ⊓ ⨅ i, N (g i)) (by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hV.inter (hN _)).inter (isOpen_iInter_of_finite fun i => hN _))
  refine ⟨U1 ⊓ U0 ⊓ U T.x ⊓ ⨅ i, U (g i), ?_, fun σ hσ => ?_⟩
  · simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((hU1.inter hU0).inter (hU _)).inter (isOpen_iInter_of_finite fun i => hU _)
  · obtain ⟨e, he1, rfl⟩ := h1 σ hσ.1.1.1
    exact ⟨e, rfl, hσ.1.1.2, he1.1.1, hz _ e he1.1.2 hσ.1.2, fun i =>
      hz _ e (Subgroup.mem_iInf.1 he1.2 i) (Subgroup.mem_iInf.1 hσ.2 i)⟩

theorem logFormPullbackAt_coeff_mem_range_algebraMap₅ (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut p) (T : Pre0 A)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (hb : IsDualCoordinates V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) {m : ℕ} {a : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g)
    (i : Fin m) : ∃ s : Qb p, algebraMap (Qb p) ℂ_[p] s = a i := by
  obtain ⟨hc, ha, U0, hU0, h0⟩ := hw
  obtain ⟨U, hU, h1⟩ := exists_open_lift_fixing_coordinate_and_forms₂ T hV g U0 hU0
  refine exists_algebraMap_eq_of_fixed_by_open U hU _ fun σ hσ => ?_
  obtain ⟨e, rfl, h2, h3, h4, h5⟩ := h1 σ hσ
  have hκ : ∀ v ∈ V, (omK A e).symm v ∈ V := fun v hv => by
    rw [semidirectConj_symm_apply]
    exact (h0 (e : GaloisSemidirectProduct A).right⁻¹ (U0.inv_mem h2) _ (V.mul_mem (V.mul_mem (V.inv_mem h3) hv) h3)).1
  have H1 := om_logFormPullbackAt_E hE hN T e hκ H
  simp only [h4, h5] at H1
  have H2 := (logFormPullbackAt_iff_dualCoordinates₄ hH T hb H (w := w) (fun j => isHom_comp_semidirectConj_symm (e : GaloisSemidirectProduct A) V V hκ _ (hb.2.1 j)) (fun v hv => by
    obtain ⟨k1, k2⟩ := h0 (e : GaloisSemidirectProduct A).right h2 _ (hκ v hv)
    rw [form_chi_mul_smul, ← hb.2.2 w hc ha _ (hκ v hv), ← k2, ← additive_hom_conj_eq₃ V w ha _ _ h3 k1, ← semidirectConj_apply,
      MulEquiv.apply_symm_apply]) _ _).1 H1
  exact congrFun (logFormPullbackAt_unique_coeff₂ hP T hV hg H2 H) i

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {k R K : Type} [Field k] [Field R] [Field K] [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
  (M : IntermediateField R K) {m : ℕ}
end
variable {X : Base p} {A : Arith X}
theorem exists_differential_with_residues (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut p) (hDe : LogFormBasisStatement p) (T : RamifiedPretower A)
    {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F)) {R : ℕ}
    {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinates V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) :
    ∃ g0 : T.M V, LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![(g0 : T.KK)] ∧
      ∀ (y : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = y.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ y g0 ∧ algebraMap (Qb p) ℂ_[p] (placeResidue y g0) = w ν := by
  obtain ⟨m, g, hg, ho, -, -, hl⟩ := hDe X A T V hV
  choose a ha hr using fun j => hl _ (hb.2.1 j)
  have H := logFormPullbackAt_sum hH ha fun j => w (b j)
  have hg' : LinearIndependent (Qb p) fun i => (g i : T.KK) := linearIndependent_coe_intermediate (T.M V) g hg
  choose β hβ using logFormPullbackAt_coeff_mem_range_algebraMap₅ hH hE hN hP T.toPre0 hV hb hw hg' H
  rw [← funext hβ] at H
  refine ⟨∑ i, β i • g i, ?_, fun y O ν h1 h2 => ⟨neg_one_le_ordw_sum_smul y β g fun i => ho i y, ?_⟩⟩
  · have e : ((∑ i, β i • g i : T.M V) : T.KK) = ∑ i, β i • (g i : T.KK) := coe_sum_smul_intermediate (T.M V) β g
    rw [e]
    exact logFormPullbackAt_single_sum_smul H
  · have hν : ν ∈ V := ((h2.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).1
    have h3 : ∀ j, GaussFieldAbelConverse.zc p (P0 ν j) = ∑ i, a j i * algebraMap (Qb p) ℂ_[p] (placeResidue y (g i)) :=
      fun j => (hr j y O ν h1 h2).symm
    rw [resF_sum_smul, hb.2.2 w hw.1 hw.2.1 ν hν, form]
    simp only [map_sum, map_mul, hβ, h3, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem mem_weightOneChar_of_le {V V' : Subgroup X.F} (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SplitWeightOneHoms A V) : w ∈ SplitWeightOneHoms A V' := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨S, S', hS, -, h1, h2, h3⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : A.G1)))
    (V'.isClosed_of_isOpen hV').isCompact (hV'.preimage A.cont) (by
      rintro ⟨u, v⟩ ⟨rfl, hv⟩
      simpa using hv)
  obtain ⟨W, hW, hW1⟩ := om_openSubgroupNhds A S hS (h1 rfl)
  exact ⟨hc.mono hle, fun v hv v' hv' => ha v (hle hv) v' (hle hv'), U ⊓ W, hU.inter hW, fun u hu v hv =>
    ⟨h3 (Set.mk_mem_prod (hW1 u hu.2) (h2 hv)), (h u hu.1 v (hle hv)).2⟩⟩

theorem add_smul_mem_weightOneChar {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) (hw' : w' ∈ SplitWeightOneHoms A V) (s : Qb p) :
    (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SplitWeightOneHoms A V := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨hc', ha', U', hU', h'⟩ := hw'
  refine ⟨hc.add (continuousOn_const.mul hc'), fun v hv v' hv' => by
      beta_reduce; rw [ha v hv v' hv', ha' v hv v' hv']; ring,
    U ⊓ U' ⊓ MulAction.stabilizer (padicAbsGaloisGroup p) s, (hU.inter hU').inter (stabilizer_isOpen_of_isIntegral s),
    fun u hu v hv => ⟨(h u hu.1.1 v hv).1, ?_⟩⟩
  have hs : (u : padicAbsGaloisGroup p) s = s := hu.2
  beta_reduce
  rw [(h u hu.1.1 v hv).2, (h' u hu.1.2 v hv).2, absGalois_smul_add, absGalois_smul_mul, ← algebraMap_galois_apply_eq_smul, hs]
  ring

theorem differentialOfCharacter_of (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hG : GaloisTheoryStatement p)
    (hP : Pnt_Cut p) (hDe : LogFormBasisStatement p) : DifferentialOfCharacter p := by
  intro X A T V _ hV
  obtain ⟨R, b, P0, hb⟩ := exists_isDualCoordinates₆ X V hV
  have key : ∀ w ∈ SplitWeightOneHoms A V, ∀ g, T.IsSplitFormOfHom V w g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![g] := fun w hw g => by
    obtain ⟨g0, h0, -⟩ := exists_differential_with_residues hH hE hN hP hDe T hV hb hw
    exact ⟨fun ⟨h, c, P, h1, h2, h3⟩ => (logFormPullbackAt_iff_dualCoordinates₄ hH T.toPre0 hb h0 h1 h2 _ _).1 h3,
      fun H => ⟨R, _, P0, hb.2.1, hb.2.2 w hw.1 hw.2.1, H⟩⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨g0, h0, hr⟩ := exists_differential_with_residues hH hE hN hP hDe T hV hb hw
    have huni : ∀ g, T.IsSplitFormOfHom V w g → g = g0 := fun g hg => logFormPullbackAt_unique_form₂ hP T.toPre0 hV ((key w hw g).1 hg) h0
    refine ⟨⟨g0, (key w hw _).2 h0, huni⟩, fun g hg => ⟨fun h c P h1 h2 => ?_, ⟨g0, (huni g hg).symm,
      fun y O ν h1 h2 => ?_⟩, fun V' hV' hle => ⟨mem_weightOneChar_of_le hV' hle hw, ?_⟩,
      fun w' hw' g' hg' s => ⟨add_smul_mem_weightOneChar hw hw' s, ?_⟩, fun e V' w' Dx hDx hrel => ?_⟩⟩
    · exact (logFormPullbackAt_iff_dualCoordinates₄ hH T.toPre0 hb h0 h1 h2 _ _).2 ((key w hw g).1 hg)
    · obtain ⟨k1, k2⟩ := hr y O ν h1 h2
      exact ⟨Or.inr ⟨k1, fun h => ordw_nonneg_of_resF_eq_zero y g0 k1
        ((algebraMap (Qb p) ℂ_[p]).injective (by rw [k2, h, map_zero]))⟩, k2⟩
    · obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      exact ⟨h, c, P, fun i => ⟨(h1 i).1.mono hle, fun x hx y hy => (h1 i).2 x (hle hx) y (hle hy)⟩,
        fun v hv => h2 v (hle hv), logFormPullbackAt_mono (SetLike.coe_subset_coe.2 (inf_le_inf_left _ hle)) h3⟩
    · exact (key _ (add_smul_mem_weightOneChar hw hw' s) _).2 (logFormPullbackAt_add_mul s ((key w hw g).1 hg) ((key w' hw' g').1 hg'))
    · have hr : ConjugateCharacterRel A e V V' w w' := fun v => hrel v (omK A e v) (conj_inl_eq_inl_semidirectConj A e v).symm
      have hV' : ∀ v' ∈ V', (omK A e).symm v' ∈ V := fun v' hv' =>
        (hr _).1.1 (by rwa [MulEquiv.apply_symm_apply])
      obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      have H := om_logFormPullbackAt_cxT hP T.toPre0 _ Dx hDx (derivation_act_coordinate_ne_zero₅ hP T.toPre0 Dx hDx e) _ _ _ _ _
        (om_logFormPullbackAt_E hE hN T.toPre0 e hV' h3)
      rw [absGalois_smul_vec_one, show (fun i => T.act e ((![g] : Fin 1 → T.KK) i) * Dx (T.act e T.x)) =
        ![T.act e g * Dx (T.act e T.x)] from funext fun i => by fin_cases i; rfl] at H
      refine ⟨mem_weightOneChar_of_conjugateCharacterRel A e V V' w w' hr hV hw, h, _, _, fun i => isHom_comp_semidirectConj_symm (e : GaloisSemidirectProduct A) V V' hV' _ (h1 i),
        fun v' hv' => ?_, H⟩
      rw [form_chi_mul_smul, ← h2 _ (hV' v' hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · have := (hG X A T.toPre0 V hV).2.1
    have := isScalarTower_intermediate (k := Qb p) (T.M V)
    obtain ⟨D, hD⟩ := exists_derivation_extension_of_isSeparable (K := T.KK) (dx (Qb p) (T.M V))
    refine ⟨D, ?_, hD⟩
    have h1 := hD (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
    rw [extendsRatFuncDeriv_dx, ← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, Polynomial.derivative_X, map_one, map_one,
      map_one, RatFunc.algebraMap_X] at h1
    exact h1

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem conjRamifiedPretower_tower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {X : Base p} {A : Arith X} (T : RamifiedPretower A) (f : GaloisSemidirectProduct A)
    (hT : T.Tower) : (conjRamifiedPretower T f).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X.F := V.comap (omK A f).symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], ConjugateCharacterRel A f V V' w fun v' => chi p (omS f) * omS f • w ((omK A f).symm v') :=
    fun w v => ⟨by
      show (omK A f).symm (omK A f v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p (omS f) * omS f • w ((omK A f).symm (omK A f v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', isOpen_of_conjugateCharacterRel₈ A f V V' 0 _ (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (conjRamifiedPretower T f).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, (mem_weightOneChar_iff_of_conjugateCharacterRel A f V V' w _ (hr w) hV).2 hw, conjRamifiedPretower_isDifferentialOf T f hE hN V V' w _ (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · left
    refine ⟨omS f s, ?_⟩
    show algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s)) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · right
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem conjRamifiedPretower_op {X : Base p} {A : Arith X} (T : RamifiedPretower A) (f : GaloisSemidirectProduct A) (hT : T.HasOpenTowerGroup) : (conjRamifiedPretower T f).HasOpenTowerGroup := by
  have e : ((conjRamifiedPretower T f).D : Set X.F) = (omK A f).symm ⁻¹' (T.D : Set X.F) := Set.ext fun d => mem_conjBarePretower_geometricPart_iff T f d
  show IsOpen ((conjRamifiedPretower T f).D : Set X.F)
  rw [e]
  exact IsOpen.preimage (continuous_semidirectConj_symm A f) hT

theorem conj_main (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) : ConjugationStatement p := by
  intro X A T f
  refine ⟨conjRamifiedPretower T f, (RingEquiv.refl T.KK : T.KK ≃+* (conjRamifiedPretower T f).KK), fun s => ?_, (conjRamifiedPretower_coordinate T f).symm,
    fun e => ?_, fun e e' he z => ?_, fun V V' w w' hV hrel => ?_, conjRamifiedPretower_tower hE hN T f, conjRamifiedPretower_op T f⟩
  · show _ = algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s))
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl
  · show f * e * f⁻¹ ∈ omE T.toPre0 f ↔ _
    rw [mem_conjSubgroup_iff₁₁, show f⁻¹ * (f * e * f⁻¹) * f = e by group]
  · have h1 := conjSubgroupEquiv_symm T.toPre0 f e'
    have h2 : f⁻¹ * (e' : GaloisSemidirectProduct A) * f = e := by rw [he]; group
    have k : (conjSubgroupEquiv T.toPre0 f).symm e' = e := Subtype.ext (h1.trans h2)
    exact congrArg (fun x => T.act x z) k
  · have hr : ConjugateCharacterRel A f V V' w w' := fun v => hrel v (omK A f v) (conj_inl_eq_inl_semidirectConj A f v).symm
    exact ⟨isOpen_of_conjugateCharacterRel₈ A f V V' w w' hr hV, mem_weightOneChar_iff_of_conjugateCharacterRel A f V V' w w' hr hV,
      fun g => ⟨isDifferentialOf_of_conjRamifiedPretower T f hE hN V V' w w' hr g, conjRamifiedPretower_isDifferentialOf T f hE hN V V' w w' hr g⟩⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DualCoordinateForms
end

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₃ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem closedSurfaceTowers_De1 : LogFormBasisStatement p := BranchDivisor.logFormBasisStatement_of (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Pnt p)
theorem closedSurfaceTowers_Om1 : DifferentialOfCharacter p :=
  DualCoordinateForms.differentialOfCharacter_of (p := p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Pnt p) (closedSurfaceTowers_De1 p)
theorem closedSurfaceTowers_Conj1 : ConjugationStatement p := DualCoordinateForms.conj_main (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N
