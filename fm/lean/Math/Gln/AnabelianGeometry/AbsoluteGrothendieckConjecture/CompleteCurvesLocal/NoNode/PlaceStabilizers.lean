import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
export _root_.AbsoluteGrothendieck.CrossedProductTowers.DE (gaussFieldNormedSpace padicComplexResidue isSemilinearOverExtension derivation_map_eq_map_dx_mul norm_cast_sub_le_inv_pow_of_toZModPow_eq logDerivModFiniteDimAtPlaces_liesOverInfty logDerivModFiniteDimAtPlaces_invertedCoord_zero isCompatibleRootsOfUnity_eps₄ algebraMap_epsK_eq_eps zmod_eq_of_eps_pow_val_mul_eq)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.DE (exists_valuationSubring_comap_eq₁₆ tendsto_semilinearOverExtension_sum_smul_both norm_algebraMap_padicComplex_eq tendsto_inv_prime_pow_zero₂ isSemilinearOverExtension_padicComplexResidue compatible_roots_pow_prime_pow_eq exists_norm_logDeriv_sub_le_mul_of_norm_ord_le not_liesOverInfty_of_placeInInvertedCoord)
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodeKummerOrder
export _root_.AbsoluteGrothendieck.CrossedProductTowers.KU (algClosureRootOfUnity_pow_val_add congruentToConstant_zpow)
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodeKummerOrder
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (ratFuncCoeffAutomorphism ratFuncCoeffAutomorphism_C ratFuncCoeffAutomorphism_X algebraMap_galois_apply_eq_smul exists_algebraMap_eq_of_fixed_by_open chi_inv_mul_mul_conj coe_sum_smul_intermediate logFormPullbackAt_add_mul logFormPullbackAt_single_sum_smul logFormPullbackAt_coordinate_change)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (logFormPullbackAt_matrix_iff logFormPullbackAt_mono logFormPullbackAt_sum logFormPullbackAt_semilinear_transport logFormPullbackAt_single_transport exists_derivation_extension_of_isSeparable form_chi_mul_smul linearIndependent_coe_intermediate om_openSubgroupNhds ordw_nonneg_of_resF_eq_zero)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (neg_one_le_ordw_sum_smul resF_sum_smul absGalois_smul_add absGalois_smul_chi absGalois_smul_mul absGalois_smul_smul isScalarTower_intermediate chi_inv_mul_inv_smul_chi_mul_smul absGalois_smul_vec_one continuous_zc_weightOneForms)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.OM (zc_injective_weightOneForms)
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.E3
export _root_.AbsoluteGrothendieck.CrossedProductTowers.E3 (e3_chi_mul e3_chi_one e3_coord e3_fixed_tr e3_gl homogenizeRatios homogenizeRatios_eval homogenizeRatios_hom e3_pow_mem ratFunc_ringHom_ext_const_X)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.E3 (e3_smul_chi e3_smul_mul galois_smul_mul_padicComplex e3_smul_one)
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.E3
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.ClosedSurfaceGroupTowers
export _root_.AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives (om)
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.ClosedSurfaceGroupTowers

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem exists_place_over_fixedField_place (T : FinitelyRamifiedPretower A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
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

theorem deckAction_eq_act_inl_of_mem {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = T.act ⟨SemidirectProduct.inl d, hd⟩ z := dif_pos hd

theorem deckAction_mul_of_mem {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : d * d' ∈ T.D := T.D.mul_mem hd hd'
  rw [deckAction_eq_act_inl_of_mem h, deckAction_eq_act_inl_of_mem hd, deckAction_eq_act_inl_of_mem hd']
  have : (⟨SemidirectProduct.inl (d * d'), h⟩ : T.E) = ⟨SemidirectProduct.inl d, hd⟩ * ⟨SemidirectProduct.inl d', hd'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]
  rfl

theorem deckAction_one_eq_self (T : Pre0 A) (z : T.KK) : T.a 1 z = z := by
  have h : (1 : X.F) ∈ T.D := T.D.one_mem
  rw [deckAction_eq_act_inl_of_mem h]
  have : (⟨SemidirectProduct.inl 1, h⟩ : T.E) = 1 := Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]
  rfl

theorem deckAction_inv_deckAction {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d⁻¹ (T.a d z) = z := by
  rw [← deckAction_mul_of_mem (T.D.inv_mem hd) hd, inv_mul_cancel, deckAction_one_eq_self]

theorem deckAction_deckAction_inv {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← deckAction_mul_of_mem hd (T.D.inv_mem hd), mul_inv_cancel, deckAction_one_eq_self]

theorem eq_of_deckAction_eq {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) :
    d = d' := by
  have h1 : T.act ⟨SemidirectProduct.inl d, hd⟩ = T.act ⟨SemidirectProduct.inl d', hd'⟩ := by
    ext z; rw [← deckAction_eq_act_inl_of_mem hd, ← deckAction_eq_act_inl_of_mem hd']; exact h z
  have h2 := congrArg Subtype.val (T.faith h1)
  exact SemidirectProduct.inl_injective h2

theorem deckAction_eq_self_of_mem_fixedField {T : Pre0 A} {V : Subgroup X.F} {d : X.F} (hd : d ∈ T.D ⊓ V) (z : T.KK) (hz : z ∈ T.M V) :
    T.a d z = z := hz d hd

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
def placeStabilizerTrivial (T : Pre0 A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) : Prop := ∀ d, d ∈ V → T.MapsTowerPlaceTo d O O → d = 1

theorem procyclic_one_eq_singleton : (Cyc (1 : X.F) : Set X.F) = {1} := by
  unfold Cyc
  rw [Subgroup.topologicalClosure_coe]
  have : ((Subgroup.zpowers (1 : X.F)) : Set X.F) = {1} := by
    rw [Subgroup.zpowers_one_eq_bot]; rfl
  rw [this, closure_singleton]

theorem generator_eq_one_iff_placeStabilizerTrivial {T : Pre0 A} {V : Subgroup X.F} {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν = 1 ↔ placeStabilizerTrivial T V O := by
  constructor
  · rintro rfl d hd hM
    have := (h.1 d).2 ⟨hd, hM⟩
    have h2 : d ∈ (Cyc (1 : X.F) : Set X.F) := this
    rw [procyclic_one_eq_singleton] at h2
    exact h2
  · intro hS
    have hν : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
    obtain ⟨h1, h2⟩ := (h.1 ν).1 hν
    exact hS ν h1 h2

theorem placeStabilizerTrivial_of_moves {T : Pre0 A} {V : Subgroup X.F} {O O' : Place (Qb p) T.KK} {d0 : X.F} (hd0 : d0 ∈ V)
    (hM : T.MapsTowerPlaceTo d0 O O') (hS : placeStabilizerTrivial T V O) : placeStabilizerTrivial T V O' := by
  intro d hd hMd
  have hD0 : d0 ∈ T.D := hM.1
  have hD : d ∈ T.D := hMd.1
  have hD0i : d0⁻¹ ∈ T.D := T.D.inv_mem hD0
  have he : d0⁻¹ * d * d0 = 1 := by
    refine hS _ (V.mul_mem (V.mul_mem (V.inv_mem hd0) hd) hd0) ⟨T.D.mul_mem (T.D.mul_mem hD0i hD) hD0, fun z => ?_⟩
    rw [deckAction_mul_of_mem (T.D.mul_mem hD0i hD) hD0, deckAction_mul_of_mem hD0i hD]
    have k1 := hM.2 z
    have k2 := hMd.2 (T.a d0 z)
    have k3 := hM.2 (T.a d0⁻¹ (T.a d (T.a d0 z)))
    rw [deckAction_deckAction_inv hD0] at k3
    rw [k1, k2, k3]
  have : d = d0 * (d0⁻¹ * d * d0) * d0⁻¹ := by group
  rw [this, he]; group

theorem exists_moves_of_comap_eq (hGal : GaloisTheoryStatement p) {T : Pre0 A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O O' : Place (Qb p) T.KK} (h : O.1.comap (algebraMap (T.M V) T.KK) = O'.1.comap (algebraMap (T.M V) T.KK)) :
    ∃ d ∈ V, T.MapsTowerPlaceTo d O O' := by
  refine ((hGal X A T V hV).2.2.2.2.2.2.1 O O').1 fun z hz => ?_
  have := congrArg (fun S : ValuationSubring (T.M V) => (⟨z, hz⟩ : T.M V) ∈ S) h
  simpa using this

def deB (T : Pre0 A) (V : Subgroup X.F) : Set (Place (Qb p) (T.M V)) :=
  {b | ∃ (O : Place (Qb p) T.KK) (ν : X.F), O.1.comap (algebraMap (T.M V) T.KK) = b.1 ∧ T.Gen V O ν ∧ ν ≠ 1}

theorem generator_ne_one_of_mem_branchSet (hGal : GaloisTheoryStatement p) {T : Pre0 A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {b : Place (Qb p) (T.M V)} (hb : b ∈ deB T V) {O : Place (Qb p) T.KK} {ν : X.F}
    (hO : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (hν : T.Gen V O ν) : ν ≠ 1 := by
  obtain ⟨O', ν', hO', hν', hne⟩ := hb
  intro h1
  have hS := (generator_eq_one_iff_placeStabilizerTrivial hν).1 h1
  obtain ⟨d, hd, hM⟩ := exists_moves_of_comap_eq hGal hV (hO.trans hO'.symm)
  exact hne ((generator_eq_one_iff_placeStabilizerTrivial hν').2 (placeStabilizerTrivial_of_moves hd hM hS))

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem exists_finset_coset_representatives_deck (T : Pre0 A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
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

theorem branchSet_finite_of_isOpen (T : FinitelyRamifiedPretower A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    (deB T.toPre0 V).Finite := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  obtain ⟨R, hR1, hR2⟩ := exists_finset_coset_representatives_deck T.toPre0 V hV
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
    (fun z => by rw [← deckAction_eq_act_inl_of_mem hD]; exact hM.2 z)
  have he : (e : ArithSemidirectProduct A) = SemidirectProduct.inl (e : ArithSemidirectProduct A).left := by
    refine SemidirectProduct.ext rfl ?_
    rw [he1]; rfl
  set d := (e : ArithSemidirectProduct A).left
  have hdD : d ∈ T.D := by
    show SemidirectProduct.inl d ∈ T.E
    rw [← he]; exact e.2
  have hact : ∀ z, T.act e z = T.a d z := by
    intro z; rw [deckAction_eq_act_inl_of_mem hdD]; congr 2; exact Subtype.ext he
  obtain ⟨r, hr, hrV⟩ := hR2 d hdD
  have hrD := hR1 r hr
  refine Set.mem_biUnion (x := (r, O0)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hr, hO0⟩)) ?_
  intro z
  have hvD : d * r⁻¹ ∈ T.D := T.D.mul_mem hdD (T.D.inv_mem hrD)
  have h1 : T.a (d * r⁻¹)⁻¹ (z : T.KK) = z := deckAction_eq_self_of_mem_fixedField ⟨T.D.inv_mem hvD, V.inv_mem hrV⟩ _ z.2
  have h2 : (d⁻¹ : X.F) = r⁻¹ * (d * r⁻¹)⁻¹ := by group
  have h3 : T.a d⁻¹ (z : T.KK) = T.a r⁻¹ (z : T.KK) := by
    rw [h2, deckAction_mul_of_mem (T.D.inv_mem hrD) (T.D.inv_mem hvD), h1]
  have h4 := he2 (T.a d⁻¹ (z : T.KK))
  rw [hact, deckAction_deckAction_inv hdD] at h4
  rw [← h3, h4, ← hO]
  rfl

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
def negBranchDivisor₂ (T : FinitelyRamifiedPretower A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V) :=
  ∑ b ∈ (branchSet_finite_of_isOpen T V hV).toFinset, Finsupp.single b (-1)

open Classical in
theorem negBranchDivisor_apply_eq_ite (T : FinitelyRamifiedPretower A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (b : Place (Qb p) (T.M V)) :
    negBranchDivisor₂ T V hV b = if b ∈ deB T.toPre0 V then -1 else 0 := by
  unfold negBranchDivisor₂
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (branchSet_finite_of_isOpen T V hV).toFinset b (fun _ => (-1 : ℤ))]
  simp

theorem logPole_iff_mem_negBranchDivisor_space (hGal : GaloisTheoryStatement p) (T : FinitelyRamifiedPretower A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (z : T.M V) :
    (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) ↔ z ∈ FunctionFieldAdelesRiemannRoch.WW (negBranchDivisor₂ T V hV) := by
  classical
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    refine Or.inr fun b => ?_
    obtain ⟨O, hO⟩ := exists_place_over_fixedField_place T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    rw [negBranchDivisor_apply_eq_ite]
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
    rw [negBranchDivisor_apply_eq_ite] at h1
    by_cases hb : b ∈ deB T.toPre0 V
    · rw [if_pos hb] at h1
      exact ⟨h1, fun h1' => absurd h1' (generator_ne_one_of_mem_branchSet hGal hV hb hO hν)⟩
    · rw [if_neg hb] at h1
      exact ⟨by omega, fun _ => h1⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_basis_logPole_forms (hGal : GaloisTheoryStatement p) (T : FinitelyRamifiedPretower A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) :
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧ ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z) := by
  set D := negBranchDivisor₂ T V hV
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
    rw [hspan, logPole_iff_mem_negBranchDivisor_space hGal T V hV z, ← hset]
    rfl

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
variable (α : k)
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] (α : k)
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] (α : k)
end
variable {k : Type} [NormedField k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [Algebra k F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open Filter Topology
noncomputable section
variable {k L M : Type} [Field k] [NontriviallyNormedField L] [CompleteSpace L] [Algebra k L]
  [AddCommGroup M] [Module k M]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Polynomial
variable {k : Type} [Field k] [CharZero k] {M : Type} [Field M] [Algebra (RatFunc k) M] [Algebra k M]
  [IsScalarTower k (RatFunc k) M] [FiniteDimensional (RatFunc k) M] {C : Type} [Field C]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem point_hom_and_tendsto_logDeriv (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hPnt : Pnt_Cut p) (T : Pre0 A)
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
      rw [(hj σ).2, deckAction_eq_self_of_mem_fixedField (hj σ).1 _ z.2, sub_self, norm_zero]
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
        refine eq_of_deckAction_eq (hj _).1.1 (T.D.mul_mem (hj _).1.1 (hj _).1.1) fun z => io.injective ?_
        rw [← (hj _).2, deckAction_mul_of_mem (hj _).1.1 (hj _).1.1, ← (hj σ).2, ← (hj τ).2]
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
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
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
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
set_option maxHeartbeats 800000 in
theorem exists_logFormPullbackAt_of_isHom₂ (hHy : EtaExistsUnique p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hFld : EtaBoundByIndex p) (apply_eq_root_pow_mul : kummerFunctionsExist p)
    (hOrd : kummerFunctionOrder p) (hGal : GaloisTheoryStatement p)
    (hPnt : Pnt_Cut p) (T : FinitelyRamifiedPretower A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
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
  let S := (branchSet_finite_of_isOpen T V hV).toFinset
  have hS : ∀ b, b ∈ S ↔ b ∈ deB T.toPre0 V := fun b => Set.Finite.mem_toFinset _
  have hoff : ∀ j, ∀ Q ∉ S, ‖(FunctionFieldAdelesRiemannRoch.ord Q (f j) : Qb p)‖ ≤ ((p : ℝ)⁻¹) ^ j := by
    intro j Q hQ
    obtain ⟨O, hO⟩ := exists_place_over_fixedField_place T V Q
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    obtain rfl : ν = 1 := by_contra fun h => hQ ((hS Q).2 ⟨O, ν, hO, hν, h⟩)
    have := norm_cast_sub_le_inv_pow_of_toZModPow_eq (ho j Q O 1 hO hν)
    rwa [hl1, map_zero, sub_zero, norm_algebraMap_padicComplex_eq] at this
  obtain ⟨W1, ξ1, f1, p1, r1, b1⟩ := logDerivModFiniteDimAtPlaces_liesOverInfty (k := Qb p) (F := T.M V) S
  obtain ⟨W2, ξ2, f2, p2, r2, b2⟩ := logDerivModFiniteDimAtPlaces_invertedCoord_zero (k := Qb p) (F := T.M V) S
  have hW : W1 ⊓ W2 ≤ Submodule.span (Qb p) (Set.range g) := by
    intro z hz
    refine (hgs z).2 fun b O ν hO hν => ?_
    have hb : ν = 1 → b ∉ S := fun h hb => generator_ne_one_of_mem_branchSet hGal hV ((hS b).1 hb) hO hν h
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
  have t0 := ((point_hom_and_tendsto_logDeriv hHy hFld hEta hPnt T.toPre0 V l hl f s hf n0 G0 io0 q0 L0 x0 F0 hL0 D0 hs0 hx0 hxL0 hD0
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
  · obtain ⟨h1, h2⟩ := point_hom_and_tendsto_logDeriv hHy hFld hEta hPnt T.toPre0 V l hl f s hf n G io q L x1 F hL D hs hx hxL hD hEv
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
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodeKummerOrder
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem kummerFunctionsExist_holds : kummerFunctionsExist p := by
  intro X A T V _ hV l hl j
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI := isGalois_tower_over_fixedField T V
  haveI := compactSpace_deck_inf T V hV
  haveI : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  let Φ := MulEquiv.ofBijective (deckToGalois T V) ⟨deckToGalois_injective T V, deckToGalois_surjective T V hV⟩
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
    convert (continuous_deckToGalois T V).isClosedMap _ h0.isClosed_compl using 1
    ext γ
    obtain ⟨d, rfl⟩ := Φ.surjective γ
    refine Iff.trans ?_ (deckToGalois_injective T V).mem_set_image.symm
    simp
  obtain ⟨s, hs0, hs⟩ := exists_galois_eigenvector _ h1 (fun c => algebraMap (Qb p) (T.M V) (algClosureRootOfUnity p j ^ c.toAdd.val))
    (fun c => (map_ne_zero _).2 (pow_ne_zero _ (epsK_ne_zero p j))) fun c d => by
      rw [toAdd_mul, algClosureRootOfUnity_pow_val_add, map_mul]
  have h2 : ∀ d ∈ T.D ⊓ V, T.a d s =
      algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s := fun d hd => by
    have := hs (Φ ⟨d, hd⟩)
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Φ.symm_apply_apply, ← IsScalarTower.algebraMap_apply,
      map_pow] at this
    exact (deckToGalois_apply T V ⟨d, hd⟩ s).symm.trans this
  refine ⟨⟨s ^ p ^ j, fun d hd => ?_⟩, s, fun h => pow_ne_zero _ hs0 (congrArg Subtype.val h), rfl, h2⟩
  rw [← deckRingEquiv_apply T hd.1, map_pow, deckRingEquiv_apply, h2 d hd, mul_pow, ← pow_mul, mul_comm _ (p ^ j), pow_mul, ← map_pow,
    (epsK_isPrimitiveRoot p j).pow_eq_one, map_one, one_pow, one_mul]

theorem kummerFunctionOrder_holds : kummerFunctionOrder p := by
  intro X A T V _ hV l _ j F s hF hs ha b O ν hb hν
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain rfl : placeBelowFixedField₂ T V O = b := Subtype.ext hb
  obtain ⟨t, ht, ht'⟩ := exists_uniformizer_placeBelow_parameter T V hV O
  have h0 := ord_spec (placeBelowFixedField₂ T V O) ht hF
  generalize ord (placeBelowFixedField₂ T V O) F = n at h0 ⊢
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
  have hst : stabilisesValuationRing O.1 (deckToGalois T V ν0) := fun z => by rw [deckToGalois_apply]; exact hν1.2.2 z
  obtain ⟨c, hc⟩ : ∃ c : Qb p, congruentToConstant O.1 (s / s1 ^ m) c := by
    obtain ⟨W, hW, h4⟩ := exists_open_mem_fixedField T (s / s1 ^ m)
    haveI := finiteDimensional_ratFunc_fixedField T hW
    obtain ⟨c, hc⟩ := exists_value_thm (placeBelowFixedField₂ T W O) (g := ⟨_, h4⟩) ((O.1.valuation_le_one_iff _).1 h3.le)
    refine ⟨c, ?_⟩
    have := (comap_valuation_lt_one_iff₆ (algebraMap (T.M W) T.KK) O.1 _).1 hc
    rwa [map_sub, ← IsScalarTower.algebraMap_apply] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    unfold congruentToConstant at hc
    rw [map_zero, sub_zero, h3] at hc
    exact lt_irrefl _ hc
  have h5 := acts_unit O.2.1 hst hc0 hc
  have h6 : actsByConstant O.1 (deckToGalois T V ν0) (s1 ^ m) (algClosureRootOfUnity p r ^ m) := by
    unfold actsByConstant
    rw [map_zpow₀, ← div_zpow, deckToGalois_apply]
    exact congruentToConstant_zpow O.2.1 (epsK_ne_zero p r) (hν.2 t s1 r ht' h2) m
  have h7 := actsByConstant_mul O.2.1 h5 h6
  unfold actsByConstant at h7
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ hs1), one_mul, deckToGalois_apply, ha ν ν0.2, mul_div_cancel_right₀ _ hs0,
    ← map_pow, ← compatible_roots_pow_pow p (algClosureRootOfUnity p) (epsK_succ_pow p) r i, ← zpow_natCast _ (p ^ i), ← zpow_mul, ← hm] at h7
  have h8 := eq_of_congruentToConstant_algebraMap O.2.1 h7
  rw [← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ (epsK_ne_zero p _)), ← zpow_sub₀ (epsK_ne_zero p _),
    (epsK_isPrimitiveRoot p _).zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub] at h8
  rw [map_intCast, h8, Int.cast_natCast, ZMod.natCast_zmod_val]

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodeKummerOrder
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem differentialOfPadicHom_of_galoisTheory (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatement p)
    (hPnt : Pnt_Cut p) : DifferentialOfPadicHom p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := exists_basis_logPole_forms hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    exists_logFormPullbackAt_of_isHom₂ hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodeKummerOrder.kummerFunctionsExist_holds p) (AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodeKummerOrder.kummerFunctionOrder_holds p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := exists_place_over_fixedField_place T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.NoNodePlaceStabilizers
end
