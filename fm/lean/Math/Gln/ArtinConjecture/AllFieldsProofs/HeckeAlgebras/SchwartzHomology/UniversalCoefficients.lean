import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.SaturatedBoundaries
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.CoefficientChange
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open scoped TensorProduct
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.InducedUniversalCoefficients
open ArtinAllFieldsProofs.P3_11 groupHomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] (J : Subgroup G) (σ : Representation O J V)
  {Γ : Type} [Group Γ] (ι : Γ →* G) (M : Type) [AddCommGroup M] [Module O M]
  (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G))

abbrev cm {A B : Rep O Γ} (φ : A ⟶ B) : inhomogeneousChains A ⟶ inhomogeneousChains B :=
  chainsMap (B := B) (MonoidHom.id Γ) φ

abbrev hm {A B : Rep O Γ} (φ : A ⟶ B) (n : ℕ) : groupHomology A n ⟶ groupHomology B n :=
  groupHomology.map (B := B) (MonoidHom.id Γ) φ n

open Classical in
def Φ (i : ℕ) : (inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι))).X i ⊗[O] M ≃ₗ[O]
    (inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))).X i :=
  TensorProduct.finsuppLeft O O (SchwartzLifting.A O J σ) M (Fin i → Γ) ≪≫ₗ Finsupp.mapRange.linearEquiv (Ψe M J σ hK hJ)

open Classical in
theorem Φ_tmul (i : ℕ) (y : (inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι))).X i) (m : M) :
    Φ J σ ι M hK hJ i (y ⊗ₜ m) = (cm (ψh J σ ι m)).f i y := by
  refine Eq.trans ?_ (congr($(chainsMap_id_f_hom_eq_mapRange i (ψh J σ ι m)) y)).symm
  refine Finsupp.ext fun j => ?_
  show Ψe M J σ hK hJ (TensorProduct.finsuppLeft O O (SchwartzLifting.A O J σ) M (Fin i → Γ) (y ⊗ₜ m) j) = _
  rw [TensorProduct.finsuppLeft_apply_tmul_apply, Ψe_tmul J σ ι]
  rfl

theorem Φ_d (i j : ℕ) (z : (inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι))).X i ⊗[O] M) :
    (inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))).d i j (Φ J σ ι M hK hJ i z) =
      Φ J σ ι M hK hJ j (((inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι))).d i j).hom.rTensor M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y m =>
    rw [LinearMap.rTensor_tmul, Φ_tmul, Φ_tmul]
    exact congr($((cm (ψh J σ ι m)).comm i j).hom y)

theorem Φ_f (x : MonoidAlgebra O G) (hx : ∀ F ∈ SchwartzLifting.A O J σ, ArithmeticGroupCohomology.transl (V ⊗[O] O) x F ∈ SchwartzLifting.A O J σ)
    (f : Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))
    (hf : ∀ F g, (f.hom F).1 g = ArithmeticGroupCohomology.transl (V ⊗[O] M) x F.1 g) (i : ℕ)
    (z : (inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι))).X i ⊗[O] M) :
    (cm f).f i (Φ J σ ι M hK hJ i z) =
      Φ J σ ι M hK hJ i (((cm (rightConvolution J σ ι x hx)).f i).hom.rTensor M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y m =>
    rw [LinearMap.rTensor_tmul, Φ_tmul, Φ_tmul]
    have h := congr(cm $(ψh_comm J σ ι x hx f hf m))
    rw [cm, cm, chainsMap_id_comp, chainsMap_id_comp] at h
    exact congr((($h).f i).hom y)

theorem main [IsDomain O] [IsPrincipalIdealRing O] [Module.Free O V] (q : O) (x : MonoidAlgebra O G)
    (hx : ∀ F ∈ SchwartzLifting.A O J σ, ArithmeticGroupCohomology.transl (V ⊗[O] O) x F ∈ SchwartzLifting.A O J σ) (n : ℕ)
    (hO : ∀ y, q • (hm (rightConvolution J σ ι x hx) n).hom y = 0)
    (hT : ∀ y : groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι)) (n - 1), (∃ r : O, r ≠ 0 ∧ r • y = 0) → q • y = 0)
    (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G))
    (f : Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))
    (hf : ∀ F g, (f.hom F).1 g = ArithmeticGroupCohomology.transl (V ⊗[O] M) x F.1 g) (y : groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) n) :
    (q * q) • (hm f n).hom y = 0 := by
  induction y using groupHomology_induction_on with
  | h c =>
  let CO := inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι))
  let CM := inhomogeneousChains (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))
  have tf : ∀ i (r : O) (w : CO.X i), r ≠ 0 → r • w = 0 → w = 0 := fun i r w hr h =>
    Finsupp.ext fun j => eq_zero_of_smul_eq_zero_sections J σ hK hJ r _ hr (DFunLike.congr_fun h j)
  obtain ⟨z, hz⟩ := (Φ J σ ι M hK hJ n).surjective (CM.iCycles n c)
  have hz0 : (CO.d n (n - 1)).hom.rTensor M z = 0 := by
    apply (Φ J σ ι M hK hJ (n - 1)).injective
    rw [map_zero, ← Φ_d, hz]
    exact congr($(CM.iCycles_d n (n - 1)).hom c)
  have h1 : ∀ ζ, (CO.d n (n - 1)).hom ζ = 0 →
      q • ((cm (rightConvolution J σ ι x hx)).f n).hom ζ ∈ LinearMap.range (CO.d (n + 1) n).hom := by
    intro ζ hζ
    have hn : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
    let e : CO.cycles n := CO.cyclesMk ζ _ hn hζ
    let e' := HomologicalComplex.cyclesMap (cm (rightConvolution J σ ι x hx)) n e
    have h0 : CO.homologyπ n (q • e') = 0 := by
      rw [map_smul]
      have := congr($(groupHomology.π_map (B := Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι)) (MonoidHom.id Γ) (rightConvolution J σ ι x hx) n).hom e)
      exact (congrArg (q • ·) this.symm).trans (hO _)
    obtain ⟨t, ht⟩ := (bdry_iff CO n _).1 h0
    refine ⟨t, ht.symm.trans ?_⟩
    rw [map_smul]
    congr 1
    refine (congr($(HomologicalComplex.cyclesMap_i (cm (rightConvolution J σ ι x hx)) n).hom e)).trans ?_
    show (cm (rightConvolution J σ ι x hx)).f n (CO.iCycles n e) = _
    exact congrArg _ (CO.i_cyclesMk ζ _ hn hζ)
  obtain ⟨t, ht⟩ := universal_coefficients_at_degree (CO.d (n + 1) n).hom (CO.d n (n - 1)).hom
    ((cm (rightConvolution J σ ι x hx)).f n).hom q h1
    (tors CO n q tf hT) M z hz0
  have := congr($(groupHomology.π_map (B := Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) (MonoidHom.id Γ) f n).hom c)
  refine (congrArg ((q * q) • ·) this).trans ?_
  show (q * q) • CM.homologyπ n (HomologicalComplex.cyclesMap (cm f) n c) = 0
  rw [← map_smul, bdry_iff]
  refine ⟨Φ J σ ι M hK hJ (n + 1) t, ?_⟩
  rw [map_smul, Φ_d, ht, map_smul, ← Φ_f J σ ι M hK hJ x hx f hf, hz]
  congr 1
  exact congr($(HomologicalComplex.cyclesMap_i (cm f) n).hom c)

end ArtinAllFieldsLemmas.InducedUniversalCoefficients

theorem ArtinAllFieldsProofs.P3_11.universalCoefficientsInduced_holds : ArtinAllFieldsProofs.P3_11.UniversalCoefficientsInduced := by
  intro G _ _ _ _ p O V _ _ _ _ _ _ _ J σ hK hJ x hx Γ _ ι n c hO hT M _ _ f hf y
  rw [mul_comm 2 c, pow_mul, pow_two]
  exact ArtinAllFieldsLemmas.InducedUniversalCoefficients.main J σ ι M _ x (hx O) n
    (hO (ArtinAllFieldsLemmas.InducedUniversalCoefficients.rightConvolution J σ ι x (hx O)) fun F g => ArtinAllFieldsLemmas.InducedUniversalCoefficients.rightConvolution_val J σ ι x (hx O) F g)
    hT hK hJ f hf y
