import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.Generators
import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.HeckeProductConvolution
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeMonomialRestriction
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.TraceMapHeckeCommute ArtinGalois.BlockPermutationLemmas



variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {n cc : ℕ}

section glob
variable [Fintype (AuxiliaryLevelPlace D n)]

theorem conv_eq (hcc : 1 ≤ cc) (hPC : HeckeProductConvolution) {c : Coef B} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)}
    (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (hϖ : ∀ w, RamanujanSelberg.Unif (LocalCorrespondence.lf w.1).v (ϖ w))
    (hq : ∀ w : AuxiliaryLevelPlace D n, ((LocalCorrespondence.lf w.1).q : Rb D c n 𝔞) = 1)
    (T : Finset (AuxiliaryLevelPlace D n → Equiv.Perm (Fin (2 * B.b + 1))))
    (hT1 : ∀ σ : AuxiliaryLevelPlace D n → Equiv.Perm (Fin (2 * B.b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * B.b + 1) (B.b + 1))
    (hT2 : ∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * B.b + 1) (B.b + 1)) → τ = τ')
    {f g : FiniteAdelicGL₁₁ D → Rb D c n 𝔞} (hf : InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f)
    (hbf : ArtinGaloisProofs.ConvolutionBiinvariantFunctions.BiI (LevelSubgroup D n cc) f) (hbg : ArtinGaloisProofs.ConvolutionBiinvariantFunctions.BiI (LevelSubgroup D n cc) g)
    (hff : ArtinGaloisProofs.ConvolutionBiinvariantFunctions.HasFiniteCosetSupport₂ (LevelSubgroup D n cc) f) (hfg : ArtinGaloisProofs.ConvolutionBiinvariantFunctions.HasFiniteCosetSupport₂ (LevelSubgroup D n cc) g) (x : MWt (AuxiliaryLevelPlace D n) B.b) :
    cosetConvolution₂ (LevelSubgroup D n cc) f g (iota ϖ x) = affineWeylConvolution T (fun y => f (iota ϖ y)) (fun y => g (iota ϖ y)) x := by
  let PJ : Subgroup (∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) :=
    Subgroup.pi Set.univ fun w => J1g (x := LocalCorrespondence.lf w.1) (n := 2 * B.b + 1) (B.b + 1)
  have hjP : ∀ j ∈ PJ, jP j ∈ LevelSubgroup D n cc := fun j hj => (jP_mem_levelSubgroup_iff hcc j).2 fun w => hj w (Set.mem_univ _)
  have hjP' : ∀ j, jP j ∈ LevelSubgroup D n cc → j ∈ PJ := fun j hj w _ => (jP_mem_levelSubgroup_iff hcc j).1 hj w
  let φ : (∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) ⧸ PJ → FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc :=
    fun d => QuotientGroup.mk (jP d.out)
  have hφinj : Function.Injective φ := by
    intro d d' h
    rw [← QuotientGroup.out_eq' d, ← QuotientGroup.out_eq' d', QuotientGroup.eq]
    apply hjP'
    rw [map_mul, map_inv]
    exact QuotientGroup.eq.1 h
  have hout : ∀ d, (jP d.out)⁻¹ * (φ d).out ∈ LevelSubgroup D n cc := fun d => ArtinGaloisProofs.ConvolutionBiinvariantFunctions.out_mem _ _
  have hfφ : ∀ d, f (φ d).out = f (jP d.out) := fun d => by
    have e1 : (φ d).out = jP d.out * ((jP d.out)⁻¹ * (φ d).out) := by group
    rw [e1, ArtinGaloisProofs.ConvolutionBiinvariantFunctions.biInvariant_mul_right hbf (hout d)]
  have hterm : ∀ d, f (φ d).out * g ((φ d).out⁻¹ * jP (mP ϖ x)) =
      (f ∘ jP) d.out * (g ∘ jP) (d.out⁻¹ * mP ϖ x) := by
    intro d
    have e1 : (φ d).out⁻¹ * jP (mP ϖ x) = ((jP d.out)⁻¹ * (φ d).out)⁻¹ * (jP (d.out⁻¹ * mP ϖ x)) := by
      rw [map_mul, map_inv]; group
    rw [hfφ, e1, ArtinGaloisProofs.ConvolutionBiinvariantFunctions.biInvariant_mul_left hbg ((LevelSubgroup D n cc).inv_mem (hout d))]
    rfl
  have hsupp : Function.support (fun c : FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc => f c.out * g (c.out⁻¹ * jP (mP ϖ x))) ⊆
      Set.range φ := by
    intro c hc
    have hfc : f c.out ≠ 0 := left_ne_zero_of_mul hc
    have hz := support_of_inGeneratedHeckeAlgebra hcc hf _ hfc
    refine ⟨QuotientGroup.mk (hP (n := n) c.out), ?_⟩
    show QuotientGroup.mk (jP (QuotientGroup.mk (hP (n := n) c.out) : _ ⧸ PJ).out) = c
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rw [QuotientGroup.eq]
    have hj := ArtinGaloisProofs.ConvolutionBiinvariantFunctions.out_mem PJ (hP (n := n) c.out)
    have e2 : (jP (QuotientGroup.mk (hP (n := n) c.out) : _ ⧸ PJ).out)⁻¹ * c.out =
        (jP ((hP (n := n) c.out)⁻¹ * (QuotientGroup.mk (hP (n := n) c.out) : _ ⧸ PJ).out))⁻¹ * rr (n := n) c.out := by
      rw [rr, map_mul, map_inv]; group
    rw [e2]
    exact (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem (hjP _ hj)) hz
  have hbiF : ∀ (h : FiniteAdelicGL₁₁ D → Rb D c n 𝔞), ArtinGaloisProofs.ConvolutionBiinvariantFunctions.BiI (LevelSubgroup D n cc) h →
      ∀ (y j j' : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)),
      (∀ w, j w ∈ J1g (x := LocalCorrespondence.lf w.1) (n := 2 * B.b + 1) (B.b + 1) ∧
        j' w ∈ J1g (x := LocalCorrespondence.lf w.1) (n := 2 * B.b + 1) (B.b + 1)) → (h ∘ jP) (j' * y * j) = (h ∘ jP) y := by
    intro h hb y j j' hj
    simp only [Function.comp, map_mul]
    exact hb _ _ (hjP j fun w _ => (hj w).1) _ (hjP j' fun w _ => (hj w).2)
  have hfinF : ∀ (h : FiniteAdelicGL₁₁ D → Rb D c n 𝔞), ArtinGaloisProofs.ConvolutionBiinvariantFunctions.BiI (LevelSubgroup D n cc) h → ArtinGaloisProofs.ConvolutionBiinvariantFunctions.HasFiniteCosetSupport₂ (LevelSubgroup D n cc) h →
      Set.Finite {d : (∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) ⧸ PJ | (h ∘ jP) (Quotient.out d) ≠ 0} := by
    intro h hb hfi
    refine (hfi.preimage hφinj.injOn).subset fun d hd => ?_
    show h (φ d).out ≠ 0
    have e1 : (φ d).out = jP d.out * ((jP d.out)⁻¹ * (φ d).out) := by group
    rw [e1, ArtinGaloisProofs.ConvolutionBiinvariantFunctions.biInvariant_mul_right hb (hout d)]
    exact hd
  have hmain := hPC (AuxiliaryLevelPlace D n) B.b (fun w => LocalCorrespondence.lf w.1) ϖ hϖ (Rb D c n 𝔞) hq (mP ϖ)
    (fun y w a c => torusElement_mul_permMatrix_val _ _ _ a c) T hT1 hT2 (f ∘ jP) (g ∘ jP) (hbiF f hbf) (hbiF g hbg)
    (hfinF f hbf hff) (hfinF g hbg hfg) x
  let F : FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc → Rb D c n 𝔞 := fun c => f c.out * g (c.out⁻¹ * jP (mP ϖ x))
  have s1 : cosetConvolution₂ (LevelSubgroup D n cc) f g (iota ϖ x) = ∑ᶠ c, F c := rfl
  have hh : Set.range φ ∩ Function.support F = Set.univ ∩ Function.support F := by
    rw [Set.univ_inter, Set.inter_eq_right.2 hsupp]
  have s2 : ∑ᶠ c ∈ Set.range φ, F c = ∑ᶠ c, F c := by
    rw [finsum_mem_inter_support_eq F (Set.range φ) Set.univ hh, finsum_mem_univ]
  have s3 : ∑ᶠ c ∈ Set.range φ, F c = ∑ᶠ d, F (φ d) := finsum_mem_range hφinj
  rw [s1, ← s2, s3, finsum_congr hterm]
  exact hmain

end glob

theorem hkResAsm : ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LocPosEx → HeckeProductConvolution → HeckeRestrictionFactorisation := by
  intro hF _ hPC
  unfold HeckeRestrictionFactorisation ForAllLevelComparisonData
  intro B D c W0 n 𝔞 hp hk
  have hId0 := ArtinGaloisProofs.ResCorCochainOperators.openId0 hp hk
  have hId := ArtinGaloisProofs.ResCorCochainOperators.open_baseChange_ideal (n := n) hId0
  obtain ⟨cN, hN⟩ := ArtinGalois.Fam.levelActionOnCoefficientsExistsAllBases_holds B D c W0 n (ArtinGalois.Fam.bI D c n 𝔞) hId
  obtain ⟨c0, h0⟩ := ArtinGalois.Fam.levelActionOnCoefficientsExistsAllBases_holds B D c W0 0 𝔞 hId0
  refine ⟨max (max c0 cN) 1, fun cc hcc _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  have hcc1 : 1 ≤ cc := by omega
  have H0 := h0 cc (by omega)
  have Hn := hN cc (by omega)
  have hfin : Finite (AuxiliaryLevelPlace D n) := (ArtinGaloisProofs.NebentypusDeterminant.in_finite (D := D) n).to_subtype
  haveI : Fintype (AuxiliaryLevelPlace D n) := Fintype.ofFinite _
  choose j hov e he ϖ hϖ hϖe using fun w : AuxiliaryLevelPlace D n => ex_unif (D := D) w.2
  have hq : ∀ w : AuxiliaryLevelPlace D n, ((LocalCorrespondence.lf w.1).q : Rb D c n 𝔞) = 1 := fun w => q_one' hp w
  refine ⟨hfin, iota ϖ, fun f hf h0' => faithful hcc1 hF ϖ hϖ hq hf (ArtinGaloisProofs.ConvolutionBiinvariantFunctions.good_of_inGeneratedHeckeAlgebra hcc1 H0 Hn hf).1 h0',
    fun T hT1 hT2 f g hf hg x => conv_eq hcc1 hPC ϖ hϖ hq T hT1 hT2 hf (ArtinGaloisProofs.ConvolutionBiinvariantFunctions.good_of_inGeneratedHeckeAlgebra hcc1 H0 Hn hf).1
      (ArtinGaloisProofs.ConvolutionBiinvariantFunctions.good_of_inGeneratedHeckeAlgebra hcc1 H0 Hn hg).1 (ArtinGaloisProofs.ConvolutionBiinvariantFunctions.good_of_inGeneratedHeckeAlgebra hcc1 H0 Hn hf).2.1
      (ArtinGaloisProofs.ConvolutionBiinvariantFunctions.good_of_inGeneratedHeckeAlgebra hcc1 H0 Hn hg).2.1 x, fun x => ?_, fun x => ?_, fun w k t ht x => ?_⟩
  · unfold setIndicatorFun leviWeylIndicator
    by_cases h : InLeviWeylGroup x
    · rw [if_pos (show iota ϖ x ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) from (iota_U hcc1 ϖ hϖ x).2 h), if_pos h]
    · rw [if_neg (show iota ϖ x ∉ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) from fun h' => h ((iota_U hcc1 ϖ hϖ x).1 h')), if_neg h]
  · unfold setIndicatorFun finiteWeylIndicator
    by_cases h : ∀ w, (x w).1 = 0
    · rw [if_pos (show iota ϖ x ∈ (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) from (iota_U0 hcc1 ϖ hϖ x).2 h), if_pos h]
    · rw [if_neg (show iota ϖ x ∉ (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) from fun h' => h ((iota_U0 hcc1 ϖ hϖ x).1 h')), if_neg h]
  · rw [t_eq ϖ (fun w => ⟨j w, hov w, e w, he w, hϖe w⟩) ht]
    exact gen_eq hcc1 hF ϖ hϖ hq w k x

end ArtinGaloisProofs.HeckeMonomialRestriction
