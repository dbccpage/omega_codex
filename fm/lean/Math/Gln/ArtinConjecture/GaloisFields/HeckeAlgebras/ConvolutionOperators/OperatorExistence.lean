import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ConvolutionOperators.LocalElements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LocalOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConvolutionBiinvariantFunctions
open ArtinGalois.Fam

section gen
variable {B : Base} {D : Datum B} {R : Type} [CommRing R] {U : Subgroup (FiniteAdelicGL₁₁ D)} {S : Set (FiniteAdelicGL₁₁ D)}

theorem good_ind {X : Set (FiniteAdelicGL₁₁ D)} (hbi : ∀ y j j', j ∈ U → j' ∈ U → (j' * y * j ∈ X ↔ y ∈ X))
    (hfin : ∃ Rs : Finset (FiniteAdelicGL₁₁ D), ∀ y ∈ X, ∃ x ∈ Rs, x⁻¹ * y ∈ U) (hsup : X ⊆ S) :
    Good U S (setIndicatorFun X : FiniteAdelicGL₁₁ D → R) := by
  refine ⟨fun y j hj j' hj' => ?_, ?_, fun x hx => hsup (by by_contra h; exact hx (if_neg h))⟩
  · simp only [ArtinGalois.Fam.setIndicatorFun, hbi y j j' hj hj']
  · obtain ⟨Rs, hRs⟩ := hfin
    refine (Rs.image fun x => (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ U)).finite_toSet.subset fun c hc => ?_
    have hcX : c.out ∈ X := by by_contra h; exact hc (if_neg h)
    obtain ⟨x, hx, hxc⟩ := hRs _ hcX
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, ?_⟩)
    rw [← QuotientGroup.out_eq' c]
    exact QuotientGroup.eq.2 hxc

theorem bi_sub {V : Subgroup (FiniteAdelicGL₁₁ D)} (hle : U ≤ V) (y j j' : FiniteAdelicGL₁₁ D) (hj : j ∈ U) (hj' : j' ∈ U) :
    j' * y * j ∈ (V : Set (FiniteAdelicGL₁₁ D)) ↔ y ∈ (V : Set (FiniteAdelicGL₁₁ D)) := by
  show j' * y * j ∈ V ↔ y ∈ V
  rw [Subgroup.mul_mem_cancel_right _ (hle hj), Subgroup.mul_mem_cancel_left _ (hle hj')]

theorem mul_mul_mem_doubleCoset_iff (t y j j' : FiniteAdelicGL₁₁ D) (hj : j ∈ U) (hj' : j' ∈ U) : j' * y * j ∈ doubleCosetSet₅ U t ↔ y ∈ doubleCosetSet₅ U t := by
  constructor
  · rintro ⟨u, hu, u', hu', e⟩
    refine ⟨j'⁻¹ * u, U.mul_mem (U.inv_mem hj') hu, u' * j⁻¹, U.mul_mem hu' (U.inv_mem hj), ?_⟩
    rw [show y = j'⁻¹ * (j' * y * j) * j⁻¹ by group, e]
    group
  · rintro ⟨u, hu, u', hu', e⟩
    exact ⟨j' * u, U.mul_mem hj' hu, u' * j, U.mul_mem hu' hj, by rw [e]; group⟩

end gen

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem reps (hcc : 1 ≤ cc) (t : FiniteAdelicGL₁₁ D) : ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs := by
  have h := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc
  obtain ⟨Rs, hRs, -⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h.2.1 h.2.2 t
  exact ⟨Rs, hRs⟩

theorem locPos_ex (w : AuxiliaryLevelPlace D n) (k : ℕ) : ∃ t, LocPos D w.1 k t := by
  obtain ⟨j, hov⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
  obtain ⟨⟨e, he⟩, -⟩ := ArtinGalois.Fam.eUnif_holds B D j n w.1 hov
  have hu : D.unif j n ≠ 0 := fun h0 => by
    have hv := D.hunif j n
    rw [h0, Valuation.map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have he0 : e (D.unif j n) ≠ 0 := fun h0 => hu (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w.1 (fun j' : Fin D.N => if j'.val < k then
      (if Str D w.1 then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) (fun j' => by
    split_ifs <;> simp [he0])
  exact ⟨t, n, j, hov, e, he, ht⟩

section main
variable (hcc : 1 ≤ cc)
  (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
include hcc H0 Hn

theorem good_U0 : Good (LevelSubgroup D n cc) (LevelAgreementMonoid D cc) (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) := by
  obtain ⟨Y, hY, -⟩ := ArtinGaloisProofs.ResCorCochainOperators.exists_Y (D := D) (n := n) hcc
  exact good_ind (bi_sub ArtinGaloisProofs.ResCorCochainOperators.levelSubgroup_le₂) ⟨Y, fun y hy => (hY.2 y hy).exists.imp fun x hx => ⟨hx.1, hx.2⟩⟩
    fun u hu => ⟨u, hu, fun _ _ => rfl, rfl⟩

theorem good_U : Good (LevelSubgroup D n cc) (LevelAgreementMonoid D cc) (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) :=
  good_ind (bi_sub le_rfl) ⟨{1}, fun y hy => ⟨1, Finset.mem_singleton_self _, by simpa using hy⟩⟩
    fun u hu => (monoidAction_levelAgreementMonoid H0 Hn).1 u hu

theorem good_doubleCoset_indicator {w : AuxiliaryLevelPlace D n} {k : ℕ} {t : FiniteAdelicGL₁₁ D} (ht : LocPos D w.1 k t) :
    Good (LevelSubgroup D n cc) (LevelAgreementMonoid D cc) (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) t) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) := by
  have hM := monoidAction_levelAgreementMonoid (n := n) H0 Hn
  obtain ⟨n', j, -, e, -, hloc⟩ := ht
  have htS : t ∈ LevelAgreementMonoid D cc := loc_S w.2 hloc
  obtain ⟨Rs, hRs⟩ := reps (n := n) hcc t
  refine good_ind (mul_mul_mem_doubleCoset_iff t) ⟨Rs, fun y hy => (hRs.2 y hy).exists.imp fun x hx => ⟨hx.1, hx.2⟩⟩ ?_
  rintro y ⟨u, hu, u', hu', rfl⟩
  exact hM.2.1 _ (hM.2.1 _ (hM.1 u hu) t htS) _ (hM.1 u' hu')

theorem good_of_inGeneratedHeckeAlgebra {f : FiniteAdelicGL₁₁ D → Rb D c n 𝔞} (hf : InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f) :
    Good (LevelSubgroup D n cc) (LevelAgreementMonoid D cc) f := by
  induction hf with
  | gen h =>
    rcases h with ⟨w, k, t, ht, rfl⟩ | rfl
    · exact good_doubleCoset_indicator hcc H0 Hn ht
    · exact good_U0 hcc H0 Hn
  | one => exact good_U hcc H0 Hn
  | zero => exact good_zero
  | add _ _ h1 h2 => exact good_add h1 h2
  | zsmul z _ h => exact good_zsmul z h
  | conv _ _ h1 h2 => exact good_conv (monoidAction_levelAgreementMonoid H0 Hn).2.1 h1 h2

theorem main : (∀ (w : AuxiliaryLevelPlace D n) (k : ℕ), ∃ t, LocPos D w.1 k t) ∧
  ∃ Top : (FiniteAdelicGL₁₁ D → Rb D c n 𝔞) → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc,
    Top (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = 𝟙 _ ∧
    (∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g →
      Top (f + g) = Top f + Top g ∧ Top (cosetConvolution₂ (LevelSubgroup D n cc) f g) = Top g ≫ Top f) ∧
    (∀ (z : ℤ) f, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → Top (z • f) = z • Top f) ∧
    (∀ (w : AuxiliaryLevelPlace D n) (k : ℕ) (t : FiniteAdelicGL₁₁ D) ψ, LocPos D w.1 k t →
      IsDoubleCosetOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) t (positiveMonoidAction D c W0 n (bI D c n 𝔞)) ψ →
      Top (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) t)) = ψ) ∧
    (∀ ψ, IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψ → Top (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = ψ) := by
  have hM := monoidAction_levelAgreementMonoid (n := n) H0 Hn
  refine ⟨fun w k => locPos_ex w k, act (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (LevelAgreementMonoid D cc),
    act_one hM (good_U hcc H0 Hn), fun f g hf hg => ⟨act_add hM (good_of_inGeneratedHeckeAlgebra hcc H0 Hn hf) (good_of_inGeneratedHeckeAlgebra hcc H0 Hn hg),
      act_conv hM (good_of_inGeneratedHeckeAlgebra hcc H0 Hn hf) (good_of_inGeneratedHeckeAlgebra hcc H0 Hn hg)⟩,
    fun z f hf => act_zsmul hM z (good_of_inGeneratedHeckeAlgebra hcc H0 Hn hf), fun w k t ψ ht hψ => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨Rs, hRs⟩ := reps (n := n) hcc t
    refine morph_ext fun F g => ?_
    rw [act_reps hM (good_doubleCoset_indicator hcc H0 Hn ht) hRs.1 hRs.2, hψ Rs hRs F g]
  · obtain ⟨Y, hY, -⟩ := ArtinGaloisProofs.ResCorCochainOperators.exists_Y (D := D) (n := n) hcc
    refine morph_ext fun F g => ?_
    rw [act_reps hM (good_U0 hcc H0 Hn) hY.1 hY.2, hψ Y hY.1 hY.2 F g]

end main
end ArtinGaloisProofs.ConvolutionBiinvariantFunctions
