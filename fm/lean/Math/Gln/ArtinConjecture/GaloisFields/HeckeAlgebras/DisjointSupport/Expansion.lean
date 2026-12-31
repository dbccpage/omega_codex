import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.SupportedElements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.ConvolutionOperator
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorSupportExpansion
open ArtinGalois.Fam CategoryTheory
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

variable {B : Base} {D : Datum B}

lemma isSupportedOnPlaces_mul {C : RamanujanSelberg.Pl D.K → Prop} {x y : FiniteAdelicGL₁₁ D} (hx : IsSupportedOnPlaces C x) (hy : IsSupportedOnPlaces C y) : IsSupportedOnPlaces C (x * y) :=
  fun w h => by rw [map_mul, hx w h, hy w h, one_mul]

lemma adelicRestrictToPlaces_inv (C : RamanujanSelberg.Pl D.K → Prop) (x : FiniteAdelicGL₁₁ D) :
    ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x⁻¹ = (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← adelicRestrictToPlaces_mul, inv_mul_cancel, adelicRestrictToPlaces_eq_self (fun w _ => map_one _)])

lemma baseChange_restrict_eq_scaledAction_one {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
    [Algebra O A] (g : PadicGeneralLinearProduct D) (h : ∀ y ∈ Lt, WeylModulePadicRepresentation W g y ∈ Lt) :
    LinearMap.baseChange A (((WeylModulePadicRepresentation W g).restrictScalars O).restrict h) = scAct D Lt A 1 g := by
  unfold scAct
  have h' : ∀ x ∈ Lt, ((1 : Ql B.p) • WeylModulePadicRepresentation W g) x ∈ Lt := fun x hx => by simpa using h x hx
  rw [dif_pos h']
  congr 1
  refine LinearMap.ext fun x => Subtype.ext ?_
  show (WeylModulePadicRepresentation W g) x.1 = ((1 : Ql B.p) • WeylModulePadicRepresentation W g) x.1
  rw [one_smul]

lemma levelSubgroup_mask {n cc : ℕ} (hcc : 1 ≤ cc) (C : RamanujanSelberg.Pl D.K → Prop) :
    ∀ u ∈ LevelSubgroup D n cc, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ LevelSubgroup D n cc := by
  intro u hu
  have hs : ((LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D n cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc).1
  have hu' : u ∈ LevelSubgroupConditions D n cc := by rw [← hs]; exact hu
  show ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))
  rw [hs]
  intro w
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces]
  split_ifs
  · exact hu' w
  · exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
      fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩

lemma loc_reps {n cc : ℕ} (hcc : 1 ≤ cc) (C : RamanujanSelberg.Pl D.K → Prop) {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces C t) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧ (∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc) ∧
      ∀ x ∈ Rs, IsSupportedOnPlaces C x := by
  have h6 := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc
  obtain ⟨Rs0, hR, hT⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6.2.1 h6.2.2 t
  obtain ⟨a, b, c⟩ := proj_reps (levelSubgroup_mask hcc C) ht hR
  exact ⟨_, a, b hT, c⟩

variable (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)

def Exp (C : RamanujanSelberg.Pl D.K → Prop) (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) :
    Prop :=
  ∃ (Rs : Finset (FiniteAdelicGL₁₁ D)) (a : FiniteAdelicGL₁₁ D → Module.End (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (LatticeCoefficientModule D c W0 n 𝔞)),
    (∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, a x (f.1 (g * x))) ∧
    ∀ x ∈ Rs, IsSupportedOnPlaces C x ∧ Gen (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) C (a x)

variable {c W0 n 𝔞 cc}

lemma expansion_of_isDoubleCosetOperatorOnReps (hop : OpHyp D c W0 n 𝔞 cc) (C : RamanujanSelberg.Pl D.K → Prop) {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces C t)
    {A : Module.End (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (LatticeCoefficientModule D c W0 n 𝔞)} (hA : Gen1 (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) C A)
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t A ψ) : Exp c W0 n 𝔞 cc C ψ := by
  obtain ⟨Rs, hR, hT, hS⟩ := loc_reps (n := n) hop.2.1 C ht
  refine ⟨Rs, fun x => if h : x * t⁻¹ ∈ LevelSubgroup D n cc then coefficientModuleRep D c W0 n 𝔞 cc ⟨_, h⟩ ∘ₗ A else 0,
    hψ Rs hR hT, fun x hx => ⟨hS x hx, ?_⟩⟩
  dsimp only
  rw [dif_pos (hT x hx), ← Module.End.mul_eq_comp]
  refine gen_mul ?_ hA
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc hop.2.2, baseChange_restrict_eq_scaledAction_one]
  exact ⟨_, 1, _, isSupportedOnPPlaces_pPart (isSupportedOnPlaces_mul (hS x hx) (isSupportedOnPlaces_inv ht)), rfl⟩

lemma expansion_of_isDoubleCosetOperator (hop : OpHyp D c W0 n 𝔞 cc) (C : RamanujanSelberg.Pl D.K → Prop) {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces C t)
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : IsDoubleCosetOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t (positiveMonoidAction D c W0 n 𝔞) ψ) : Exp c W0 n 𝔞 cc C ψ := by
  obtain ⟨Rs, hR, -, hS⟩ := loc_reps (n := n) hop.2.1 C ht
  exact ⟨Rs, positiveMonoidAction D c W0 n 𝔞, hψ Rs hR, fun x hx =>
    ⟨hS x hx, gen_of_gen1 ⟨_, 1, _, isSupportedOnPPlaces_pPart (hS x hx), rfl⟩⟩⟩

lemma exp_of_isHeckeAlgebraOperator (hop : OpHyp D c W0 n 𝔞 cc) (hh : RamifiedHeckeFunction D c W0)
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) : Exp c W0 n 𝔞 cc (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) ψ := by
  have h6 := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hop.2.1
  obtain ⟨Rs0, hRs0⟩ := hh.cpt
  have hrep := fun x0 : FiniteAdelicGL₁₁ D => ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6.2.1 h6.2.2 x0
  let Cs : Finset (FiniteAdelicGL₁₁ D) := (Rs0.biUnion fun x0 => (hrep x0).choose.image (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D))).filter
    fun x => hh.h x ≠ 0
  have hC : ∀ y, hh.h y ≠ 0 → ∃ x ∈ Cs, x⁻¹ * y ∈ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D := by
    intro y hy
    obtain ⟨x0, hx0, u, hu, u', hu', hyx⟩ := hRs0 y hy
    have hR := ((hrep x0).choose_spec).1
    have hyU : ∃ u ∈ LevelSubgroup D n cc, ∃ u' ∈ LevelSubgroup D n cc, y = u * x0 * u' :=
      ⟨u, ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet (D := D) hu, u', ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet (D := D) hu', hyx⟩
    obtain ⟨z, ⟨hz, hzy⟩, -⟩ := hR.2 y hyU
    have hySup : IsSupportedOnPlaces (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) y := hh.supp y hy
    have hs : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z)⁻¹ * y ∈ LocalLevelProductSet D := by
      rw [← adelicRestrictToPlaces_inv, ← adelicRestrictToPlaces_eq_self hySup, ← adelicRestrictToPlaces_mul]
      exact ArtinGaloisProofs.LocalLevelHeckeOperator.maskG_mem_tameLevelSet (D := D) hzy
    have hne : hh.h (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z) ≠ 0 := by
      have e := hh.binv (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z) 1 _ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem hs
      rw [one_mul, mul_inv_cancel_left] at e
      rw [← e]
      exact hy
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨x0, hx0, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩, hne⟩, hs⟩
  have hCP : ∀ x ∈ Cs, hh.h x ≠ 0 := fun x hx => (Finset.mem_filter.1 hx).2
  obtain ⟨Rs, hRs1, hRs2⟩ := canon (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D) (fun x => hh.h x ≠ 0) Cs hC hCP
  refine ⟨Rs, fun x => scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x),
    hψ Rs hRs1 hRs2, fun x hx => ⟨hh.supp x (hRs1 x hx), gen_of_gen1 ⟨1, _, _,
      isSupportedOnPPlaces_pPart (hh.supp x (hRs1 x hx)), (one_smul _ _).symm⟩⟩⟩

end ArtinGaloisProofs.OperatorSupportExpansion
