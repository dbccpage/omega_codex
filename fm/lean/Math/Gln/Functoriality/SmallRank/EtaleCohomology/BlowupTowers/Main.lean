import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.OuterChartVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.WeakLefschetzOpen
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.FiniteLevelVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.StalkVanishingComposition
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.HenselianAcyclicity
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.BidualityOnOpens
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Modification
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.BlowupBaseChangeExcision
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.IntegralPushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ComparisonArrowLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.CountingDivisibility
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.RegularPairsDepthTwo
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.AffineSpaceOverLine
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualityFunctorialityAssembly
theorem forall_dualityFunctoriality {Λ : Type} [Field Λ] : ∀ T : DerivedTensorData Λ, DualityFunctoriality T := fun T => fm2 T (fm1 T)
end DualityFunctorialityAssembly
open DualityFunctorialityAssembly in
theorem kbR (Λ : Type) [Field Λ] [Finite Λ] (l : ℕ) [Coef Λ l 1] (hTD : TensorDataExists Λ) (hDual : StDual Λ l)
    (hPure : StPure Λ l) (hF6 : OpenPushforwardConstructible Λ l) (hCD : ConstructibleComplexCalculus Λ) (hPt : StPt Λ) (hLim : StLimHom Λ) : StrictLocalShriekVanishing Λ l := by
  have hA := stArr Λ
  have hM := mixedExtensionConstructible_of_complexCalculus (l := l) hCD hF6
  have hW := stW
  have hI := stInj Λ l
  refine strictLocalShriekVanishing_of_arrowCalculus Λ l ?_ hA
  exact stK6 hTD hDual (mixedExtensionDualShift_of_constructible fm1 forall_dualityFunctoriality (stBidO fm1 forall_dualityFunctoriality hCD) hPure hF6 hCD hA hM) (transposeArrowVanishing_of_forall_tensorData Λ forall_dualityFunctoriality)
    (stK2 Λ l (affineTowerStalkVanishing_of_mixedExtension Λ l (stTow Λ) (henselian_localization_quotient_acyclic Λ) hA hM hW) (stNil Λ) hW hA hM)
    (stKill Λ l hW (stMod Λ l hW stWp stInt) hA (stPush Λ)) (stK4 Λ l hA hI stInt) (stK5 Λ l hA hI stInt)
    (stExc hLim) hW stWp hA (stPush Λ) hM hPt hCD
theorem v4C (Λ : Type) [Field Λ] [Finite Λ] (l : ℕ) [Coef Λ l 1] (hTD : TensorDataExists Λ) (hDual : StDual Λ l)
    (hPure : StPure Λ l) (hF6 : OpenPushforwardConstructible Λ l) (hCD : ConstructibleComplexCalculus Λ) (hPt : StPt Λ) (hLim : StLimHom Λ) (hK0 : CorrespondenceToStrictLocalisation l) :
    ProjectiveCorrespondenceStatement Λ l := by
  intro κ _ _ hl X f hf Z Y U V hU hV hVa n _ hT hH X₀ j _ hj J ι hι b hb
  obtain ⟨T⟩ := hTD
  have hKB := kbR Λ l ⟨T⟩ hDual hPure hF6 hCD hPt hLim
  have : IsProper f := hf.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : LocallyOfFiniteType f := inferInstance
  have hZ : IsClosed Z := by
    have h1 := j.isOpenEmbedding.isOpen_range
    rw [hj] at h1
    simpa using h1.isClosed_compl
  refine v4_core T (fm1 T) (DualityFunctorialityAssembly.forall_dualityFunctoriality T) (stBidOpen T (fm1 T) (DualityFunctorialityAssembly.forall_dualityFunctoriality T) hCD) hCD hDual hPure κ hl f hf Z Y U V hU hV hVa n hT
    (hKB κ hl f Z Y hZ U hU n (fun x hx hxZY => hK0 κ f Z Y x hx hxZY.1 (hH x hx hxZY))) j hj ι hι b hb
theorem strictLocalShriekVanishing_of_purity (Λ : Type) [Field Λ] [Finite Λ] (l : ℕ) [Coef Λ l 1] (hTD : TensorDataExists Λ) (hDual : StDual Λ l)
    (hPure : StPure Λ l) (hF6 : OpenPushforwardConstructible Λ l) : StrictLocalShriekVanishing Λ l :=
  kbR Λ l hTD hDual hPure hF6 (cd Λ) (pt Λ) (limHom Λ)
theorem weakLefschetzCorrespondences_of_purity (Λ : Type) [Field Λ] [Finite Λ] (l : ℕ) [Coef Λ l 1] (hTD : TensorDataExists Λ) (hDual : StDual Λ l)
    (hPure : StPure Λ l) (hF6 : OpenPushforwardConstructible Λ l) : ProjectiveCorrespondenceStatement Λ l :=
  v4C Λ l hTD hDual hPure hF6 (cd Λ) (pt Λ) (limHom Λ) (stK0 l strictLocalizationExistsUnique_holds stDepth stGal)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable (Λ : Type) [Field Λ] (l : ℕ) [h : Coef Λ l 1]
include h in
theorem finite_coef : Finite Λ := by
  obtain ⟨e⟩ := h.iso
  have : NeZero (l ^ 1) := ⟨pow_ne_zero _ h.pr.ne_zero⟩
  exact Finite.of_equiv _ e.toEquiv.symm
theorem mainDual : StDual Λ l :=
  stDual_of 1 (cd Λ) (basic Λ) (cover Λ) (closedPointSupportedSheaves_holds Λ) (noe Λ) (noetherianObject_local Λ) (limHom Λ) (fin Λ l) (pushFin Λ)
theorem openPushforwardConstructible_of_tensorDataExists (hT : TensorDataExists Λ) : OpenPushforwardConstructible Λ l :=
  openPushforwardConstructible_of_finiteness 1 hT (cd Λ) (basic Λ) (cover Λ) (closedPointSupportedSheaves_holds Λ) (noe Λ) (noetherianObject_local Λ) (limHom Λ) (fin Λ l) (pushFin Λ)
theorem strictLocalShriekVanishing_of_tensorDataExists (hT : TensorDataExists Λ) : StrictLocalShriekVanishing Λ l :=
  have := finite_coef Λ l
  strictLocalShriekVanishing_of_purity Λ l hT (mainDual Λ l) (stPure Λ l 1) (openPushforwardConstructible_of_tensorDataExists Λ l hT)
theorem weakLefschetzCorrespondences_of_tensorDataExists (hT : TensorDataExists Λ) : ProjectiveCorrespondenceStatement Λ l :=
  have := finite_coef Λ l
  weakLefschetzCorrespondences_of_purity Λ l hT (mainDual Λ l) (stPure Λ l 1) (openPushforwardConstructible_of_tensorDataExists Λ l hT)
end EtaleDuality
end
end
