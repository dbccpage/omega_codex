import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.RankOneSums
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open Matrix (GeneralLinearGroup)

variable {K : Type} [Field K] [NumberField K]

theorem finiteIdele_fst (u : RamanujanSelberg.Pl K) (y : (lf u).Kˣ) : ((finitePlaceIdele₂ u y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 = 1 := by
  simp [finitePlaceIdele₂, RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.det_unique, GeneralLinearGroup.det]
  show (1 : InfiniteAdeleRing K) + ((0 : InfiniteAdeleRing K) - 0) = 1
  simp

theorem jF_finite_component (u p : RamanujanSelberg.Pl K) (y : (lf u).Kˣ) : ((finitePlaceIdele₂ u y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 p =
    1 + (RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) u (y : (lf u).K) p -
      RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) u 1 p) := by
  simp [finitePlaceIdele₂, RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.det_unique, GeneralLinearGroup.det]
  rfl

theorem jF_finite_component_self (u : RamanujanSelberg.Pl K) (y : (lf u).Kˣ) : ((finitePlaceIdele₂ u y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 u = y := by
  rw [jF_finite_component]; simp

theorem jF_finite_component_of_ne (u p : RamanujanSelberg.Pl K) (h : p ≠ u) (y : (lf u).Kˣ) : ((finitePlaceIdele₂ u y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 p = 1 := by
  rw [jF_finite_component]; simp [RestrictedProduct.single_eq_of_ne _ _ h]

theorem realIdele_fst (w p : InfinitePlace K) (hw : w.IsReal) (y : ℝˣ) :
    ((jR w hw y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 p = 1 + (Pi.single w ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm (y : ℝ)) p -
      Pi.single w ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm 1) p) := by
  simp [jR, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.det_unique, GeneralLinearGroup.det]
  show (1 : InfiniteAdeleRing K) p + ((Pi.single w ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm (y : ℝ)) : InfiniteAdeleRing K) p -
    (Pi.single w ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm 1) : InfiniteAdeleRing K) p) = _
  simp
  rfl
theorem realIdele_snd (w : InfinitePlace K) (hw : w.IsReal) (y : ℝˣ) : ((jR w hw y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = 1 := by
  simp [jR, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.det_unique, GeneralLinearGroup.det]
  show (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) + (0 - 0) = 1
  simp
theorem jR_infinite_component_self (w : InfinitePlace K) (hw : w.IsReal) (y : ℝˣ) :
    ((jR w hw y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w = (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm (y : ℝ) := by
  rw [realIdele_fst]; simp
theorem jR_infinite_component_of_ne (w p : InfinitePlace K) (h : p ≠ w) (hw : w.IsReal) (y : ℝˣ) :
    ((jR w hw y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 p = 1 := by
  rw [realIdele_fst]; simp [Pi.single_eq_of_ne h]

theorem complexIdele_fst (w p : InfinitePlace K) (E : w.Completion ≃+* ℂ) (z : ℂˣ) :
    ((complexPlaceIdele w E z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 p = 1 + (Pi.single w (E.symm (z : ℂ)) p - Pi.single w (E.symm 1) p) := by
  simp [complexPlaceIdele, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.det_unique, GeneralLinearGroup.det]
  show (1 : InfiniteAdeleRing K) p + ((Pi.single w (E.symm (z : ℂ)) : InfiniteAdeleRing K) p -
    (Pi.single w (E.symm 1) : InfiniteAdeleRing K) p) = _
  simp
  rfl
theorem complexIdele_snd (w : InfinitePlace K) (E : w.Completion ≃+* ℂ) (z : ℂˣ) : ((complexPlaceIdele w E z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = 1 := by
  simp [complexPlaceIdele, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.det_unique, GeneralLinearGroup.det]
  show (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) + (0 - 0) = 1
  simp
theorem jC_infinite_component_self (w : InfinitePlace K) (E : w.Completion ≃+* ℂ) (z : ℂˣ) :
    ((complexPlaceIdele w E z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w = E.symm (z : ℂ) := by
  rw [complexIdele_fst]; simp
theorem jC_infinite_component_of_ne (w p : InfinitePlace K) (h : p ≠ w) (E : w.Completion ≃+* ℂ) (z : ℂˣ) :
    ((complexPlaceIdele w E z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 p = 1 := by
  rw [complexIdele_fst]; simp [Pi.single_eq_of_ne h]

end ArtinGaloisProofs.DeterminantRankOneFamily
