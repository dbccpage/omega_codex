import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem localNorm_surjective_of_completionEquiv {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) (x : (ptV k v).Kˣ) :
    ∃ y : (ptV k' w).Kˣ, LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h y = x := by
  obtain ⟨y, hy⟩ : ∃ y : (ptV k' w).Kˣ, y.val = e x.val := ⟨Units.mk0 _ ((map_ne_zero e).2 x.ne_zero), rfl⟩
  refine ⟨y, Units.ext ?_⟩
  let _ := (incl h).toAlgebra
  exact (congrArg (nmL v w) hy).trans (SupportCharacterSeparation.localNorm_ringEquiv_apply (v := v) (w := w) e hs x.val)

theorem splitIn_of_completionEquiv (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e}
    (hs : IsSplitCompletionIso (incl C.le) v w e) : SplitIn C.le v := by
  have P := AutomorphicTensorProduct.places
  rw [splitIn_iff P C hd v]
  have h1 : cN C.le w (lch η v) = 1 :=
    (characterCompNorm_eq_one_iff P C hd (placeUnder_eq_of_splE hs) (continuous_heckeChar_localChar η v)).2 ⟨1, MonoidHom.ext fun b => by simp [MonoidHom.pow_apply]⟩
  ext1 x
  obtain ⟨y, hy⟩ := localNorm_surjective_of_completionEquiv hs x
  have := DFunLike.congr_fun h1 y
  rwa [characterCompNorm_apply, hy] at this

theorem splInf (C : CycExt k k' d s σ η) : {v : AutomorphicTensorProduct.Pl k | SplitIn C.le v}.Infinite := splInf_le C.le

theorem splInf2 [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) :
    {v : AutomorphicTensorProduct.Pl k | SplitIn C.le v ∧ Split v}.Infinite := splInf2_le C.le

end BaseChangeAndInduction
