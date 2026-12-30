import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.Sums
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.Statements.PadicGroups.NewVector.Main
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part02
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part01
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part03
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.DirectSum
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LF} {n : ℕ}

def αM (M : LocalFieldModel x) (χ : x.Kˣ →* ℂˣ) : M.pt.Kˣ →* ℂˣ := χ.comp (Units.map (M.c : M.pt.K →* x.K))

theorem αM_cont (M : LocalFieldModel x) (χ : x.Kˣ →* ℂˣ) (h : Continuous χ) : Continuous (αM M χ) :=
  h.comp (Continuous.units_map _ M.tp.cont)

theorem model_character_mul (M : LocalFieldModel x) (f g : x.W → ℂ) : M.ch (f * g) = M.ch f * M.ch g := by
  funext h
  by_cases hh : h ∈ M.pt.W
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hh]
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hh]

theorem model_character_sum (M : LocalFieldModel x) {k : ℕ} (t : Fin k → x.W → ℂ) : M.ch (∑ i, t i) = ∑ i, M.ch (t i) := by
  funext h
  by_cases hh : h ∈ M.pt.W
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hh, Finset.sum_apply]
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hh, Finset.sum_apply]

theorem model_character_artin_map {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (M : LocalFieldModel x) (χ : x.Kˣ →* ℂˣ) :
    M.ch (fun w => (χ (a x w) : ℂ)) = WeilDeligneTheory.chQ M.pt (αM M χ) := by
  have hA := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).1
  funext h
  by_cases hh : h ∈ M.pt.W
  · simp only [LocalFieldModel.ch, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hh]
    have e := hA (M.θ.symm ⟨h, hh⟩)
    rw [MulEquiv.apply_symm_apply] at e
    have e' : a x (M.θ.symm ⟨h, hh⟩) = Units.map (M.c : M.pt.K →* x.K) (WeilDeligneTheory.weilReciprocityMap M.pt ⟨h, hh⟩) := Units.ext e
    rw [e']
    rfl
  · simp [LocalFieldModel.ch, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hh]

theorem character_flat_eq_model_trace (M : LocalFieldModel x) (V : WD x n) : WeilDeligneTheory.ch (M.fl V).ρ = M.ch V.tr :=
  (((WeilDeligneDictionary.flat x M).2 n).1 V).2.2.2

theorem tw_tr {a : ArtinMapFamily} {V U : WD x n} {χ : x.Kˣ →* ℂˣ} (h : ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V χ U) :
    U.tr = V.tr * fun w => (χ (a x w) : ℂ) := by
  funext w
  simp [WD.tr, h.2 w, Matrix.trace_smul, mul_comm]

theorem epsilon_eq_model_epsilon {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (M : LocalFieldModel x) (D : Ms x) (U : WD x n) (s : ℂ) :
    ε x D.ψ (U.tr * nrm s) = WeilDeligneTheory.deligneEpsilon M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (WeilDeligneTheory.sd M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ))
      (M.ch U.tr * WeilDeligneTheory.nrm M.pt.k M.pt.P s) := by
  obtain ⟨Z, hZ⟩ := (Fin1.parameterFacts_holds dic).tws x n U s
  rw [← hZ, (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).2.1 D n Z, hZ, (Fin1.parameterFacts_holds dic).chn]

theorem inverse_lFactor_z0_eq_parameterLFactorInv (M : LocalFieldModel x) (U : WD x n) (Φ : x.W) (hΦ : deg Φ = -1) (s : ℂ) :
    (ArtinGaloisProofs.WeilDeligneDecomposition.z0 U).WeilDeligneLFactorInv Φ s = SymmetricPowerDeduction.Loc.ParameterLFactorInv (WeilDeligneTheory.parameterOfCharacter M.pt (M.ch U.tr)) s := by
  rw [WeilDeligneDictionary.pLE WeilDeligneDictionary.flat x M n _ Φ s hΦ, ArtinGaloisProofs.WeilDeligneDecomposition.par_z0]

theorem trace_of_unramified_twist {d m : ℕ} {R : WD x d} {U : WD x m} (h : ArtinGalois.ConverseMainTheoremsReduction.UTw R U) :
    m = d ∧ ∃ z : ℂ, U.tr = R.tr * nrm z := by
  obtain ⟨z, hm, j, hj, hρ⟩ := h
  simp only [Finset.univ_unique, Finset.sum_singleton] at hm
  subst hm
  refine ⟨rfl, z, funext fun w => ?_⟩
  have hs : Function.Surjective (j ()).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    simpa using hj
  have hd : IsUnit (j ()).det := by
    have : IsUnit (j ()) := Matrix.mulVec_surjective_iff_isUnit.1 hs
    exact (Matrix.isUnit_iff_isUnit_det _).1 this
  have e := (hρ ()).2 w
  show Matrix.trace (U.ρ w) = Matrix.trace (R.ρ w) * nrm z w
  calc Matrix.trace (U.ρ w) = Matrix.trace (U.ρ w * (j () * (j ())⁻¹)) := by
        rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = Matrix.trace ((j ())⁻¹ * (U.ρ w * j ())) := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = Matrix.trace ((j ())⁻¹ * (nrm z w • (j () * R.ρ w))) := by rw [e]
    _ = Matrix.trace (R.ρ w) * nrm z w := by
        rw [Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
          smul_eq_mul, mul_comm]

end ArtinGaloisProofs.e_st
