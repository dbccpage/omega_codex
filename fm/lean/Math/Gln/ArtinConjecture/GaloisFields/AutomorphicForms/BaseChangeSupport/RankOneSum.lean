import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeSupport.WeakBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.ArtinMapTransfer
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnitaryNormalization
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
open NumberField Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SphericalBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction

theorem norm_comp_norm_eq_rpow {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : und h w = v) {μ : BaseChangeAndInduction.Chr (ptV k v)} {t : ℝ} (hμ : ∀ z, ‖(μ z : ℂ)‖ = ‖(z : (ptV k v).K)‖ ^ t)
    (z : (ptV k' w).Kˣ) : ‖(BaseChangeAndInduction.cN h w μ z : ℂ)‖ = ‖(z : (ptV k' w).K)‖ ^ t := by
  have e1 : BaseChangeAndInduction.cN h w (BaseChangeAndInduction.nu (ptV k v) (t : ℂ)) = BaseChangeAndInduction.nu (ptV k' w) (t : ℂ) := by
    have a : BaseChangeAndInduction.lch (Hecke.abs k (t : ℂ)) v = BaseChangeAndInduction.nu (ptV k v) (t : ℂ) := SolubleTowers.UnitaryNormalization.abs_lc (ptV k v) t
    have b : BaseChangeAndInduction.lch (Hecke.abs k' (t : ℂ)) w = BaseChangeAndInduction.nu (ptV k' w) (t : ℂ) := SolubleTowers.UnitaryNormalization.abs_lc (ptV k' w) t
    rw [← a, ← b, ← SolubleTowers.UnitaryNormalization.heckeCharCompNorm_abs h, BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm hw]
  have e2 := congrArg (fun f : BaseChangeAndInduction.Chr (ptV k' w) => ‖(f z : ℂ)‖) e1
  simp only [AutomorphicTensorProduct.norm_nu, Complex.ofReal_re] at e2
  have e3 : ‖(BaseChangeAndInduction.cN h w (BaseChangeAndInduction.nu (ptV k v) (t : ℂ)) z : ℂ)‖ = ‖((LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h z : (ptV k v).Kˣ) : (ptV k v).K)‖ ^ t := by
    show ‖(BaseChangeAndInduction.nu (ptV k v) (t : ℂ) (LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h z) : ℂ)‖ = _
    rw [AutomorphicTensorProduct.norm_nu, Complex.ofReal_re]
  show ‖(μ (LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h z) : ℂ)‖ = _
  rw [hμ, ← e3, e2]

theorem chi_exp {k : Fld} [NumberField k] {n : ℕ} (hn : 1 < n) {φ : RamanujanSelberg.G k n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ)
    {v : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n}
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) {U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1} (hU : LocalCorrespondence.WD.IsSum U 0 V)
    {μ : Fin n → BaseChangeAndInduction.Chr (ptV k v)} (hμ : ∀ i, Continuous (μ i)) (hsc : ∀ i g, (U i).ρ g 0 0 = μ i (a _ g)) (i : Fin n) :
    ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ z, ‖(μ i z : ℂ)‖ = ‖(z : (ptV k v).K)‖ ^ t := by
  obtain ⟨σ, hσ, hiso⟩ := hV
  obtain ⟨Φ, hΦ⟩ := (ArtinGaloisProofs.l3b.llc.2.1.1 (LocalCorrespondence.lf v)).2.2
  obtain ⟨R0, hR⟩ := ArtinGaloisProofs.F8B_tor.exps hn hc L hσ hiso U hU Φ hΦ i
  have E := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (BaseChangeAndInduction.cuspidal_charClass (hμ i))
  set t := LocalHarmonicAnalysis.GeometricLemma.nx (BaseChangeAndInduction.ch (μ i)) with ht
  have E' : ∀ z, ‖(μ i z : ℂ)‖ = ‖(z : (ptV k v).K)‖ ^ t := fun z => by
    have := E z
    rwa [BaseChangeAndInduction.centralChar_charClass (hμ i), BaseChangeAndInduction.dim_charClass (hμ i), Nat.cast_one, one_mul] at this
  refine ⟨t, ?_, E'⟩
  have q1 : (1 : ℝ) < (LocalCorrespondence.lf v).q := by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt _
  have lq : 0 < Real.log (LocalCorrespondence.lf v).q := Real.log_pos q1
  have h1 : ‖(U i).ρ Φ 0 0‖ = ((LocalCorrespondence.lf v).q : ℝ) ^ (-t) := by
    rw [hsc, E', (L.1 _).2.1, hΦ, zpow_neg_one, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  rw [h1, Real.log_rpow (by positivity)] at hR
  rw [abs_mul, abs_neg, abs_of_pos lq] at hR
  have h2 : |t| * Real.log (LocalCorrespondence.lf v).q < (1 / 2) * Real.log (LocalCorrespondence.lf v).q := by linarith
  exact lt_of_mul_lt_mul_right h2 lq.le

theorem isSum_rank_one_self {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 1) : LocalCorrespondence.WD.IsSum (fun _ : Fin 1 => V) 0 V := by
  refine ⟨by simp, fun _ => 1, ?_, fun _ => ⟨by simp, fun g => by simp [LocalCorrespondence.LF.nrm]⟩⟩
  rw [iSup_const]
  simp

end ArtinGaloisProofs.SphericalBaseChange
