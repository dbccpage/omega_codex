import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.NewtonIdentities
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section pid
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

theorem Top_norm_le {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) :
    ‖Top Z Sg hv g‖ ≤ doubleCosetDegree v g := by
  refine LinearMap.opNorm_extendOfNorm_le (denseRange_toSphericalHilbert Z Sg) (Nat.cast_nonneg _) fun f => ?_
  show ‖toH Z Sg (HkV Z Sg hv g f)‖ ≤ _
  rw [norm_toSphericalHilbert, norm_toSphericalHilbert]
  have h := eLpNorm_hecke_le_card_mul Z hv g (isReps_KO_Jr v g) f.2
  have hf : eLpNorm f.1 2 (Z.μ.restrict Z.D) ≠ ⊤ := f.2.2.2.2.eLpNorm_ne_top
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  exact this

def elementarySymmetricCoord (x : PlaceCartanIndex Sg r → ℂ) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (j : ℕ) : ℂ :=
  if j ≤ r then x (ix Sg hv (gi v r j)) / (δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r j)) : ℂ) else 0

def piD (x : PlaceCartanIndex Sg r → ℂ) : Dat k := fun v m =>
  if hv : v ∈ Sg then 0 else star (pw r (fun j => elementarySymmetricCoord Sg x hv j) m)

theorem measurable_coordinateMap : Measurable (piD (k := k) (r := r) Sg) := by
  rw [measurable_pi_iff]; intro v
  rw [measurable_pi_iff]; intro m
  unfold piD
  by_cases hv : v ∈ Sg
  · simp only [hv, dite_true]; exact measurable_const
  · simp only [hv, dite_false]
    refine (continuous_star.comp ((continuous_powerSumOfElementary r m).comp ?_)).measurable
    refine continuous_pi fun j => ?_
    unfold elementarySymmetricCoord
    split_ifs
    · exact (continuous_apply _).div_const _
    · exact continuous_const

variable [NeZero r]

theorem exists_parameters_coordinateMap {x : PlaceCartanIndex Sg r → ℂ} (hx : Good Z Sg x) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) :
    ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ (∀ m, piD Sg x v m = ∑ i, t i ^ m) ∧
      ∀ y : GL (Fin r) (v.adicCompletion k), evX (piD Sg x) v y⁻¹ = x (ix Sg hv y) := by
  obtain ⟨s, hs0, hsy⟩ := sat_pt Z Sg hx hv
  have he : ∀ j, elementarySymmetricCoord Sg x hv j = (Finset.univ.val.map s).esymm j := by
    intro j
    unfold elementarySymmetricCoord
    split_ifs with hj
    · rw [hsy, heckeEigenvalue_minuscule₂ v hs0 hj, cc_eq]
      field_simp [show (δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r j)) : ℂ) ≠ 0 by exact_mod_cast (δnh_pos _).ne']
    · rw [esymm_big (by omega)]
  set t : Fin r → ℂ := fun i => star (s i) with ht
  have ht0 : ∀ i, t i ≠ 0 := fun i => by simp [ht, hs0 i]
  have hps : ∀ m, piD Sg x v m = ∑ i, t i ^ m := fun m => by
    simp only [piD, hv, dite_false, he, pw_esymm_eq_sum_pow, star_sum, star_pow, ht]
  refine ⟨t, ht0, hps, fun y => ?_⟩
  rw [evalDatum_eq_heckeEigenvalue ht0 hps, ht, heckeEigenvalue_star, ← hsy]
  refine hx.2.2.1 _ _ ?_
  rw [← heckeOperator_eq_cartanHeckeOperator, ← heckeOperator_eq_cartanHeckeOperator, Top_star, inv_inv]

end pid

section pcar
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]
  [NeZero r]

theorem x_bd {x : PlaceCartanIndex Sg r → ℂ} (hb : x ∈ box (CartanHeckeOperator Z Sg)) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg)
    (g : GL (Fin r) (v.adicCompletion k)) : ‖x (ix Sg hv g)‖ ≤ ‖sphericalHeckeEigenvalue₂ v (t0 v r) g‖ := by
  refine (hb _).trans ?_
  rw [← heckeOperator_eq_cartanHeckeOperator]
  refine (Top_norm_le Z Sg hv g).trans (le_of_eq ?_)
  rw [← card_lam v g (isReps_integralGL_Jr v g)]
  simp [doubleCosetDegree]

theorem piD_mem_Car {x : PlaceCartanIndex Sg r → ℂ} (hx : Good Z Sg x) (hb : x ∈ box (CartanHeckeOperator Z Sg)) : piD Sg x ∈ SpectralCarrier Sg r := by
  refine ⟨fun v hv => funext fun m => by simp [piD, hv], fun v hv => ?_⟩
  obtain ⟨t, ht0, hps, hev⟩ := exists_parameters_coordinateMap Z Sg hx hv
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  refine ⟨t, fun j => ann_of_bounds v hr ht0 (fun i hi => ?_) (fun i hi => ?_) j, hps⟩
  · have e1 : ArtinGaloisProofs.a12_satake.cc v t i = x (ix Sg hv (gi v r i)⁻¹) := by
      rw [← heckeEigenvalue_minuscule₂ v ht0 hi, ← evalDatum_eq_heckeEigenvalue ht0 hps, ← hev, inv_inv]
    rw [e1]
    refine (x_bd Z Sg hb hv _).trans (le_of_eq ?_)
    rw [heckeEigenvalue_generator_inv v (t0_ne v) hi, prod_t0, inv_one, one_mul]
  · have e2 : (∏ j, t j)⁻¹ * ArtinGaloisProofs.a12_satake.cc v t (r - i) = x (ix Sg hv (gi v r i)) := by
      rw [← heckeEigenvalue_generator_inv v ht0 hi, ← evalDatum_eq_heckeEigenvalue ht0 hps, hev]
    rw [e2]
    refine (x_bd Z Sg hb hv _).trans (le_of_eq ?_)
    rw [heckeEigenvalue_minuscule₂ v (t0_ne v) hi]

end pcar
end ArtinGaloisProofs.HeckeSpectralMeasurePair
