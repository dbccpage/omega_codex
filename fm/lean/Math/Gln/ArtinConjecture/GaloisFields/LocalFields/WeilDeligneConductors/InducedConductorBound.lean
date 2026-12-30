import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilDeligneConductors.EpsilonExponent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ArtinGaloisProofs.indB
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.ConductorExponentInduction NumberField
open scoped Classical

theorem q_pow {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K) :
    (lf w).q = (lf (w.under (𝓞 F))).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have := w.isMaximal
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  exact (Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal).symm

theorem main {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) {x y : LF} (e : Ext x y) {f : ℕ}
    (hq : y.q = x.q ^ f) (m p : ℕ) : ∃ c : ℕ, ∀ (V' : WD y m) (V : WD x p),
      WD.IsInd (ι := Unit) (fun _ => e) (fun _ => V') V →
      ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V : ℤ) - (f : ℤ) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V').natAbs ≤ c := by
  have hS : LocalDataNonempty := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.1
  have hC : WeilDeligneDictionary.Conductors := WeilDeligneDictionary.conductorsS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hS x
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.InducedConductorBound.psi_ex hS e D
  obtain ⟨d', hd'⟩ := hC.2.1 y D'
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  obtain ⟨Φ', hΦ'⟩ := (hS.1 y).2.2
  refine ⟨p + f * m * (d'.natAbs + 1), fun V' V hI => ?_⟩
  obtain ⟨A, hA, hxA⟩ := expo_epsilon_twist_conductor hC hL D V hΦ 0 (great0 (unr_iff hD))
  obtain ⟨B, hB, hyB⟩ := expo_epsilon_twist_conductor hC hL D' V' hΦ' d' hd'
  have hAe : A = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := cond_unique hA (isCond_aW hS hC hL V)
  have hBe : B = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V' := cond_unique hB (isCond_aW hS hC hL V')
  have hind := epsilon_exponent_induced hL.2.1 e (σ := 1)
    (fun w' w h s => by rw [Complex.ofReal_one, one_mul]; exact ArtinGaloisProofs.InducedConductorBound.nrm_im e h s) D D' hD' hI hyB
  have k := exponent_unique_of_expo hxA hind
  have hlq : lq y = f * lq x := by
    unfold lq; rw [hq, Nat.cast_pow, Real.log_pow]
  rw [hlq] at k
  obtain ⟨r1, r2⟩ := ranks V
  obtain ⟨r3, r4⟩ := ranks V'
  set i1 := Module.finrank ℂ V.inv
  set i2 := Module.finrank ℂ V.inertiaInvariantsKerMonodromy
  set j1 := Module.finrank ℂ V'.inv
  set j2 := Module.finrank ℂ V'.inertiaInvariantsKerMonodromy
  have k0 : ((A : ℝ) - (i1 - i2) - f * ((B + m * d') - (j1 - j2))) * lq x = 0 := by
    push_cast at k
    linear_combination k
  have k1 := (mul_eq_zero.1 k0).resolve_right (lq_pos x).ne'
  have kz : ((A : ℤ) - (i1 - i2) - f * ((B + m * d') - (j1 - j2)) : ℤ) = 0 := by
    have : (((A : ℤ) - (i1 - i2) - f * ((B + m * d') - (j1 - j2)) : ℤ) : ℝ) = 0 := by
      push_cast; linarith
    exact_mod_cast this
  rw [← hAe, ← hBe]
  have t1 : |(f : ℤ) * m * d'| = f * m * d'.natAbs := by
    rw [abs_mul, abs_mul, Int.abs_natCast, Int.abs_natCast, Int.abs_eq_natAbs]
  have t2 : (f : ℤ) * (j1 - j2) ≤ f * m := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (j1 : ℤ) ≤ m := by exact_mod_cast r4
    linarith
  have t3 : 0 ≤ (f : ℤ) * (j1 - j2) := by
    apply mul_nonneg (by positivity)
    have : (j2 : ℤ) ≤ j1 := by exact_mod_cast r3
    linarith
  have t4 : (i2 : ℤ) ≤ i1 := by exact_mod_cast r1
  have t5 : (i1 : ℤ) ≤ p := by exact_mod_cast r2
  have t6 := abs_le.1 (le_of_eq t1)
  rw [Int.natCast_natAbs] at t6
  have hX : ((A : ℤ) - f * B) = (i1 - i2) + f * m * d' - f * (j1 - j2) := by linear_combination kz
  have hab : |(A : ℤ) - f * B| ≤ ((p + f * m * (d'.natAbs + 1) : ℕ) : ℤ) := by
    rw [hX, abs_le]
    push_cast
    constructor <;> nlinarith
  have := Int.natCast_natAbs ((A : ℤ) - f * B)
  omega

end ArtinGaloisProofs.indB

theorem ArtinGalois.StepConductorPieces.induced_conductor_bound : ArtinGalois.StepConductorPieces.ConductorInduction := by
  unfold ArtinGalois.StepConductorPieces.ConductorInduction
  intro a ε r hL F K _ _ _ _ _ w e _ m p
  exact ArtinGaloisProofs.indB.main hL e (ArtinGaloisProofs.indB.q_pow (F := F) w) m p
