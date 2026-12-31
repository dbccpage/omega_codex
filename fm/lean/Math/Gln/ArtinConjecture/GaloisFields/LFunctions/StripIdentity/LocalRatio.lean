import Gln.ArtinConjecture.GaloisFields.LFunctions.StripIdentity.Measurability
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.StripIdentity
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.LocalEquality
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.ContragredientParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.DeterminantOne
import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.SplitPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StripRatioFactors
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity

theorem smul_unitary {N : ℕ} (z : ℂ) (hz : ‖z‖ = 1) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) : z • U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [star_smul, smul_mul_smul_comm, hU]
  have : star z * z = 1 := by
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.conj_mul', hz]; simp
  rw [this, one_smul]

theorem q_cast {k : Fld} [NumberField k] (w : RamanujanSelberg.Pl k) : (((LocalCorrespondence.lf w).q : ℕ) : ℂ) = ((RamanujanSelberg.q w : ℝ) : ℂ) := by
  simp [RamanujanSelberg.q, LocalCorrespondence.LF.q]

theorem q_pos {k : Fld} [NumberField k] (w : RamanujanSelberg.Pl k) : (0 : ℝ) < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero (by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem rank_le (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {R r : ℕ} (hr : r ≤ R) (c : Cf (base T) r) (b : Fin c.1) :
    (base T).rank (c.2.1 b) ≤ R :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans c.2.2.le).trans hr

theorem bd (hRB : RootBd) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {R r : ℕ} (hr : r ≤ R)
    (hSR : ∀ π : (base T).Form, (base T).rank ((base T).star π) = (base T).rank π) (c : Cf (base T) r)
    (v : RamanujanSelberg.Pl k) : ∀ b, ∀ w ∈ ({v, conjOf v, conjOf (conjOf v)} : Set (RamanujanSelberg.Pl k)),
      ∀ α ∈ roots (c.2.1 b).out.1 w + roots ((base T).star (c.2.1 b)).out.1 w,
        ‖α‖ ≤ (RamanujanSelberg.q w : ℝ) ^ ((1 : ℝ) / 2 - th R) := by
  intro b w _ α hα
  rcases Multiset.mem_add.1 hα with h | h
  · exact hRB k k' L K hS T R (c.2.1 b) (rank_le T hr c b) w α h
  · exact hRB k k' L K hS T R _ (by rw [hSR]; exact rank_le T hr c b) w α h

theorem ratio_split (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (v : (places k).V) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) (h : (places k).split v)
    (x : grp n ((places k).split v)) (u : ℂ) :
    ratio T Tw n gc i v π t (Function.update (1 : (W0 T Tw n gc).K) v x) u =
      localGammaNumerator T π t v.1 ((((W0 T Tw n gc).ζ i v : ℂ) • x.val.val).charpoly.roots) u *
        localGammaNumerator T π t (conjOf v.1) (((((W0 T Tw n gc).ζ i v : ℂ) • x.val.val).map (starRingEnd ℂ)).charpoly.roots) u /
      (localGammaDenominator T π t v.1 ((((W0 T Tw n gc).ζ i v : ℂ) • x.val.val).charpoly.roots) u *
        localGammaDenominator T π t (conjOf v.1) (((((W0 T Tw n gc).ζ i v : ℂ) • x.val.val).map (starRingEnd ℂ)).charpoly.roots) u) := by
  unfold ratio
  rw [if_pos h]
  rw [show (Function.update (1 : (W0 T Tw n gc).K) v x) v = x from Function.update_self _ _ _]
  rfl

theorem ratio_inert (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (v : (places k).V) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) (h : ¬ (places k).split v)
    (x : grp n ((places k).split v)) (u : ℂ) :
    ratio T Tw n gc i v π t (Function.update (1 : (W0 T Tw n gc).K) v x) u =
      localGammaNumerator T π t v.1 (x.val.val.charpoly.roots) u / localGammaDenominator T π t v.1 (x.val.val.charpoly.roots) u := by
  unfold ratio
  rw [if_neg h]
  rw [show (Function.update (1 : (W0 T Tw n gc).K) v x) v = x from Function.update_self _ _ _]
  rfl

end body

end ArtinGaloisProofs.StripRatioFactors
