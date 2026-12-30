import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecaySiegelSets
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
open NumberField MeasureTheory Set Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem cu_rt_of_central {φ : G K m → ℂ} (hφ : Cu φ) {a : G K m} (ha : ∀ x, a * x = x * a) : Cu (SymplecticTransfer.rt a φ) where
  cont := hφ.cont.comp (continuous_id.mul continuous_const)
  inv γ g := by show φ (rationalToAdelicGL₄ K _ γ * g * a) = φ (g * a); rw [mul_assoc, hφ.inv]
  cuspidalTranslate g' := by
    have : SymplecticTransfer.rt g' (SymplecticTransfer.rt a φ) = SymplecticTransfer.rt (g' * a) φ := funext fun x => by simp [SymplecticTransfer.rt, mul_assoc]
    rw [this]; exact hφ.cuspidalTranslate _

theorem fix_rightTranslate_of_central {φ : G K m → ℂ} {U : Subgroup (GF K m)} (hU : Fix U φ) {a : G K m} (ha : ∀ x, a * x = x * a) :
    Fix U (SymplecticTransfer.rt a φ) := fun u hu g => by
  show φ (g * ((1 : ArchimedeanGL₃ K m), u) * a) = φ (g * a)
  rw [mul_assoc, ← ha, ← mul_assoc, hU u hu]

theorem sem_rt_of_central {φ : G K m → ℂ} {k : ℕ} {B : ℝ} (hB : RightDerivativesBounded₂ k B φ) {a : G K m} (ha : ∀ x, a * x = x * a) :
    RightDerivativesBounded₂ k B (SymplecticTransfer.rt a φ) := fun i hi g => by
  have : lc (SymplecticTransfer.rt a φ) g = lc φ (g * a) := funext fun M => by
    show φ (g * (uI M, 1) * a) = φ (g * a * (uI M, 1))
    rw [mul_assoc, ← ha, ← mul_assoc]
  rw [this]; exact hB i hi _

theorem dd_eq_dd_pj (g : G K m) : dd g = dd (pj g).1 := by
  show mv (pj g).1 = mv (pj (pj g).1).1; rw [pj_eq_self_of_ad_eq_one (absDet_normOneProjection g)]
theorem dualHeight_normOneProjection (g : G K m) : dd' g = dd' (pj g).1 := by
  show mv (pj (iT g)).1 = mv (pj (iT (pj g).1)).1
  rw [pj_eq_self_of_ad_eq_one (show ad (iT (pj g).1) = 1 by rw [absDet_adelicInvTranspose, absDet_normOneProjection, inv_one]), pj_iT_fst]

theorem decay : Decay := fun K _ _ m U N hm hU => by
  obtain ⟨k, C, h⟩ := cuspidal_norm_le_on_normOne (K := K) hm U hU N
  refine ⟨k, C, fun φ B hφ hU' hB g => ?_⟩
  set a : G K m := scA (aI (tG g))
  have ha : ∀ x, a * x = x * a := fun x => adelicScalar_comm _ x
  have e : φ g = SymplecticTransfer.rt a φ (pj g).1 := by
    show φ g = φ ((pj g).1 * a)
    rw [← ha, adelicScalar_mul_normOneProj]
  rw [e, dd_eq_dd_pj g, dualHeight_normOneProjection g]
  exact h _ B (cu_rt_of_central hφ.toCu ha) (RankinSelbergTheory.A1.smoothFunction_rightTranslate hφ.sm a) (fix_rightTranslate_of_central hU' ha) (sem_rt_of_central hB ha) _ (absDet_normOneProjection g)

end RankinSelbergTheory.A2
