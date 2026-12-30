import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Subgroup IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem inertialCentralizingMap_fixes_pPowerRootOfUnity (st : ST) {X : Fr p} {N : Subfield X.T.KK} (md : X.IsModelOverPadicField N) (U : OpenSubgroup X.P) {B : Set (Qb p)} {σ : RingAut X.T.KK} (hσ : σ ∈ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B) {z : Qb p} {n : ℕ} (hz : z ^ p ^ n = 1) :
    σ (algebraMap _ _ z) = algebraMap _ _ z := (st p X U).1.elim fun s => fixes_pPowerRootOfUnity_of_commute_mod_kernel s (fun d _ => hσ.2.2 d) (fun d _ => (inv_mem_zc md hσ).2.2 d) hz
theorem ph_fixes_root_of_unity (st : ST) {X : Fr p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK} {c : MulAut X.P} (ph : IsTameInertialTrivialOnProP X N Φ c) {z : Qb p} {n : ℕ} (hz : z ^ p ^ n = 1) : Φ (algebraMap _ _ z) = algebraMap _ _ z :=
  inertialCentralizingMap_fixes_pPowerRootOfUnity st ph.1 ⊤ (B := ∅) ⟨ph.2.1.1, fun a h => ph.2.2.1 a (h.resolve_left id), fun d => ⟨d⁻¹ * c d, (kn_normal₂ ⊤).mem_comm (ph.2.2.2 d), by rw [mul_inv_cancel_left, ph.2.1.2.2.1]⟩⟩ hz
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
