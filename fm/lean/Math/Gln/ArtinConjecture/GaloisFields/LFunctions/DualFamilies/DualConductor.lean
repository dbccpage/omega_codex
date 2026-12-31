import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.DualConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.WeilDeligneDuality
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.dualCond
open LocalCorrespondence LocalCorrespondence.LF

def measureDataInvChar {x : LF} (D : Ms x) : Ms x where
  ψ := D.ψ⁻¹
  cont := by
    have h : (⇑D.ψ⁻¹ : x.K → Circle) = fun y => D.ψ (-y) := funext fun y => AddChar.inv_apply D.ψ y
    rw [h]; exact D.cont.comp continuous_neg
  ne := inv_ne_one.mpr D.ne
  dx := D.dx
  haar := D.haar
  self := by
    have h : {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ⁻¹ (a * b) = 1} =
        {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      ext b; simp only [Set.mem_ofPred_eq, AddChar.inv_apply', inv_eq_one]
    rw [h]; exact D.self
  ϖ := D.ϖ
  unif := D.unif
  dk := D.dk
  haarK := D.haarK

theorem measureDataInvChar_psi {x : LF} (D : Ms x) : (measureDataInvChar D).ψ = D.ψ⁻¹ := rfl

theorem cond_inv {x : LF} (ψ : AddChar x.K Circle) (m : ℤ) :
    (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → ψ⁻¹ y = 1) ↔ (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → ψ y = 1) := by
  simp only [AddChar.inv_apply', inv_eq_one]

theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem shape {x : LF} (X Y : ℂ → ℂ) (c : ℕ) (b : ℂ) (hXY : ∀ s, X s * Y (1 - s) = 1)
    (hY : ∀ s, Y s = b * (x.q : ℂ) ^ (-((c : ℂ) * s))) :
    ∀ s, X s = (b⁻¹ * (x.q : ℂ) ^ (c : ℂ)) * (x.q : ℂ) ^ (-((c : ℂ) * s)) := by
  intro s
  have h1 := hXY s
  rw [hY] at h1
  have hb : b * (x.q : ℂ) ^ (-((c : ℂ) * (1 - s))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have hX : X s = (b * (x.q : ℂ) ^ (-((c : ℂ) * (1 - s))))⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [hX, mul_inv, ← Complex.cpow_neg, neg_neg, mul_assoc, ← Complex.cpow_add _ _ (q_ne x)]
  congr 2
  ring

def IsEpsilonExponent (ε : EpsilonFactorFunction) {x : LF} {n : ℕ} (W : WD x n) (c : ℕ) : Prop := ∃ (D : Ms x) (Φ : x.W) (b : ℂ),
  deg Φ = -1 ∧ (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
    ∀ s, W.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-((c : ℂ) * s))

theorem fwd {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) {x : LF} {n : ℕ} {V U : WD x n}
    (hU : V.IsDual U) (c : ℕ) (h : IsEpsilonExponent ε V c) : IsEpsilonExponent ε U c := by
  obtain ⟨D, Φ, b, hΦ, hc, hV⟩ := h
  refine ⟨measureDataInvChar D, Φ, b⁻¹ * (x.q : ℂ) ^ (c : ℂ), hΦ, fun m => (cond_inv D.ψ m).trans (hc m), ?_⟩
  refine shape (fun t => U.eps ε Φ D.ψ⁻¹ t) (fun s => V.eps ε Φ D.ψ s) c b (fun t => ?_) hV
  have e := ArtinGaloisProofs.SplitTateLocalConstantDuality.wdEpsDual hL hU hΦ D.ψ D.cont D.ne (1 - t)
  rw [sub_sub_cancel] at e
  simpa only [mul_comm] using e

theorem bwd {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) {x : LF} {n : ℕ} {V U : WD x n}
    (hU : V.IsDual U) (c : ℕ) (h : IsEpsilonExponent ε U c) : IsEpsilonExponent ε V c := by
  obtain ⟨D, Φ, b, hΦ, hc, hW⟩ := h
  refine ⟨measureDataInvChar D, Φ, b⁻¹ * (x.q : ℂ) ^ (c : ℂ), hΦ, fun m => (cond_inv D.ψ m).trans (hc m), ?_⟩
  refine shape (fun s => V.eps ε Φ D.ψ⁻¹ s) (fun t => U.eps ε Φ D.ψ t) c b (fun s => ?_) hW
  have e := ArtinGaloisProofs.SplitTateLocalConstantDuality.wdEpsDual hL hU hΦ D.ψ⁻¹ (measureDataInvChar D).cont (measureDataInvChar D).ne s
  rw [inv_inv] at e
  exact e

theorem aW_eq_of_isDual {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) {x : LF} {n : ℕ} {V U : WD x n}
    (hU : V.IsDual U) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  congr 1
  exact Set.ext fun c => ⟨fun h => bwd hL hU c h, fun h => fwd hL hU c h⟩

end ArtinGaloisProofs.dualCond

theorem ArtinGalois.DualConjugateEpsilonInputs.dualCondN_holds : ArtinGalois.DualConjugateEpsilonInputs.DualCondN := by
  unfold ArtinGalois.DualConjugateEpsilonInputs.DualCondN ArtinGalois.FamilyConductorBounds.DualCond
  intro _ a ε r hL x n V V' hV
  exact ArtinGaloisProofs.dualCond.aW_eq_of_isDual hL hV
