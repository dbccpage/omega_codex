import t06_verified

namespace EncounterPayoff

open WitnessedDifference.ChshRepairFloor
open WitnessedDifference.NoSignallingCore

/-- Read the DER-200 cell index in the four-argument game and marginal interface. -/
def joint (t : Nat → Int) (x y a b : Nat) : Int := t (8*x + 4*y + 2*a + b)

/-- Under uniform independent setting pairs, the rate is W/(4D). Compare it
    with n/d by cross multiplication, keeping both denominators positive. -/
def HasWinRate (D : Nat) (t : Nat → Int) (n : Int) (d : Nat) : Prop :=
  0 < D ∧ 0 < d ∧ (d : Int) * chshWinCount (joint t) = n * (4 * (D : Int))

/-- Twice the winning mass is the total mass plus the signed CHSH score. -/
theorem win_count_identity (D : Nat) (t : Nat → Int)
    (rows : ∀ c : Fin 4, ctxTotal t c.val = D) :
    2 * chshWinCount (joint t) = 4 * (D : Int) + score t := by
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have r3 := rows 3
  change t 0 + t 1 + t 2 + t 3 = D at r0
  change t 4 + t 5 + t 6 + t 7 = D at r1
  change t 8 + t 9 + t 10 + t 11 = D at r2
  change t 12 + t 13 + t 14 + t 15 = D at r3
  have two (f : Nat → Int) : sumRange 2 f = f 0 + f 1 := by
    change f 0 + (f 1 + 0) = f 0 + f 1
    rw [Int.add_zero]
  simp only [chshWinCount, two]
  change
    2 * ((((t 0 + 0) + (0 + t 3)) + ((t 4 + 0) + (0 + t 7))) +
         (((t 8 + 0) + (0 + t 11)) + ((0 + t 13) + (t 14 + 0)))) =
    4 * (D : Int) + (0 + 1*t 0 + (-1)*t 1 + (-1)*t 2 + 1*t 3 +
      1*t 4 + (-1)*t 5 + (-1)*t 6 + 1*t 7 + 1*t 8 + (-1)*t 9 + (-1)*t 10 + 1*t 11 +
      (-1)*t 12 + 1*t 13 + 1*t 14 + (-1)*t 15)
  omega

/-- For a positive common denominator D, (4D + score)/(8D) is 1/2 + S/8,
    where S = score/D. The frequency interpretation also uses nonnegative cells. -/
theorem uniform_payoff (D : Nat) (hD : 0 < D) (t : Nat → Int)
    (rows : ∀ c : Fin 4, ctxTotal t c.val = D) :
    HasWinRate D t (4 * (D : Int) + score t) (8 * D) := by
  have hi := win_count_identity D t rows
  refine ⟨hD, by omega, ?_⟩
  rw [← hi, Int.natCast_mul]
  change (4 * 2) * (D : Int) * _ = (2 * _) * (4 * _)
  ac_rfl

/-- All finite rational mixtures of local response assignments obey the action bound. -/
theorem local_payoff_bound (D : Nat) (hD : 0 < D) (t : Nat → Int) (hl : IsLocal D t) :
    0 < 4 * D ∧ chshWinCount (joint t) ≤ 3 * (D : Int) := by
  have count := win_count_identity D t (fun c => local_context_total D t hl c c.isLt)
  have bound := (local_score_bound D t hl).2
  exact ⟨by omega, by omega⟩

theorem resource_payoff : HasWinRate 20 T06Review.p 17 20 := by
  have h := win_count_identity 20 _ T06Review.probFacts.2.1
  rw [T06Review.tabScore] at h
  exact ⟨by decide, by decide, by omega⟩

/-- One and the same table realizes the Born weights, has positive normalized
    rows, obeys no-signalling and attains the stated action rate. -/
theorem realized_resource :
    ∃ t : Nat → Int,
      (∀ j : Fin 16, T06Review.raw40 j.val = 2 * t j.val) ∧
      (∀ j : Fin 16, 0 < t j.val) ∧ (∀ c : Fin 4, ctxTotal t c.val = 20) ∧
      NoSignalling 2 2 2 2 (joint t) ∧ HasWinRate 20 t 17 20 :=
  ⟨T06Review.p, T06Review.bornCells, T06Review.probFacts.1, T06Review.probFacts.2.1,
    T06Review.ns, resource_payoff⟩

theorem control_payoff :
    IsLocal 20 (marg T06Review.loc) ∧ HasWinRate 20 (marg T06Review.loc) 3 4 :=
  ⟨T06Review.upperL.1, by decide, by decide, by decide⟩

/-- Positive uniform single-wing counts on both resource and matched local control. -/
theorem matched_marginals :
    ∀ x y s : Fin 2,
      (aliceMarg 2 (joint T06Review.p) x y s = 10 ∧
        bobMarg 2 (joint T06Review.p) x y s = 10) ∧
      (aliceMarg 2 (joint (marg T06Review.loc)) x y s = 10 ∧
        bobMarg 2 (joint (marg T06Review.loc)) x y s = 10) := by
  have control : ∀ x y s : Fin 2,
      aliceMarg 2 (joint (marg T06Review.loc)) x y s = 10 ∧
      bobMarg 2 (joint (marg T06Review.loc)) x y s = 10 := by decide
  exact fun x y s => ⟨T06Review.probFacts.2.2 x y s, control x y s⟩

theorem no_signalling :
    NoSignalling 2 2 2 2 (joint T06Review.p) ∧
    NoSignalling 2 2 2 2 (joint (marg T06Review.loc)) :=
  ⟨T06Review.ns, checkNoSignalling_sound (by decide)⟩

theorem uniform_control :
    IsLocal 16 uniformT ∧ HasWinRate 16 uniformT 1 2 :=
  ⟨uniform_extension_not_matched.1, by decide, by decide, by decide⟩

/-- A policy that reverses just the crew's action bit. Every trial stays in the count. -/
theorem reversed_crew_payoff :
    chshWinCount (fun x y a b => T06Review.q x y (1 - a) b) = 12 := by decide

#print axioms win_count_identity
#print axioms uniform_payoff
#print axioms local_payoff_bound
#print axioms resource_payoff
#print axioms realized_resource
#print axioms control_payoff
#print axioms matched_marginals
#print axioms no_signalling
#print axioms uniform_control
#print axioms reversed_crew_payoff

end EncounterPayoff
