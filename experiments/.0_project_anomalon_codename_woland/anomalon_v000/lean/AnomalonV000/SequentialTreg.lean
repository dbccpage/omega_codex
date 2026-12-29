import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.SequentialTreg

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only). Zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms, zero `native_decide`, zero `unsafe`.
Closes `GAP-04` (sequential Treg false-discovery control bounds beyond the single-point
rational check `fdpLeThreshold` in `OperadsAndAntibodies.lean`):
1. Exact `QFrac` sequential Treg automaton (`TregEvent`, `TregConfig`, `TregState`,
   `tregStep`, `runTreg`) mirroring `OperadTregSupervisor` semantics.
2. Invariants:
   - `treg_protected_never_downgraded`
   - `treg_downgrade_monotone` & `treg_frozen_after_downgrade`
   - `treg_replay_dedup_invariant`
   - `treg_active_fdp_le_tau`
   - `treg_stopping_overshoot_bound` (`fp / total ≤ tau + 1 / total` whenever `minSupp < totalSupp`)
3. Exact `QFrac` online `AlphaWealth` / e-value envelope:
   - `alpha_wealth_nonneg`
   - `alpha_wealth_fp_bound` (`phi * fp ≤ w0 + psi * tp` over arbitrary finite event streams)
-/

namespace AnomalonV000.SequentialTreg

open AnomalonV000.Core

/-! ## 1. Exact rational sequential Treg automaton (`F406` extended) -/

inductive TregEvent
  | tp
  | fp (subjectId : Nat)
  | ignored
  deriving DecidableEq, Repr

structure TregConfig where
  tau : QFrac
  tau_nonneg : 0 ≤ tau.num
  tau_le_one : QFrac.le tau QFrac.one
  minSupp : Nat
  minSupp_pos : 0 < minSupp
  protectedGate : Bool

structure TregState where
  fpCount : Nat
  totalSupp : Nat
  seenFpIds : List Nat
  downgraded : Bool
  deriving DecidableEq, Repr

def TregState.init : TregState :=
  ⟨0, 0, [], false⟩

def exceedsTau (fp total : Nat) (tau : QFrac) : Bool :=
  if h : 0 < total then
    decide (QFrac.lt tau (QFrac.mkPos (fp : Int) total h))
  else
    false

def tregStep (cfg : TregConfig) (st : TregState) (ev : TregEvent) : TregState :=
  if cfg.protectedGate || st.downgraded then st
  else
    match ev with
    | .ignored => st
    | .tp =>
      let tot' := st.totalSupp + 1
      let dg' := (cfg.minSupp ≤ tot') && exceedsTau st.fpCount tot' cfg.tau
      ⟨st.fpCount, tot', st.seenFpIds, dg'⟩
    | .fp sid =>
      if st.seenFpIds.contains sid then st
      else
        let fp' := st.fpCount + 1
        let tot' := st.totalSupp + 1
        let dg' := (cfg.minSupp ≤ tot') && exceedsTau fp' tot' cfg.tau
        ⟨fp', tot', sid :: st.seenFpIds, dg'⟩

def runTreg (cfg : TregConfig) (st : TregState) (es : List TregEvent) : TregState :=
  es.foldl (tregStep cfg) st

theorem runTreg_nil (cfg : TregConfig) (st : TregState) : runTreg cfg st [] = st := rfl
theorem runTreg_cons (cfg : TregConfig) (st : TregState) (ev : TregEvent) (es : List TregEvent) :
    runTreg cfg st (ev :: es) = runTreg cfg (tregStep cfg st ev) es := rfl

/-! ## 2. Exact sequential Treg invariants -/

theorem treg_protected_never_downgraded (cfg : TregConfig) (hProt : cfg.protectedGate = true)
    (st : TregState) (es : List TregEvent) :
    runTreg cfg st es = st := by
  induction es generalizing st with
  | nil => rfl
  | cons ev rest ih =>
    simp [runTreg_cons, tregStep, hProt, ih]

theorem treg_frozen_after_downgrade (cfg : TregConfig) (st : TregState)
    (hDg : st.downgraded = true) (es : List TregEvent) :
    runTreg cfg st es = st := by
  induction es generalizing st with
  | nil => rfl
  | cons ev rest ih =>
    simp [runTreg_cons, tregStep, hDg, ih]

theorem treg_downgrade_monotone (cfg : TregConfig) (st : TregState) (es : List TregEvent)
    (hDg : st.downgraded = true) :
    (runTreg cfg st es).downgraded = true := by
  rw [treg_frozen_after_downgrade cfg st hDg es, hDg]

theorem treg_replay_dedup_invariant (cfg : TregConfig) (st : TregState) (sid : Nat)
    (hSeen : st.seenFpIds.contains sid = true) :
    tregStep cfg st (.fp sid) = st := by
  unfold tregStep
  have hMem : sid ∈ st.seenFpIds := List.contains_iff_mem.mp hSeen
  cases h : cfg.protectedGate || st.downgraded
  · simp [hMem]
  · rfl

theorem treg_fp_le_total (cfg : TregConfig) (st : TregState) (es : List TregEvent)
    (h0 : st.fpCount ≤ st.totalSupp) :
    (runTreg cfg st es).fpCount ≤ (runTreg cfg st es).totalSupp := by
  induction es generalizing st with
  | nil => exact h0
  | cons ev rest ih =>
    apply ih
    unfold tregStep
    cases h : cfg.protectedGate || st.downgraded with
    | true => simp [h0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ev with
      | ignored => exact h0
      | tp => exact Nat.le_succ_of_le h0
      | fp sid =>
        by_cases hMem : sid ∈ st.seenFpIds
        · simp [hMem, h0]
        · simp [hMem, h0]

/-- Helper: `exceedsTau fp tot tau = false` implies `fp / tot ≤ tau`. -/
theorem not_exceedsTau_le {fp tot : Nat} {tau : QFrac} (hTot : 0 < tot)
    (h : exceedsTau fp tot tau = false) :
    QFrac.le (QFrac.mkPos (fp : Int) tot hTot) tau := by
  unfold exceedsTau at h
  simp only [hTot, ↓reduceDIte, decide_eq_false_iff_not] at h
  unfold QFrac.lt at h
  unfold QFrac.le
  omega

/-- (`GAP-04`) Active FDP invariant: whenever a run has reached `minSupp` and has NOT
    downgraded, its cumulative false-discovery proportion satisfies `fp / total ≤ tau`. -/
theorem treg_active_fdp_le_tau (cfg : TregConfig) (hUnprot : cfg.protectedGate = false)
    (st : TregState) (es : List TregEvent)
    (hInv : ¬ st.downgraded = true → cfg.minSupp ≤ st.totalSupp →
      exceedsTau st.fpCount st.totalSupp cfg.tau = false) :
    let fin := runTreg cfg st es
    fin.downgraded = false → (hMin : cfg.minSupp ≤ fin.totalSupp) →
      QFrac.le (QFrac.mkPos (fin.fpCount : Int) fin.totalSupp (Nat.lt_of_lt_of_le cfg.minSupp_pos hMin))
        cfg.tau := by
  have hStep : ∀ s ev,
      (¬ s.downgraded = true → cfg.minSupp ≤ s.totalSupp →
        exceedsTau s.fpCount s.totalSupp cfg.tau = false) →
      (¬ (tregStep cfg s ev).downgraded = true → cfg.minSupp ≤ (tregStep cfg s ev).totalSupp →
        exceedsTau (tregStep cfg s ev).fpCount (tregStep cfg s ev).totalSupp cfg.tau = false) := by
    intro s ev hS hNotDg hMin
    unfold tregStep at hNotDg hMin ⊢
    cases hDg : s.downgraded with
    | true => simp [hUnprot, hDg] at hNotDg
    | false =>
      simp only [hUnprot, hDg, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hNotDg hMin ⊢
      cases ev with
      | ignored => exact hS (by simp [hDg]) hMin
      | tp =>
        simp only [hMin, decide_true, Bool.true_and] at hNotDg
        simpa using hNotDg
      | fp sid =>
        cases hs : s.seenFpIds.contains sid with
        | true =>
          simp only [hs, ↓reduceIte] at hNotDg hMin ⊢
          exact hS (by simp [hDg]) hMin
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hNotDg hMin ⊢
          simp only [hMin, decide_true, Bool.true_and] at hNotDg
          simpa using hNotDg
  have hAll : ∀ (es' : List TregEvent) (s : TregState),
      (¬ s.downgraded = true → cfg.minSupp ≤ s.totalSupp →
        exceedsTau s.fpCount s.totalSupp cfg.tau = false) →
      (¬ (runTreg cfg s es').downgraded = true → cfg.minSupp ≤ (runTreg cfg s es').totalSupp →
        exceedsTau (runTreg cfg s es').fpCount (runTreg cfg s es').totalSupp cfg.tau = false) := by
    intro es'
    induction es' with
    | nil => intro s hs; exact hs
    | cons ev rest ih => intro s hs; exact ih (tregStep cfg s ev) (hStep s ev hs)
  intro fin hF hMin
  have hEx := hAll es st hInv (by rw [show (runTreg cfg st es).downgraded = false from hF]; exact Bool.false_ne_true) hMin
  exact not_exceedsTau_le (Nat.lt_of_lt_of_le cfg.minSupp_pos hMin) hEx

/-- Helper: integer bound `(a + 1) * d ≤ n * t + d` from `a * d ≤ n * (t - 1)` and `0 ≤ n`. -/
private theorem int_overshoot_key (a t n d : Int) (hn : 0 ≤ n)
    (h : a * d ≤ n * (t - 1)) : (a + 1) * d ≤ n * t + d := by
  have h1 : n * (t - 1) = n * t - n := by rw [Int.mul_sub, Int.mul_one]
  have h2 : (a + 1) * d = a * d + d := by rw [Int.add_mul, Int.one_mul]
  omega

/-- Exact arithmetic overshoot lemma: if `(fp - 1) / (tot - 1) ≤ tau` with `0 ≤ tau`,
    `fp ≥ 1`, `tot ≥ 2`, then `fp / tot ≤ tau + 1 / tot`. -/
theorem overshoot_arith {fp tot : Nat} {tau : QFrac}
    (hFp : 1 ≤ fp) (hTot : 2 ≤ tot) (hTauNonneg : 0 ≤ tau.num)
    (hPrev : QFrac.le (QFrac.mkPos ((fp - 1 : Nat) : Int) (tot - 1) (by omega)) tau) :
    QFrac.le (QFrac.mkPos (fp : Int) tot (by omega))
      (QFrac.add tau (QFrac.mkPos 1 tot (by omega))) := by
  change (fp : Int) * ((tau.den * tot : Nat) : Int) ≤
    (tau.num * (tot : Int) + 1 * (tau.den : Int)) * (tot : Int)
  change ((fp - 1 : Nat) : Int) * (tau.den : Int) ≤ tau.num * ((tot - 1 : Nat) : Int) at hPrev
  have hfpCast : ((fp - 1 : Nat) : Int) = (fp : Int) - 1 := by omega
  have htotCast : ((tot - 1 : Nat) : Int) = (tot : Int) - 1 := by omega
  rw [hfpCast, htotCast] at hPrev
  have hKey : (fp : Int) * (tau.den : Int) ≤ tau.num * (tot : Int) + (tau.den : Int) := by
    have hk := int_overshoot_key ((fp : Int) - 1) (tot : Int) tau.num (tau.den : Int) hTauNonneg hPrev
    have hEq : ((fp : Int) - 1 + 1) * (tau.den : Int) = (fp : Int) * (tau.den : Int) := by
      congr 1; omega
    rwa [hEq] at hk
  have hRHS : (tau.num * (tot : Int) + 1 * (tau.den : Int)) * (tot : Int) =
      (tau.num * (tot : Int) + (tau.den : Int)) * (tot : Int) := by
    simp [Int.one_mul]
  have hLHS : (fp : Int) * ((tau.den * tot : Nat) : Int) =
      ((fp : Int) * (tau.den : Int)) * (tot : Int) := by
    rw [Int.natCast_mul, Int.mul_assoc]
  rw [hLHS, hRHS]
  exact Int.mul_le_mul_of_nonneg_right hKey (Int.natCast_nonneg tot)

/-- (`GAP-04`) Exact stopping-time overshoot bound: for ANY unprotected Treg run starting
    from `TregState.init`, if the run stops with `minSupp < totalSupp`, its cumulative FDP
    exceeds `tau` by at most `1 / totalSupp`. -/
theorem treg_stopping_overshoot_bound (cfg : TregConfig) (hUnprot : cfg.protectedGate = false)
    (es : List TregEvent) :
    let fin := runTreg cfg TregState.init es
    (hGt : cfg.minSupp < fin.totalSupp) →
    QFrac.le (QFrac.mkPos (fin.fpCount : Int) fin.totalSupp (Nat.lt_trans cfg.minSupp_pos hGt))
      (QFrac.add cfg.tau (QFrac.mkPos 1 fin.totalSupp (Nat.lt_trans cfg.minSupp_pos hGt))) := by
  have hInv : ∀ (es' : List TregEvent) (s : TregState),
      (¬ s.downgraded = true → cfg.minSupp ≤ s.totalSupp →
        exceedsTau s.fpCount s.totalSupp cfg.tau = false) →
      ((hGt : cfg.minSupp < s.totalSupp) →
        QFrac.le (QFrac.mkPos (s.fpCount : Int) s.totalSupp (Nat.lt_trans cfg.minSupp_pos hGt))
          (QFrac.add cfg.tau (QFrac.mkPos 1 s.totalSupp (Nat.lt_trans cfg.minSupp_pos hGt)))) →
      (hGt : cfg.minSupp < (runTreg cfg s es').totalSupp) →
      QFrac.le (QFrac.mkPos ((runTreg cfg s es').fpCount : Int) (runTreg cfg s es').totalSupp
          (Nat.lt_trans cfg.minSupp_pos hGt))
        (QFrac.add cfg.tau (QFrac.mkPos 1 (runTreg cfg s es').totalSupp
          (Nat.lt_trans cfg.minSupp_pos hGt))) := by
    intro es'
    induction es' with
    | nil => intro s _ hOver hGt; exact hOver hGt
    | cons ev rest ih =>
      intro s hActive hOver hGt
      let s' := tregStep cfg s ev
      have hActive' : ¬ s'.downgraded = true → cfg.minSupp ≤ s'.totalSupp →
          exceedsTau s'.fpCount s'.totalSupp cfg.tau = false := by
        intro hND hMin
        unfold s' tregStep at hND hMin ⊢
        cases hDg : s.downgraded with
        | true => simp [hUnprot, hDg] at hND
        | false =>
          simp only [hUnprot, hDg, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hND hMin ⊢
          cases ev with
          | ignored => exact hActive (by simp [hDg]) hMin
          | tp =>
            simp only [hMin, decide_true, Bool.true_and] at hND
            simpa using hND
          | fp sid =>
            by_cases hMem : sid ∈ s.seenFpIds
            · have hs : s.seenFpIds.contains sid = true := List.contains_iff_mem.mpr hMem
              simp only [hs, ↓reduceIte] at hND hMin ⊢
              exact hActive (by simp [hDg]) hMin
            · have hs : s.seenFpIds.contains sid = false := by
                cases hc : s.seenFpIds.contains sid with
                | false => rfl
                | true => exact absurd (List.contains_iff_mem.mp hc) hMem
              simp only [hs, Bool.false_eq_true, ↓reduceIte] at hND hMin ⊢
              simp only [hMin, decide_true, Bool.true_and] at hND
              simpa using hND
      have hOver' : (hGt' : cfg.minSupp < s'.totalSupp) →
          QFrac.le (QFrac.mkPos (s'.fpCount : Int) s'.totalSupp (Nat.lt_trans cfg.minSupp_pos hGt'))
            (QFrac.add cfg.tau (QFrac.mkPos 1 s'.totalSupp (Nat.lt_trans cfg.minSupp_pos hGt'))) := by
        intro hGt'
        dsimp only [s'] at hGt' ⊢
        cases hDg : s.downgraded with
        | true =>
          have hEq : tregStep cfg s ev = s := by unfold tregStep; simp [hUnprot, hDg]
          simp only [hEq] at hGt' ⊢
          exact hOver hGt'
        | false =>
          cases ev with
          | ignored =>
            have hEq : tregStep cfg s .ignored = s := by unfold tregStep; simp [hUnprot, hDg]
            simp only [hEq] at hGt' ⊢
            exact hOver hGt'
          | tp =>
            have hEq : tregStep cfg s .tp =
                ⟨s.fpCount, s.totalSupp + 1, s.seenFpIds,
                  (cfg.minSupp ≤ s.totalSupp + 1) && exceedsTau s.fpCount (s.totalSupp + 1) cfg.tau⟩ := by
              unfold tregStep; simp [hUnprot, hDg]
            simp only [hEq] at hGt' ⊢
            have hMinS : cfg.minSupp ≤ s.totalSupp := by omega
            have hPrev := not_exceedsTau_le (Nat.lt_of_lt_of_le cfg.minSupp_pos hMinS)
              (hActive (by simp [hDg]) hMinS)
            change (s.fpCount : Int) * (cfg.tau.den : Int) ≤ cfg.tau.num * (s.totalSupp : Int) at hPrev
            change (s.fpCount : Int) * ((cfg.tau.den * (s.totalSupp + 1) : Nat) : Int) ≤
              (cfg.tau.num * ((s.totalSupp + 1 : Nat) : Int) + 1 * (cfg.tau.den : Int)) *
              ((s.totalSupp + 1 : Nat) : Int)
            have h1 : (s.fpCount : Int) * (cfg.tau.den : Int) ≤
                cfg.tau.num * ((s.totalSupp + 1 : Nat) : Int) := by
              have hStep := Int.mul_le_mul_of_nonneg_left
                (show (s.totalSupp : Int) ≤ ((s.totalSupp + 1 : Nat) : Int) by omega)
                cfg.tau_nonneg
              omega
            have h2 : (s.fpCount : Int) * (cfg.tau.den : Int) ≤
                cfg.tau.num * ((s.totalSupp + 1 : Nat) : Int) + (cfg.tau.den : Int) := by
              have hd := Int.natCast_nonneg cfg.tau.den
              omega
            have hL : (s.fpCount : Int) * ((cfg.tau.den * (s.totalSupp + 1) : Nat) : Int) =
                ((s.fpCount : Int) * (cfg.tau.den : Int)) * ((s.totalSupp + 1 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.mul_assoc]
            have hR : (cfg.tau.num * ((s.totalSupp + 1 : Nat) : Int) + 1 * (cfg.tau.den : Int)) *
                ((s.totalSupp + 1 : Nat) : Int) =
                (cfg.tau.num * ((s.totalSupp + 1 : Nat) : Int) + (cfg.tau.den : Int)) *
                ((s.totalSupp + 1 : Nat) : Int) := by
              simp [Int.one_mul]
            rw [hL, hR]
            exact Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg _)
          | fp sid =>
            by_cases hMem : sid ∈ s.seenFpIds
            · have hEq : tregStep cfg s (.fp sid) = s := by
                unfold tregStep; simp [hUnprot, hDg, hMem]
              simp only [hEq] at hGt' ⊢
              exact hOver hGt'
            · have hEq : tregStep cfg s (.fp sid) =
                  ⟨s.fpCount + 1, s.totalSupp + 1, sid :: s.seenFpIds,
                    (cfg.minSupp ≤ s.totalSupp + 1) && exceedsTau (s.fpCount + 1) (s.totalSupp + 1) cfg.tau⟩ := by
                unfold tregStep; simp [hUnprot, hDg, hMem]
              simp only [hEq] at hGt' ⊢
              have hMinS : cfg.minSupp ≤ s.totalSupp := by omega
              have hPrev := not_exceedsTau_le (Nat.lt_of_lt_of_le cfg.minSupp_pos hMinS)
                (hActive (by simp [hDg]) hMinS)
              have hPos := cfg.minSupp_pos
              exact overshoot_arith (fp := s.fpCount + 1) (tot := s.totalSupp + 1)
                (by omega) (by omega) cfg.tau_nonneg (by simpa using hPrev)
      exact ih s' hActive' hOver' hGt
  exact hInv es TregState.init
    (fun _ hMin => by have := cfg.minSupp_pos; change cfg.minSupp ≤ 0 at hMin; omega)
    (fun hGt => by have := cfg.minSupp_pos; change cfg.minSupp < 0 at hGt; omega)

/-! ## 3. Exact rational online Alpha-Wealth / e-value envelope -/

structure AlphaWealthConfig where
  w0 : QFrac
  w0_nonneg : 0 ≤ w0.num
  phi : QFrac
  phi_pos : 0 < phi.num
  psi : QFrac
  psi_nonneg : 0 ≤ psi.num

structure AlphaWealthState where
  wealth : QFrac
  tpCount : Nat
  fpCount : Nat

def QFrac.sub (a b : QFrac) : QFrac :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def awStep (cfg : AlphaWealthConfig) (st : AlphaWealthState) (ev : TregEvent) : AlphaWealthState :=
  if decide (QFrac.le cfg.phi st.wealth) then
    match ev with
    | .ignored => st
    | .tp => ⟨QFrac.add st.wealth cfg.psi, st.tpCount + 1, st.fpCount⟩
    | .fp _ => ⟨QFrac.sub st.wealth cfg.phi, st.tpCount, st.fpCount + 1⟩
  else
    st

def runAW (cfg : AlphaWealthConfig) (es : List TregEvent) : AlphaWealthState :=
  es.foldl (awStep cfg) ⟨cfg.w0, 0, 0⟩

theorem awStep_conservation (cfg : AlphaWealthConfig) (st : AlphaWealthState) (ev : TregEvent) :
    QFrac.eqv (QFrac.add st.wealth (QFrac.mul cfg.phi (QFrac.ofInt st.fpCount)))
              (QFrac.add cfg.w0 (QFrac.mul cfg.psi (QFrac.ofInt st.tpCount))) →
    QFrac.eqv (QFrac.add (awStep cfg st ev).wealth (QFrac.mul cfg.phi (QFrac.ofInt (awStep cfg st ev).fpCount)))
              (QFrac.add cfg.w0 (QFrac.mul cfg.psi (QFrac.ofInt (awStep cfg st ev).tpCount))) := by
  intro hCons
  unfold awStep
  by_cases hEn : QFrac.le cfg.phi st.wealth
  · simp only [hEn, decide_true, ↓reduceIte]
    cases ev with
    | ignored => exact hCons
    | tp =>
      have hL :
          ((st.wealth.num * (cfg.psi.den : Int) + cfg.psi.num * (st.wealth.den : Int)) * (cfg.phi.den : Int) +
            cfg.phi.num * (st.fpCount : Int) * ((st.wealth.den * cfg.psi.den : Nat) : Int)) =
          (cfg.psi.den : Int) *
            (st.wealth.num * (cfg.phi.den : Int) +
              cfg.phi.num * (st.fpCount : Int) * (st.wealth.den : Int)) +
            cfg.psi.num * ((st.wealth.den : Int) * (cfg.phi.den : Int)) := by
        simp [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      unfold QFrac.eqv QFrac.add QFrac.mul QFrac.ofInt at hCons ⊢
      dsimp only at hCons ⊢
      simp only [Int.natCast_mul, Int.mul_one, Int.natCast_one, Int.natCast_add] at hCons ⊢
      calc _ = ((cfg.psi.den : Int) *
                (st.wealth.num * (cfg.phi.den : Int) +
                  cfg.phi.num * (st.fpCount : Int) * (st.wealth.den : Int)) +
                cfg.psi.num * ((st.wealth.den : Int) * (cfg.phi.den : Int))) *
                ((cfg.w0.den : Int) * (cfg.psi.den : Int)) := by
              congr 1
        _ = (cfg.psi.den : Int) *
              ((st.wealth.num * (cfg.phi.den : Int) +
                cfg.phi.num * (st.fpCount : Int) * (st.wealth.den : Int)) *
                ((cfg.w0.den : Int) * (cfg.psi.den : Int))) +
              cfg.psi.num * (cfg.w0.den : Int) *
              ((st.wealth.den : Int) * (cfg.psi.den : Int) * (cfg.phi.den : Int)) := by
              simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (cfg.psi.den : Int) *
              ((cfg.w0.num * (cfg.psi.den : Int) +
                cfg.psi.num * (st.tpCount : Int) * (cfg.w0.den : Int)) *
                ((st.wealth.den : Int) * (cfg.phi.den : Int))) +
              cfg.psi.num * (cfg.w0.den : Int) *
              ((st.wealth.den : Int) * (cfg.psi.den : Int) * (cfg.phi.den : Int)) := by
              rw [hCons]
        _ = _ := by
              simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.add_assoc]
    | fp _ =>
      have hEqLHS :
          ((st.wealth.num * (cfg.phi.den : Int) - cfg.phi.num * (st.wealth.den : Int)) *
              (cfg.phi.den : Int) +
            cfg.phi.num * ((st.fpCount : Int) + 1) * ((st.wealth.den : Int) * (cfg.phi.den : Int))) =
          (cfg.phi.den : Int) *
            (st.wealth.num * (cfg.phi.den : Int) +
              cfg.phi.num * (st.fpCount : Int) * (st.wealth.den : Int)) := by
        simp [Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      unfold QFrac.eqv QFrac.add QFrac.mul QFrac.ofInt at hCons ⊢
      unfold QFrac.sub
      dsimp only at hCons ⊢
      simp only [Int.natCast_mul, Int.mul_one, Int.natCast_one, Int.natCast_add] at hCons ⊢
      calc _ = ((cfg.phi.den : Int) *
                (st.wealth.num * (cfg.phi.den : Int) +
                  cfg.phi.num * (st.fpCount : Int) * (st.wealth.den : Int))) *
                ((cfg.w0.den : Int) * (cfg.psi.den : Int)) := by
              congr 1
        _ = (cfg.phi.den : Int) *
                ((st.wealth.num * (cfg.phi.den : Int) +
                  cfg.phi.num * (st.fpCount : Int) * (st.wealth.den : Int)) *
                  ((cfg.w0.den : Int) * (cfg.psi.den : Int))) := by
              rw [Int.mul_assoc]
        _ = (cfg.phi.den : Int) *
                ((cfg.w0.num * (cfg.psi.den : Int) +
                  cfg.psi.num * (st.tpCount : Int) * (cfg.w0.den : Int)) *
                  ((st.wealth.den : Int) * (cfg.phi.den : Int))) := by
              rw [hCons]
        _ = _ := by
              simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · simp [hEn, hCons]

theorem alpha_wealth_nonneg (cfg : AlphaWealthConfig) (es : List TregEvent) :
    0 ≤ (runAW cfg es).wealth.num := by
  have hInv : ∀ (es' : List TregEvent) (st : AlphaWealthState),
      0 ≤ st.wealth.num → 0 ≤ (es'.foldl (awStep cfg) st).wealth.num := by
    intro es'
    induction es' with
    | nil => intro st h; exact h
    | cons ev rest ih =>
      intro st h
      apply ih
      unfold awStep
      by_cases hEn : QFrac.le cfg.phi st.wealth
      · simp only [hEn, decide_true, ↓reduceIte]
        cases ev with
        | ignored => exact h
        | tp =>
          change 0 ≤ st.wealth.num * (cfg.psi.den : Int) + cfg.psi.num * (st.wealth.den : Int)
          exact Int.add_nonneg
            (Int.mul_nonneg h (Int.natCast_nonneg _))
            (Int.mul_nonneg cfg.psi_nonneg (Int.natCast_nonneg _))
        | fp _ =>
          unfold QFrac.le at hEn
          change 0 ≤ st.wealth.num * (cfg.phi.den : Int) - cfg.phi.num * (st.wealth.den : Int)
          omega
      · simp [hEn, h]
  exact hInv es ⟨cfg.w0, 0, 0⟩ cfg.w0_nonneg

/-- (`GAP-04`) Exact online Alpha-Wealth false-discovery bound: for any finite event stream,
    `phi * fpCount ≤ w0 + psi * tpCount`. -/
theorem alpha_wealth_fp_bound (cfg : AlphaWealthConfig) (es : List TregEvent) :
    let fin := runAW cfg es
    QFrac.le (QFrac.mul cfg.phi (QFrac.ofInt fin.fpCount))
             (QFrac.add cfg.w0 (QFrac.mul cfg.psi (QFrac.ofInt fin.tpCount))) := by
  have hCons : ∀ (es' : List TregEvent) (st : AlphaWealthState),
      QFrac.eqv (QFrac.add st.wealth (QFrac.mul cfg.phi (QFrac.ofInt st.fpCount)))
                (QFrac.add cfg.w0 (QFrac.mul cfg.psi (QFrac.ofInt st.tpCount))) →
      QFrac.eqv (QFrac.add (es'.foldl (awStep cfg) st).wealth
                  (QFrac.mul cfg.phi (QFrac.ofInt (es'.foldl (awStep cfg) st).fpCount)))
                (QFrac.add cfg.w0 (QFrac.mul cfg.psi (QFrac.ofInt (es'.foldl (awStep cfg) st).tpCount))) := by
    intro es'
    induction es' with
    | nil => intro st h; exact h
    | cons ev rest ih => intro st h; exact ih (awStep cfg st ev) (awStep_conservation cfg st ev h)
  have h0 : QFrac.eqv (QFrac.add cfg.w0 (QFrac.mul cfg.phi (QFrac.ofInt 0)))
                      (QFrac.add cfg.w0 (QFrac.mul cfg.psi (QFrac.ofInt 0))) := by
    unfold QFrac.eqv QFrac.add QFrac.mul QFrac.ofInt
    dsimp only
    simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hEq := hCons es ⟨cfg.w0, 0, 0⟩ h0
  have hNN := alpha_wealth_nonneg cfg es
  intro fin
  change QFrac.eqv (QFrac.add fin.wealth (QFrac.mul cfg.phi (QFrac.ofInt fin.fpCount)))
                   (QFrac.add cfg.w0 (QFrac.mul cfg.psi (QFrac.ofInt fin.tpCount))) at hEq
  change 0 ≤ fin.wealth.num at hNN
  unfold QFrac.eqv QFrac.add QFrac.mul QFrac.ofInt at hEq
  unfold QFrac.le QFrac.add QFrac.mul QFrac.ofInt
  dsimp only at hEq ⊢
  have hDrop :
      (cfg.phi.num * (fin.fpCount : Int)) * (fin.wealth.den : Int) ≤
      fin.wealth.num * ((cfg.phi.den : Int) * 1) +
      (cfg.phi.num * (fin.fpCount : Int)) * (fin.wealth.den : Int) := by
    have : 0 ≤ fin.wealth.num * ((cfg.phi.den : Int) * 1) :=
      Int.mul_nonneg hNN (by simp [Int.natCast_nonneg])
    omega
  have hWPos : (0 : Int) < (fin.wealth.den : Int) := Int.natCast_pos.mpr fin.wealth.den_pos
  have hL : (fin.wealth.den : Int) *
      ((cfg.phi.num * (fin.fpCount : Int)) * ((cfg.w0.den * (cfg.psi.den * 1) : Nat) : Int)) =
      ((cfg.phi.num * (fin.fpCount : Int)) * (fin.wealth.den : Int)) *
        ((cfg.w0.den * (cfg.psi.den * 1) : Nat) : Int) := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : (fin.wealth.den : Int) *
      ((cfg.w0.num * ((cfg.psi.den * 1 : Nat) : Int) +
        (cfg.psi.num * (fin.tpCount : Int)) * (cfg.w0.den : Int)) *
        ((cfg.phi.den * 1 : Nat) : Int)) =
      ((cfg.w0.num * ((cfg.psi.den * 1 : Nat) : Int) +
        (cfg.psi.num * (fin.tpCount : Int)) * (cfg.w0.den : Int)) *
        ((fin.wealth.den * (cfg.phi.den * 1) : Nat) : Int)) := by
    simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hDrop' :
      ((cfg.phi.num * (fin.fpCount : Int)) * (fin.wealth.den : Int)) *
        ((cfg.w0.den * (cfg.psi.den * 1) : Nat) : Int) ≤
      (fin.wealth.num * ((cfg.phi.den * 1 : Nat) : Int) +
        (cfg.phi.num * (fin.fpCount : Int)) * (fin.wealth.den : Int)) *
        ((cfg.w0.den * (cfg.psi.den * 1) : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right hDrop (Int.natCast_nonneg _)
  have hScaled :
      ((cfg.phi.num * (fin.fpCount : Int)) * (fin.wealth.den : Int)) *
        ((cfg.w0.den * (cfg.psi.den * 1) : Nat) : Int) ≤
      ((cfg.w0.num * ((cfg.psi.den * 1 : Nat) : Int) +
        (cfg.psi.num * (fin.tpCount : Int)) * (cfg.w0.den : Int)) *
        ((fin.wealth.den * (cfg.phi.den * 1) : Nat) : Int)) :=
    hEq ▸ hDrop'
  rw [← hL, ← hR] at hScaled
  exact Int.le_of_mul_le_mul_left hScaled hWPos

/-- A stopping rule can choose any finite prefix. For an ensemble of
active, sufficiently supported runs, bound the exact mean FDP by tau.
Repeated runs encode integer probability weights. Empty sums use 0/1. -/
def fdpTerm (s : TregState) : QFrac :=
  if h : 0 < s.totalSupp then QFrac.mkPos s.fpCount s.totalSupp h else QFrac.zero

def fdpSum (cfg : TregConfig) : List (List TregEvent) → QFrac
  | [] => QFrac.zero
  | es :: rest => QFrac.add (fdpTerm (runTreg cfg TregState.init es)) (fdpSum cfg rest)

theorem finite_active_fdr (cfg : TregConfig) (hu : cfg.protectedGate = false)
    (runs : List (List TregEvent))
    (ha : ∀ es ∈ runs, let s := runTreg cfg TregState.init es
                       s.downgraded = false ∧ cfg.minSupp ≤ s.totalSupp) :
    let total := fdpSum cfg runs
    total.num * cfg.tau.den ≤ cfg.tau.num * (runs.length : Int) * total.den := by
  induction runs with
  | nil => simp [fdpSum, QFrac.zero, QFrac.ofInt]
  | cons es xs ih =>
    let s := runTreg cfg TregState.init es
    have h : s.downgraded = false ∧ cfg.minSupp ≤ s.totalSupp := ha es (by simp)
    have hp := Nat.lt_of_lt_of_le cfg.minSupp_pos h.2
    have hf : QFrac.le (fdpTerm s) cfg.tau := by
      rw [fdpTerm, dite_eq_left hp]
      exact treg_active_fdp_le_tau cfg hu _ es
        (by intro _ hmin; exact absurd hmin (Nat.not_le.mpr cfg.minSupp_pos)) h.1 h.2
    have hr := ih (fun ys hy => ha ys (List.mem_cons_of_mem _ hy))
    let x := fdpTerm s
    let y := fdpSum cfg xs
    have hl := Int.mul_le_mul_of_nonneg_right hf (Int.natCast_nonneg y.den)
    have ht := Int.mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg x.den)
    change (QFrac.add x y).num * cfg.tau.den ≤
      cfg.tau.num * ((es :: xs).length : Int) * (QFrac.add x y).den
    simp only [QFrac.add, List.length_cons, Int.natCast_add, Int.natCast_one, Int.natCast_mul]
    grind

/-- At the first support check, all observations can be false positives.
The strict support inequality in the overshoot theorem matters. -/
theorem initial_support_counterexample :
    let cfg : TregConfig := ⟨QFrac.zero, by decide, by decide, 2, by decide, false⟩
    let s := runTreg cfg TregState.init [.fp 1, .fp 2]
    s.downgraded = true ∧ s.totalSupp = 2 ∧ s.fpCount = 2 ∧
      QFrac.lt (QFrac.mkPos 1 2) (fdpTerm s) := by decide

end AnomalonV000.SequentialTreg
