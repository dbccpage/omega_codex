namespace CoefficientCounter

-- Shift the lowest allowed exponent to zero. The upper endpoint is inclusive.
def Isolated (top target period : Nat) : Prop :=
  ∀ i, i ≤ top → i % period = target % period → i = target

theorem isolated_iff (top target period : Nat) (inside : target ≤ top) (positive : 0 < period) :
    Isolated top target period ↔ target < period ∧ top < target + period := by
  constructor
  · intro h
    have small := Nat.mod_lt target positive
    have same := h (target % period) (Nat.le_trans (Nat.mod_le _ _) inside) (Nat.mod_mod _ _)
    constructor
    · omega
    · by_cases bound : target + period ≤ top
      · have collision := h (target + period) bound (by simp)
        omega
      · omega
  · intro pair i bound same
    obtain ⟨left, right⟩ := pair
    rw [Nat.mod_eq_of_lt left] at same
    have division := Nat.mod_add_div i period
    by_cases first : i / period = 0
    · simp [first, same] at division
      omega
    · have cost := Nat.le_mul_of_pos_right period (Nat.zero_lt_of_ne_zero first)
      omega

-- Sum integer weights in a particular report, allowing several terms at one site.
def tally (report : Nat → Nat) (key : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (i, weight) :: rest =>
    (if report i = key then weight else 0) + tally report key rest

def Recovers (top target period : Nat) : Prop :=
  ∀ terms : List (Nat × Int), (∀ t ∈ terms, t.1 ≤ top) →
    tally (· % period) (target % period) terms = tally id target terms

theorem recovers_iff_isolated (top target period : Nat) :
    Recovers top target period ↔ Isolated top target period := by
  constructor
  · intro h i hi same
    have h1 := h [(i, 1)] (by simp [hi])
    by_cases eq : i = target
    · exact eq
    · simp [tally, same, eq] at h1
  · intro h terms
    induction terms with
    | nil => simp [tally]
    | cons t rest ih =>
      intro bounds
      obtain ⟨i, w⟩ := t
      have hi := bounds (i, w) (by simp)
      have eq : i % period = target % period ↔ i = target :=
        ⟨h i hi, fun e => congrArg (· % period) e⟩
      simp only [tally, eq, id_eq]
      rw [ih (fun u hu => bounds u (List.mem_cons_of_mem _ hu))]

theorem decoder_iff (top target period : Nat) (inside : target ≤ top) :
    (∃ decode : (Nat → Int) → Int, ∀ terms : List (Nat × Int),
      (∀ t ∈ terms, t.1 ≤ top) →
      decode (fun key => tally (· % period) key terms) = tally id target terms) ↔
    Isolated top target period := by
  constructor
  · rintro ⟨decode, correct⟩ i hi same
    by_cases eq : i = target
    · exact eq
    · have atI := correct [(i, 1)] (by simp [hi])
      have atTarget := correct [(target, 1)] (by simp [inside])
      have tables : (fun key => tally (· % period) key [(i, 1)]) =
          (fun key => tally (· % period) key [(target, 1)]) := by
        funext key
        simp only [tally, same]
      rw [tables, atTarget] at atI
      simp [tally, eq] at atI
  · intro isolated
    exact ⟨fun table => table (target % period),
      (recovers_iff_isolated top target period).mpr isolated⟩

theorem target_threshold (top target period : Nat) (inside : target ≤ top) (positive : 0 < period) :
    Recovers top target period ↔ max target (top - target) < period := by
  rw [recovers_iff_isolated, isolated_iff top target period inside positive, Nat.max_lt]
  constructor
  · rintro ⟨left, right⟩
    exact ⟨left, by omega⟩
  · rintro ⟨left, right⟩
    exact ⟨left, by omega⟩

theorem constant_threshold (span width : Nat) :
    Recovers (span + span) span (2 ^ width) ↔ span < 2 ^ width := by
  rw [target_threshold _ _ _ (by omega) (Nat.two_pow_pos _)]
  rw [Nat.add_sub_cancel_left, Nat.max_self]

theorem all_coefficients_threshold (top period : Nat) (positive : 0 < period) :
    (∀ t, t ≤ top → Recovers top t period) ↔ top < period := by
  constructor
  · intro h
    have := (target_threshold top 0 period (Nat.zero_le _) positive).mp (h 0 (Nat.zero_le _))
    simpa using this
  · intro bound t ht
    apply (target_threshold top t period ht positive).mpr
    exact Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt ht bound,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound⟩

end CoefficientCounter
