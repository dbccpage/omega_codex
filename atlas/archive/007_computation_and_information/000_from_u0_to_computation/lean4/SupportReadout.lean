namespace ComputationReview.SupportReadout

-- k of d equiprobable tickets accept. The observer sees which outputs occur.
def support (d k : Nat) : Bool × Bool := (decide (k < d), decide (0 < k))

theorem interior_support (d k : Nat) (pos : 0 < k) (lt : k < d) :
    support d k = (true, true) := by simp [support, pos, lt]

-- The estimate m represents m/(2*d). The bound r represents r/(2*d).
def Covers (m r k : Nat) : Prop := m ≤ 2*k + r ∧ 2*k ≤ m + r

theorem endpoint_lower_bound (d m r : Nat) (hd : 2 ≤ d)
    (left : Covers m r 1) (right : Covers m r (d-1)) : d-2 ≤ r := by
  obtain ⟨hl, _⟩ := left
  obtain ⟨_, hr⟩ := right
  omega

theorem midpoint_covers (d k : Nat) (pos : 0 < k) (lt : k < d) :
    Covers d (d-2) k := by constructor <;> omega

theorem support_estimator_optimal (d r : Nat) (hd : 2 ≤ d) :
    (∃ estimate : Bool × Bool → Nat,
        ∀ k, 0 < k → k < d → Covers (estimate (support d k)) r k) ↔ d-2 ≤ r := by
  constructor
  · rintro ⟨estimate, works⟩
    have left := works 1 (by omega) (by omega)
    have right := works (d-1) (by omega) (by omega)
    rw [interior_support d 1 (by omega) (by omega)] at left
    rw [interior_support d (d-1) (by omega) (by omega)] at right
    exact endpoint_lower_bound d _ r hd left right
  · intro hr
    refine ⟨fun _ => d, ?_⟩
    intro k pos lt
    change Covers d r k
    obtain ⟨hl, hu⟩ := midpoint_covers d k pos lt
    constructor <;> omega

def estimateMass (d : Nat) : Bool × Bool → Nat
  | (_, false) => 0
  | (false, true) => 2*d
  | (true, true) => d

theorem all_allocations_optimal (d r : Nat) (hd : 2 ≤ d) :
    (∃ estimate : Bool × Bool → Nat,
        ∀ k, k ≤ d → Covers (estimate (support d k)) r k) ↔ d-2 ≤ r := by
  constructor
  · rintro ⟨estimate, works⟩
    exact (support_estimator_optimal d r hd).mp
      ⟨estimate, fun k _ lt => works k (Nat.le_of_lt lt)⟩
  · intro radius
    refine ⟨estimateMass d, ?_⟩
    intro k hk
    by_cases hzero : k = 0
    · subst k
      simp [support, estimateMass, Covers]
    · by_cases hfull : k = d
      · subst k
        have pos : 0 < d := by omega
        simp [support, estimateMass, Covers, pos]
      · have pos : 0 < k := by omega
        have lt : k < d := by omega
        rw [interior_support d k pos lt]
        change Covers d r k
        obtain ⟨hl, hu⟩ := midpoint_covers d k pos lt
        constructor <;> omega

theorem quarter_gap_no_decision :
    ¬ ∃ decideYes : Bool × Bool → Bool,
        decideYes (support 4 1) = false ∧ decideYes (support 4 3) = true := by
  rintro ⟨f, h₁, h₃⟩
  change f (true, true) = false at h₁
  change f (true, true) = true at h₃
  simp [h₁] at h₃

end ComputationReview.SupportReadout
