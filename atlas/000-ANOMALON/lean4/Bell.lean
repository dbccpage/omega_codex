/-! T11 from the GLM recovery, extended from fixed assignments to mixtures. -/
namespace Recovered.Bell

abbrev Local := (Bool → Bool) × (Bool → Bool)
def sign (b : Bool) : Int := if b then 1 else -1

/-- Weighted sum over a finite list with natural weights. -/
def sum (f : Local → Int) : List (Nat × Local) → Int
  | [] => 0
  | (w, m) :: l => w * f m + sum f l

def corr (x y : Bool) (m : Local) : Int := sign (m.1 x) * sign (m.2 y)

theorem fixed (m : Local) :
    corr false false m + corr false true m + corr true false m - corr true true m ≤ 2 := by
  simp only [corr]
  generalize m.1 false = a, m.1 true = b, m.2 false = c, m.2 true = d
  revert a b c d
  decide

theorem mixture (l : List (Nat × Local)) :
    sum (corr false false) l + sum (corr false true) l + sum (corr true false) l
      - sum (corr true true) l ≤ 2 * sum (fun _ => 1) l := by
  induction l with
  | nil => decide
  | cons p l ih =>
    obtain ⟨w, m⟩ := p
    have := Int.mul_le_mul_of_nonneg_left (fixed m) (Int.natCast_nonneg w)
    simp only [sum]
    simp only [Int.mul_add, Int.mul_sub] at this
    omega

/-- Correlations 28/40, 28/40, 28/40, -28/40 have no local mixture of positive
total weight. -/
theorem no_local_table (l : List (Nat × Local)) (pos : 0 < sum (fun _ => 1) l) :
    ¬ ∀ x y, 40 * sum (corr x y) l = (if x && y then -28 else 28) * sum (fun _ => 1) l := by
  intro h
  have := mixture l
  have h0 := h false false
  have h1 := h false true
  have h2 := h true false
  have h3 := h true true
  simp at h0 h1 h2 h3
  omega

end Recovered.Bell
