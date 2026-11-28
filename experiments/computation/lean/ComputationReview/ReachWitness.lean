import Computation.CertificateVerifier
import Computation.LocalTableau

namespace ComputationReview.ReachWitness

open OmegaCodex.Computation

open OmegaCodex.Computation.Rewriting
open OmegaCodex.Computation.ReachCertificate
open OmegaCodex.Computation.CertificateVerifier

/-- Every rule consumes more marks than it writes, including rules the run never uses. -/
def Shortens (rules : Rules) : Prop :=
  ∀ p ∈ rules, p.2.length < p.1.length

theorem bounded_moves {rules : Rules} (shrinks : Shortens rules) {s t : Word}
    (h : Reach (inRules rules) s t) :
    ∃ c, run rules s c = some t ∧ c.length + t.length ≤ s.length ∧
      ∀ m ∈ c, m.1 < rules.length ∧ m.2 ≤ s.length := by
  induction h with
  | refl => exact ⟨[], rfl, by simp, by simp⟩
  | @tail b t _ step ih =>
    obtain ⟨c, hc, count, bounds⟩ := ih
    obtain ⟨u, v, l, r, mem, rfl, rfl⟩ := step
    have member : (l, r) ∈ rules := mem
    have less := shrinks (l, r) member
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp hi
    have move : applyMove rules (u ++ l ++ v) (i, u.length) = some (u ++ r ++ v) := by
      simp [applyMove, hi, List.append_assoc, (stripPrefix_eq_some_iff l (l ++ v) v).mpr rfl]
    refine ⟨c ++ [(i, u.length)], ?_, ?_, ?_⟩
    · rw [run_append, hc]
      change run rules (u ++ l ++ v) [(i, u.length)] = _
      simp only [run, move]
    · simp only [List.length_append, List.length_singleton] at *
      omega
    · intro m hm
      rcases List.mem_append.mp hm with old | new
      · exact bounds m old
      · have eq := List.mem_singleton.mp new
        subst m
        simp only [List.length_append] at count
        exact ⟨valid, by omega⟩

private theorem pair_length_le (c : List Move) (r s : Nat)
    (h : ∀ m ∈ c, m.1 < r ∧ m.2 ≤ s) :
    (encPairs c).length ≤ c.length * (r + s + 2) := by
  induction c with
  | nil => simp [encPairs]
  | cons m c ih =>
    obtain ⟨i, j⟩ := m
    obtain ⟨hi,hj⟩ := h (i,j) (by simp)
    have tail := ih (fun m hm => h m (by simp [hm]))
    simp only [encPairs, List.length_append, encNat_length, List.length_cons, Nat.succ_mul]
    omega

theorem quadratic_certificate {rules : Rules} (shrinks : Shortens rules) {s t : Word}
    (h : Reach (inRules rules) s t) :
    ∃ c, check rules s t c = true ∧
      (encCert c).length ≤ ((encInstance rules s t).length + 2)^2 := by
  obtain ⟨c, run_ok, count, bounds⟩ := bounded_moves shrinks h
  refine ⟨c, (check_true_iff ..).mpr run_ok, ?_⟩
  let n := (encInstance rules s t).length
  have input : rules.length + s.length ≤ n := by
    simp only [n, encInstance, encRules, encList, List.length_append, encNat_length]
    omega
  have payload := pair_length_le c rules.length s.length bounds
  have length : c.length ≤ n := by omega
  have upper := Nat.mul_le_mul length (Nat.add_le_add_right input 2)
  change (encCert c).length ≤ (n+2)^2
  simp only [encCert, List.length_append, encNat_length]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at *
  omega

theorem suffix_acceptance (rules : Rules) (s t : Word) (y : List Bool) :
    Accepts (encInstance rules s t ++ y) ↔
      ∃ c, decCert y = some c ∧ check rules s t c = true := by
  have positive := encPiece_pos rules s t []
  have nt : encInstance rules s t ++ y ≠ [true] := by
    intro h
    have lengths := congrArg List.length h
    simp only [encInstance, List.length_append, List.length_singleton] at lengths
    omega
  unfold Accepts
  unfold verifyCounted
  rw [if_neg nt]
  simp only [decInput, encInstance, List.append_assoc,
    decRules_enc, decList_enc]
  cases hy : decCert y with
  | none => simp
  | some c => simp [OmegaCodex.Computation.CheckSearchCost.checkC_fst]

theorem reach_iff_short_witness {rules : Rules} (shrinks : Shortens rules) (s t : Word) :
    Reach (inRules rules) s t ↔ HasShortWitness (encInstance rules s t) := by
  constructor
  · intro h
    obtain ⟨c, ok, bound⟩ := quadratic_certificate shrinks h
    refine ⟨encCert c, ?_, (suffix_acceptance ..).mpr ⟨c, decCert_enc c, ok⟩⟩
    refine Nat.le_trans bound ?_
    generalize (encInstance rules s t).length = n
    have h1 := Nat.pow_le_pow_left (show n+2 ≤ 2*(n+1) by omega) 2
    have h2 := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 2 ≤ 3)
    rw [Nat.mul_pow] at h1
    omega
  · rintro ⟨y, _, hy⟩
    obtain ⟨c, _, hc⟩ := (suffix_acceptance ..).mp hy
    exact check_sound hc

/-- A unary index can cost as much as the input at every deletion. -/
def lateRules : Nat → Rules
  | 0 => [([0], [])]
  | n+1 => ([1], []) :: lateRules n

theorem late_rule_shortens (n : Nat) : Shortens (lateRules n) := by
  intro p hp
  induction n with
  | zero => simp [lateRules] at hp; subst p; decide
  | succ n ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · decide
    · exact ih hm

private theorem zero_move (n m i k : Nat) (w : Word)
    (h : applyMove (lateRules n) (List.replicate m 0) (i,k) = some w) :
    ∃ j, m = j+1 ∧ w = List.replicate j 0 ∧ i = n := by
  induction n generalizing i with
  | zero =>
    cases i with
    | succ i => simp [applyMove, lateRules] at h
    | zero =>
      cases rem : m-k with
      | zero => simp [applyMove, lateRules, List.drop_replicate, rem, stripPrefix] at h
      | succ j =>
        simp only [applyMove, lateRules, List.getElem?_cons_zero, List.drop_replicate, rem,
          List.replicate_succ, stripPrefix, ↓reduceIte, List.take_replicate,
          List.append_nil, Option.some.injEq] at h
        refine ⟨min k m+j, by omega, ?_, rfl⟩
        rw [← h, List.replicate_append_replicate]
  | succ n ih =>
    cases i with
    | zero =>
      cases rem : m-k with
      | zero => simp [applyMove, lateRules, List.drop_replicate, rem, stripPrefix] at h
      | succ j => simp [applyMove, lateRules, List.drop_replicate, rem, List.replicate_succ, stripPrefix] at h
    | succ i =>
      have prior : applyMove (lateRules n) (List.replicate m 0) (i,k) = some w := h
      obtain ⟨j, hlen, hw, hi⟩ := ih i prior
      exact ⟨j, hlen, hw, by omega⟩

private theorem zero_trace (n : Nat) (c : List Move) (m : Nat)
    (h : run (lateRules n) (List.replicate m 0) c = some []) :
    c.length = m ∧ m*(n+2) ≤ (encPairs c).length := by
  induction c generalizing m with
  | nil =>
    simp only [run, Option.some.injEq] at h
    have hm := congrArg List.length h
    simp only [List.length_replicate, List.length_nil] at hm
    simp [hm, encPairs]
  | cons mv c ih =>
    obtain ⟨i,k⟩ := mv
    simp only [run] at h
    split at h <;> try contradiction
    next w move =>
      obtain ⟨j, rfl, rfl, hi⟩ := zero_move n m i k w move
      subst i
      obtain ⟨hlen, hbits⟩ := ih j h
      simp only [List.length_cons, encPairs, List.length_append, encNat_length, Nat.succ_mul, hlen]
      constructor
      · trivial
      · omega

private theorem zero_replay (n m : Nat) :
    run (lateRules n) (List.replicate m 0) (List.replicate m (n,0)) = some [] := by
  have lookup : (lateRules n)[n]? = some ([0], []) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa only [List.replicate_succ, run, applyMove, lookup, List.drop_zero, stripPrefix,
      ↓reduceIte, List.take_zero, List.nil_append] using ih

theorem minimum_unary_witness (n m : Nat) :
    (∀ c, check (lateRules n) (List.replicate m 0) [] c = true →
      1 + m*(n+3) ≤ (encCert c).length) ∧
    (∃ c, check (lateRules n) (List.replicate m 0) [] c = true ∧
      (encCert c).length = 1 + m*(n+3)) := by
  constructor
  · intro c ok
    obtain ⟨hlen,hbits⟩ := zero_trace n c m ((check_true_iff ..).mp ok)
    simp only [encCert,List.length_append,encNat_length,hlen]
    have he : m*(n+3) = m*(n+2) + m := Nat.mul_succ m (n+2)
    omega
  · refine ⟨List.replicate m (n,0), (check_true_iff ..).mpr (zero_replay n m), ?_⟩
    have body : (encPairs (List.replicate m (n,0))).length = m*(n+2) := by
      induction m with
      | zero => simp [encPairs]
      | succ m ih =>
        simp only [List.replicate_succ, encPairs, List.length_append, encNat_length, ih, Nat.succ_mul]
        omega
    simp only [encCert,List.length_append,encNat_length,List.length_replicate,body]
    rw [show m*(n+3) = m*(n+2)+m from Nat.mul_succ m (n+2)]
    omega

theorem late_instance_bits (n m : Nat) :
    (encInstance (lateRules n) (List.replicate m 0) []).length = 6*n + 2*m + 8 := by
  have count : (lateRules n).length = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [lateRules, ih]
  have bodies : (encBodies (lateRules n)).length = 5*n+4 := by
    clear count
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((encList [1]) ++ encList [] ++ encBodies (lateRules n)).length = _
      simp only [List.length_append]
      change 4 + 1 + (encBodies (lateRules n)).length = _
      rw [ih]
      omega
  have marks : (encMarks (List.replicate m 0)).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, encMarks, encNat, ih]
  simp only [encInstance,encRules,encList,List.length_append,encNat_length,count,bodies,
    marks,List.length_replicate,List.length_nil]
  change (n+1+1 + (5*n+4) + (m+1+m)) + 1 = _
  omega

theorem composition_token_boundary : HasShortWitness [] ∧
    ∀ r s t, encInstance r s t ≠ [] := by
  constructor
  · exact ⟨[true], by decide, verify_token⟩
  · intro r s t eq
    have h := encPiece_pos r s t []
    have z := congrArg List.length eq
    simp only [encInstance, List.length_append, List.length_nil] at z
    omega

open OmegaCodex.Computation.LocalTableau in
theorem run_prefix {w} (m : Machine w) (s : Fin w → Bool) (f g : Nat → Bool) (t : Nat)
    (agree : ∀ i, i < t → f i = g i) : LocalTableau.run m s f t = LocalTableau.run m s g t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun i hi => agree i (by omega))
    simp only [LocalTableau.run, prev, agree k (by omega)]

open OmegaCodex.Computation.LocalTableau in
theorem tableau_iff_finite_word {w} (m : Machine w) (s : Fin w → Bool) (t : Nat) :
    (∃ a, models a (formula m s t)) ↔
      ∃ word : List Bool, word.length = t ∧
        LocalTableau.run m s (fun i => word.getD i false) t m.accept = true := by
  rw [tableau_iff]
  constructor
  · rintro ⟨f, hf⟩
    let word := (List.range t).map f
    refine ⟨word, by simp [word], ?_⟩
    have same := run_prefix m s (fun i => word.getD i false) f t (by
      intro i hi
      simp [word, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi])
    rw [same]
    exact hf
  · rintro ⟨word, _, accepted⟩
    exact ⟨fun i => word.getD i false, accepted⟩

/-- The projection of the possible joint rows for two copies of one branch
    has the same two one-cell reports as the independent-choice machine. -/
theorem shared_choice_obstruction (a b : Bool) :
    ((∃ u : Bool, a = u) ∧ (∃ v : Bool, b = v)) ∧
      ((∃ u : Bool, a = u ∧ b = u) ↔ a = b) := by
  constructor
  · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · constructor
    · rintro ⟨u, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨a, rfl, rfl⟩

end ComputationReview.ReachWitness
