import Computation.PhiOneDichotomyFixtures
import Computation.TagColouring

namespace OmegaCodex.Computation.ModularDigons

open PhiOneDichotomyFixtures TagColouring
local instance : ReflBEq Nat where
  rfl := beq_iff_eq.mpr rfl

/-- A bouquet of one-cells, with one two-cell attached along u followed by
the reverse of v for each nonzero target residue. Faces retain multiplicity. -/
def faces (p : Nat) (e : Nat × Nat) : List FaceZp :=
  (List.range' 1 (p-1)).map fun r => ([(e.1,1),(e.2,p-1)],r)

private theorem diff_zero {p a b : Nat} (hp : 2 ≤ p) (ha : a < p) (hb : b < p) :
    (a+(p-1)*b)%p = 0 ↔ a=b := by
  have eqn : (p-1)*b+b = p*b := by
    rw [← Nat.succ_mul]; congr 1; omega
  constructor
  · intro h
    have hh : (a+((p-1)*b+b))%p = b := by
      rw [← Nat.add_assoc, Nat.add_mod, h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
    simpa [eqn,Nat.mod_eq_of_lt ha] using hh
  · rintro rfl
    rw [Nat.add_comm,eqn,Nat.mul_mod_right]

private theorem mismatch_interval (a n d : Nat) :
    ((List.range' a n).filter (fun r => !(d == r))).length +
      (if a ≤ d ∧ d < a+n then 1 else 0) = n := by
  induction n generalizing a with
  | zero =>
    have h : ¬(a ≤ d ∧ d < a+0) := by omega
    simp only [List.range'_zero,List.filter_nil,List.length_nil,if_neg h]
  | succ n ih =>
    rw [List.range'_succ, List.filter_cons]
    specialize ih (a+1)
    by_cases he : a = d
    · subst d
      have h0 : ¬(a+1 ≤ a ∧ a < a+1+n) := by omega
      have h1 : a ≤ a ∧ a < a+(n+1) := ⟨Nat.le_refl _,by omega⟩
      simp only [if_neg h0,Nat.add_zero] at ih
      simp only [beq_self_eq_true, Bool.not_true,Bool.false_eq_true,if_false,if_pos h1]
      omega
    · have hn := beq_eq_false_iff_ne.mpr (Ne.symm he)
      have same : (a ≤ d ∧ d < a+(n+1)) ↔ (a+1 ≤ d ∧ d < a+1+n) := by constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> omega
      simp only [hn,Bool.not_false,if_true,List.length_cons,same,Nat.succ_add]
      simpa only [Nat.succ_add] using congrArg Nat.succ ih

/-- Each edge contributes one extra mismatch exactly for equal endpoint labels. -/
theorem digon_cost {p : Nat} (hp : 2 ≤ p) (e : Nat × Nat) (a : List Nat)
    (hu : a.getD e.1 0 < p) (hv : a.getD e.2 0 < p) :
    unsatFaces p (faces p e) a = p-2 + (if a.getD e.1 0 = a.getD e.2 0 then 1 else 0) := by
  let d := (a.getD e.1 0 + (p-1)*a.getD e.2 0)%p
  have hd : d<p := Nat.mod_lt _ (by omega)
  have eval (r : Nat) (hr : r ∈ List.range' 1 (p-1)) :
      evalFaceMod p a ([(e.1,1),(e.2,p-1)],r) = (d == r) := by
    have hr' := List.mem_range'_1.mp hr
    have rlt : r<p := by omega
    simp [evalFaceMod,d,Nat.mod_eq_of_lt rlt]
  have norm (l : List Nat) (h : ∀ r ∈ l, r ∈ List.range' 1 (p-1)) :
      unsatFaces p (l.map fun r => ([(e.1,1),(e.2,p-1)],r)) a =
      (l.filter (fun r => !(d == r))).length := by
    induction l with
    | nil => rfl
    | cons r rs ih =>
      have eqn := eval r (h r (by simp))
      have tail := ih (fun s hs => h s (by simp [hs]))
      unfold unsatFaces at *
      simp only [List.map_cons,List.filter_cons,eqn]
      split <;> simp_all
  rw [faces,norm _ (fun _ h => h)]
  have hc := mismatch_interval 1 (p-1) d
  have lenp : 1+(p-1) = p := by omega
  have hz : d = 0 ↔ a.getD e.1 0 = a.getD e.2 0 := diff_zero hp hu hv
  by_cases he : a.getD e.1 0 = a.getD e.2 0
  · have h0 := hz.mpr he
    have outside : ¬(1 ≤ d ∧ d < 1+(p-1)) := fun h => Nat.not_succ_le_zero 0 ((congrArg (fun t => 1 ≤ t) h0).mp h.1)
    rw [if_neg outside] at hc
    rw [if_pos he]; clear hz he; omega
  · have h0 : d ≠ 0 := fun h => he (hz.mp h)
    have inside : 1 ≤ d ∧ d < 1+(p-1) := ⟨Nat.pos_of_ne_zero h0,lenp.symm ▸ hd⟩
    rw [if_pos inside] at hc
    rw [if_neg he]; clear hz he inside; omega

def missed (edges : List (Nat × Nat)) (a : List Nat) : Nat :=
  (edges.filter (fun e => a.getD e.1 0 == a.getD e.2 0)).length

theorem complex_cost {p : Nat} (hp : 2 ≤ p) (es : List (Nat × Nat)) (a : List Nat)
    (h : ∀ i, a.getD i 0 < p) :
    unsatFaces p (es.flatMap (faces p)) a = es.length*(p-2) + missed es a := by
  induction es with
  | nil => simp [unsatFaces,missed]
  | cons e es ih =>
    have hd := digon_cost hp e a (h _) (h _)
    unfold unsatFaces at *
    unfold missed at *
    simp only [List.flatMap_cons,List.filter_append,List.length_append,hd,ih,List.length_cons,Nat.succ_mul]
    simp only [List.filter_cons,beq_iff_eq]
    split <;> simp_all only [if_pos,List.length_cons] <;> omega

theorem reduction_size (p : Nat) (es : List (Nat × Nat)) :
    (es.flatMap (faces p)).length = es.length*(p-1) := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.flatMap_cons,List.length_append,ih,faces,
      List.length_map,List.length_range',List.length_cons,Nat.succ_mul]; omega

/-- On well-formed graphs the lower threshold is attainable exactly for
p-colourable graphs. Tabulation uses one label per input vertex. -/
theorem colouring_reduction {p n : Nat} (hp : 2 ≤ p) (es : List (Nat × Nat)) (wf : WF n es) :
    Colourable n p es ↔ ∃ a : List Nat, a.length = n ∧ (∀ i, a.getD i 0 < p) ∧
      unsatFaces p (es.flatMap (faces p)) a ≤ es.length*(p-2) := by
  have noMiss (a : List Nat) : missed es a = 0 ↔ ∀ e ∈ es, a.getD e.1 0 ≠ a.getD e.2 0 := by
    clear wf
    induction es with
    | nil => simp [missed]
    | cons e es ih =>
      unfold missed at *
      simp only [List.filter_cons, List.mem_cons, beq_iff_eq]
      split <;> rename_i h
      · constructor
        · intro hx; exact False.elim (Nat.noConfusion hx)
        · intro hh; exact False.elim (hh e (Or.inl rfl) h)
      · rw [ih]; constructor
        · intro hh f hf; rcases hf with rfl | hm; exact h; exact hh f hm
        · intro hh f hf; exact hh f (Or.inr hf)
  constructor
  · rintro ⟨c,bounded,proper⟩
    let a := (List.range n).map c
    have atSite (i : Nat) (hi : i<n) : a.getD i 0 = c i := by simp [a,List.getD,hi]
    have bounded' (i : Nat) : a.getD i 0 < p := by
      by_cases hi : i<n
      · rw [atSite i hi]; exact bounded i hi
      · have hlen : a.length ≤ i := by simp [a]; omega
        rw [List.getD, List.getElem?_eq_none hlen]; exact Nat.zero_lt_of_lt hp
    have zero : missed es a = 0 := noMiss a |>.mpr fun e he => by
      rw [atSite _ (wf e he).1, atSite _ (wf e he).2]; exact proper e he
    exact ⟨a,by simp [a],bounded',by rw [complex_cost hp es a bounded',zero,Nat.add_zero]; omega⟩
  · rintro ⟨a,_,bound,h⟩
    rw [complex_cost hp es a bound] at h
    exact ⟨fun i => a.getD i 0,fun i _ => bound i,(noMiss a).mp (by omega)⟩

/-- Over F2 the one face per edge charges exactly the complement of the
cut, at every assignment, so arbitrary cut thresholds translate. -/
theorem binary_cut_cost (es : List (Nat × Nat)) (a : List Nat) (h : ∀ i, a.getD i 0 < 2) :
    unsatFaces 2 (es.flatMap (faces 2)) a + cutSize es (fun i => a.getD i 0 == 1) = es.length := by
  rw [complex_cost (by decide) es a h]
  simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hu := h e.1
    have hv := h e.2
    unfold missed at *
    simp only [List.filter_cons,cutSize,List.length_cons]
    rcases (by omega : a.getD e.1 0 = 0 ∨ a.getD e.1 0 = 1) with h1|h1 <;>
      rcases (by omega : a.getD e.2 0 = 0 ∨ a.getD e.2 0 = 1) with h2|h2 <;>
      simp only [h1,h2] <;> simp [WitnessedDifference.SignedGraphBalance.b2n] at * <;> omega

end OmegaCodex.Computation.ModularDigons
