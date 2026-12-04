import BookedPhase.CircEquiv

/-!
# Target D, Round 18: the Choi inner product of two Clifford circuits is one AQ amplitude

Core Lean only. `choiInner_correct`: Σ_x Σ_y conj⟨y|C1|x⟩·⟨y|C2|x⟩ = eval (bigAQ ...), with
⟨y|C|x⟩ := run C (basisState x) y. Symbolic-input path sums (`inPS`) related to basis-input path
sums by `Rel`.
-/

namespace BookedPhase.Choi
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook BookedPhase.Equiv BookedPhase.CircEquiv BookedPhase.MinTwoCCZ

def basisState (x : List Bool) (z : List Bool) : GI := if z = x then (1, 0) else gzero

def basisPS (x : List Bool) : PS := ⟨0, x.map bitForm, [], []⟩
def inPS (q : Nat) : PS := ⟨q, (List.range q).map unitF, [], []⟩

theorem weq_bits : ∀ (x v z : List Bool), weq (x.map bitForm) v z = decide (z = x)
  | [], v, [] => rfl
  | [], v, _ :: _ => rfl
  | _ :: _, v, [] => rfl
  | b :: x, v, c :: z => by
    simp only [List.map_cons, weq, fval_bitForm, weq_bits x v z]
    cases b <;> cases c <;> simp

theorem basis_correct (x z : List Bool) : basisState x z = psVal (basisPS x) z := by
  simp only [psVal, basisPS, allVecs, gsum, psTerm, psPhase, linVal, quadVal, List.foldr,
    weq_bits, basisState, gadd_zero]
  by_cases h : z = x
  · simp [h]; rfl
  · simp [h]

def Rel (x : List Bool) (Pin Px : PS) : Prop :=
  Pin.h = Px.h + x.length ∧ Pin.wires.length = Px.wires.length ∧ Px.wires.length = x.length ∧
  ∀ v, v.length = Px.h →
    (∀ i, fval (wire Pin.wires i) (v ++ x) = fval (wire Px.wires i) v) ∧
    psPhase Pin (v ++ x) = psPhase Px v

theorem rel_init (x : List Bool) : Rel x (inPS x.length) (basisPS x) := by
  refine ⟨by simp [inPS, basisPS], by simp [inPS, basisPS], by simp [basisPS], ?_⟩
  intro v hv
  simp only [basisPS, List.length_eq_zero_iff] at hv
  subst hv
  refine ⟨?_, rfl⟩
  intro i
  simp only [List.nil_append, inPS, basisPS]
  unfold wire
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  by_cases hi : i < x.length
  · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi]
    simp [fval_unit, fval_bitForm, getB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]
    simp [fval_zero]

theorem relH_wire (x : List Bool) (Pin Px : PS) (j : Nat) (hj : j < x.length)
    (hlw : Pin.wires.length = Px.wires.length) (hlx : Px.wires.length = x.length)
    (u : Bool) (v : List Bool) (h1 : ∀ i, fval (wire Pin.wires i) (v ++ x) = fval (wire Px.wires i) v)
    (i : Nat) :
    fval (wire (psStep Pin (.H j)).wires i) ((u :: v) ++ x) =
      fval (wire (psStep Px (.H j)).wires i) (u :: v) := by
  simp only [psStep, List.cons_append]
  rw [wire_set _ _ _ _ (by rw [List.length_map]; omega),
    wire_set _ _ _ _ (by rw [List.length_map]; omega)]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, fval_newVar, fval_newVar]
  · rw [if_neg hij, if_neg hij, wire_map_shift, wire_map_shift, h1 i]

theorem relH_phase (Pin Px : PS) (j : Nat) (u : Bool) (v x : List Bool)
    (h1 : ∀ i, fval (wire Pin.wires i) (v ++ x) = fval (wire Px.wires i) v)
    (h2 : psPhase Pin (v ++ x) = psPhase Px v) :
    psPhase (psStep Pin (.H j)) ((u :: v) ++ x) = psPhase (psStep Px (.H j)) (u :: v) := by
  simp only [psStep, psPhase, List.cons_append, linVal_shift, quadVal_cons, quadVal_shift,
    fval_shift, fval_newVar, h1 j]
  simp only [psPhase] at h2
  omega

theorem rel_step (x : List Bool) (Pin Px : PS) (g : Gate) (hg : gateOK x.length g = true)
    (hr : Rel x Pin Px) : Rel x (psStep Pin g) (psStep Px g) := by
  obtain ⟨hh, hlw, hlx, hv⟩ := hr
  cases g with
  | S j =>
    refine ⟨hh, hlw, hlx, fun v hv' => ⟨(hv v hv').1, ?_⟩⟩
    have := hv v hv'
    simp only [psStep, psPhase, linVal_cons, this.1 j]
    simp only [psPhase] at this
    omega
  | CX c t =>
    simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hg
    obtain ⟨⟨hc, ht⟩, _⟩ := hg
    refine ⟨hh, by simp [psStep, hlw], by simp [psStep, hlx], fun v hv' => ⟨?_, (hv v hv').2⟩⟩
    intro i
    simp only [psStep]
    rw [wire_set _ _ _ _ (by omega), wire_set _ _ _ _ (by omega)]
    split
    · simp only [fval_fxor, (hv v hv').1 t, (hv v hv').1 c]
    · exact (hv v hv').1 i
  | H j =>
    simp only [gateOK, decide_eq_true_eq] at hg
    refine ⟨by simp [psStep, hh]; omega, by simp [psStep, hlw], by simp [psStep, hlx], ?_⟩
    intro v' hv'
    match v', hv' with
    | [], hv' => exact absurd hv' (by simp only [psStep, List.length_nil]; omega)
    | u :: v, hv' =>
      have hv2 : v.length = Px.h := by
        simp only [psStep, List.length_cons] at hv'; omega
      have hvv := hv v hv2
      exact ⟨fun i => relH_wire x Pin Px j hg hlw hlx u v hvv.1 i,
        relH_phase Pin Px j u v x hvv.1 hvv.2⟩

theorem rel_foldl (x : List Bool) : ∀ (C : List Gate), C.all (gateOK x.length) = true →
    ∀ (Pin Px : PS), Rel x Pin Px → Rel x (C.foldl psStep Pin) (C.foldl psStep Px)
  | [], _, _, _, h => h
  | g :: C, hC, Pin, Px, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hC
    exact rel_foldl x C hC.2 _ _ (rel_step x Pin Px g hC.1 h)

def hCount : List Gate → Nat
  | [] => 0
  | .H _ :: C => hCount C + 1
  | _ :: C => hCount C

theorem foldl_h : ∀ (C : List Gate) (P : PS), (C.foldl psStep P).h = P.h + hCount C
  | [], P => rfl
  | g :: C, P => by
    rw [List.foldl_cons, foldl_h C]
    cases g <;> simp [psStep, hCount] <;> omega

def midF (h1 h2 : Nat) (f : Form) : Form :=
  ⟨f.const, f.coef.take h1 ++ (List.replicate h2 false ++ f.coef.drop h1)⟩

theorem dot_mid : ∀ (c v1 v2 x : List Bool),
    dot (c.take v1.length ++ (List.replicate v2.length false ++ c.drop v1.length)) (v1 ++ (v2 ++ x)) =
      dot c (v1 ++ x)
  | c, [], v2, x => by simp [dot_replicate_append]
  | [], b :: bs, v2, x => by
    simp only [List.take_nil, List.drop_nil, List.nil_append, List.append_nil]
    rw [show dot (List.replicate v2.length false) ((b :: bs) ++ (v2 ++ x)) = false from
      dot_replicate _ _]
    cases (b :: bs ++ x) <;> rfl
  | y :: cs, b :: bs, v2, x => by
    simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append, dot]
    rw [dot_mid cs bs v2 x]

theorem fval_midF (f : Form) (v1 v2 x : List Bool) :
    fval (midF v1.length v2.length f) (v1 ++ (v2 ++ x)) = fval f (v1 ++ x) := by
  simp only [fval, midF, dot_mid]

theorem wire_map_val (g : Form → Form) (W : List Form) (i : Nat) (z : List Bool)
    (h0 : fval (g zeroForm) z = false) : fval (wire (W.map g) i) z = fval (g (wire W i)) z := by
  unfold wire
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? with
  | none => simp [h0, fval_zero]
  | some f => simp

theorem matchRows_iff : ∀ (A B : List Form) (z : List Bool), A.length = B.length →
    (rowsOK (matchRows A B) z = true ↔ ∀ i, i < A.length → fval (wire A i) z = fval (wire B i) z)
  | [], [], z, _ => by simp [matchRows, rowsOK]
  | f :: fs, g :: gs, z, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := matchRows_iff fs gs z h
    simp only [matchRows, rowsOK, List.all_cons, Bool.and_eq_true, Bool.not_eq_true',
      fval_fxor] at ih ⊢
    rw [ih]
    constructor
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero =>
        show fval f z = fval g z
        cases hf : fval f z <;> cases hg : fval g z <;> simp_all
      | succ i => exact hr i (by simp at hi; omega)
    · intro hall
      refine ⟨?_, fun i hi => hall (i + 1) (by simp; omega)⟩
      have := hall 0 (by simp)
      simp only [wire, List.getD_cons_zero] at this
      rw [this]; simp
  | [], _ :: _, _, h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], _, h => by simp only [List.length_nil, List.length_cons] at h; omega

def bigAQ (P1 P2 : PS) (H1 H2 : Nat) : AQ :=
  ⟨0, P2.lin.map (fun t => (t.1, rightF H1 t.2)) ++ P1.lin.map (fun t => (3 * t.1, midF H1 H2 t.2)),
   P2.quad.map (fun t => (rightF H1 t.1, rightF H1 t.2)) ++
     P1.quad.map (fun t => (midF H1 H2 t.1, midF H1 H2 t.2)),
   matchRows (P1.wires.map (midF H1 H2)) (P2.wires.map (rightF H1))⟩

theorem fval_zero_mid (h1 h2 : Nat) (z : List Bool) : fval (midF h1 h2 zeroForm) z = false := by
  simp only [fval, midF, zeroForm, List.take_nil, List.drop_nil, List.nil_append, List.append_nil,
    dot_replicate]; rfl

theorem fval_zero_right (h : Nat) (z : List Bool) : fval (rightF h zeroForm) z = false := by
  simp only [fval, rightF, zeroForm, List.append_nil, dot_replicate]; rfl

theorem aterm_big (Pin1 Pin2 P1 P2 : PS) (x v1 v2 : List Bool)
    (r1 : Rel x Pin1 P1) (r2 : Rel x Pin2 P2) (h1 : v1.length = P1.h) (h2 : v2.length = P2.h) :
    aterm (bigAQ Pin1 Pin2 P1.h P2.h) (v1 ++ (v2 ++ x)) = aterm (ipPS P1 P2) (v1 ++ v2) := by
  obtain ⟨_, l1w, l1x, e1⟩ := r1
  obtain ⟨_, l2w, l2x, e2⟩ := r2
  have m1 : ∀ f, fval (midF P1.h P2.h f) (v1 ++ (v2 ++ x)) = fval f (v1 ++ x) := fun f => by
    rw [← h1, ← h2]; exact fval_midF f v1 v2 x
  have m2 : ∀ f, fval (rightF P1.h f) (v1 ++ (v2 ++ x)) = fval f (v2 ++ x) := fun f => by
    rw [← h1]; exact fval_rightF f v1 (v2 ++ x)
  have l1 : ∀ f, fval (leftF P1.h f) (v1 ++ v2) = fval f v1 := fun f => by
    rw [← h1]; exact fval_leftF f v1 v2
  have r1' : ∀ f, fval (rightF P1.h f) (v1 ++ v2) = fval f v2 := fun f => by
    rw [← h1]; exact fval_rightF f v1 v2
  have hrows : rowsOK (bigAQ Pin1 Pin2 P1.h P2.h).rows (v1 ++ (v2 ++ x)) =
      rowsOK (ipPS P1 P2).rows (v1 ++ v2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bigAQ, ipPS]
    rw [matchRows_iff _ _ _ (by simp; omega), matchRows_iff _ _ _ (by simp; omega)]
    simp only [List.length_map]
    constructor
    · intro h i hi
      have := h i (by omega)
      rw [wire_map_val _ _ _ _ (fval_zero_mid _ _ _), wire_map_val _ _ _ _ (fval_zero_right _ _),
        m1, m2, (e1 v1 h1).1 i, (e2 v2 h2).1 i] at this
      rw [wire_map_val _ _ _ _ (by simp [fval, leftF, zeroForm, dot]),
        wire_map_val _ _ _ _ (fval_zero_right _ _), l1, r1']
      exact this
    · intro h i hi
      have := h i (by omega)
      rw [wire_map_val _ _ _ _ (by simp [fval, leftF, zeroForm, dot]),
        wire_map_val _ _ _ _ (fval_zero_right _ _), l1, r1'] at this
      rw [wire_map_val _ _ _ _ (fval_zero_mid _ _ _), wire_map_val _ _ _ _ (fval_zero_right _ _),
        m1, m2, (e1 v1 h1).1 i, (e2 v2 h2).1 i]
      exact this
  have hphase : pval (bigAQ Pin1 Pin2 P1.h P2.h) (v1 ++ (v2 ++ x)) % 4 =
      pval (ipPS P1 P2) (v1 ++ v2) % 4 := by
    rw [pval_ipPS P1 P2 v1 v2 h1]
    have p1 := (e1 v1 h1).2
    have p2 := (e2 v2 h2).2
    have he := Equiv.quadVal_even Pin1.quad (v1 ++ x)
    simp only [psPhase] at p1 p2 ⊢
    simp only [pval, bigAQ, linVal_append, quadVal_append, linVal_map _ _ _ _ m2,
      linVal_map3 _ _ _ _ m1, quadVal_map _ _ _ _ m2, quadVal_map _ _ _ _ m1]
    omega
  unfold aterm
  rw [hrows, ipow_congr hphase]

def choiSum (q : Nat) (C1 C2 : List Gate) : GI :=
  gsum (allVecs q) (fun x => gsum (allVecs q) (fun y =>
    gmul (gconj (run C1 (basisState x) y)) (run C2 (basisState x) y)))

def choiAQ (q : Nat) (C1 C2 : List Gate) : AQ :=
  bigAQ (C1.foldl psStep (inPS q)) (C2.foldl psStep (inPS q)) (hCount C1) (hCount C2)

def choiEval (q : Nat) (C1 C2 : List Gate) : GI :=
  eval (hCount C1 + (hCount C2 + q)) (choiAQ q C1 C2)

theorem allVecs_add3 (a b c : Nat) (f : List Bool → GI) :
    gsum (allVecs (a + (b + c))) f =
      gsum (allVecs a) (fun v1 => gsum (allVecs b) (fun v2 => gsum (allVecs c) (fun x =>
        f (v1 ++ (v2 ++ x))))) := by
  rw [gsum_allVecs_add]
  apply gsum_congr; intro v1 _
  rw [gsum_allVecs_add]

/-- ROUND 18: the Choi inner product is one AQ amplitude. -/
theorem choiInner_correct (q : Nat) (C1 C2 : List Gate) (hC1 : C1.all (gateOK q) = true)
    (hC2 : C2.all (gateOK q) = true) : choiEval q C1 C2 = choiSum q C1 C2 := by
  unfold choiEval choiSum
  rw [eval_correct, aqAmp, allVecs_add3]
  rw [gsum_congr _ _ _ (fun v1 _ => gsum_comm _ _ _), gsum_comm]
  apply gsum_congr; intro x hx
  have hxl := length_of_mem_allVecs q x hx
  subst hxl
  have r1 := rel_foldl x C1 hC1 _ _ (rel_init x)
  have r2 := rel_foldl x C2 hC2 _ _ (rel_init x)
  have e1 : (C1.foldl psStep (basisPS x)).h = hCount C1 := by rw [foldl_h]; simp [basisPS]
  have e2 : (C2.foldl psStep (basisPS x)).h = hCount C2 := by rw [foldl_h]; simp [basisPS]
  have wl1 : (C1.foldl psStep (basisPS x)).wires.length = x.length := r1.2.2.1
  have wl2 : (C2.foldl psStep (basisPS x)).wires.length = x.length := r2.2.2.1
  have run_eq : ∀ C, C.all (gateOK x.length) = true → ∀ y, y ∈ allVecs x.length →
      run C (basisState x) y = psVal (C.foldl psStep (basisPS x)) y := by
    intro C hC y hy
    exact foldl_correct x.length C hC (basisPS x) (basisState x) (by simp [basisPS])
      (fun z _ => basis_correct x z) y (length_of_mem_allVecs _ y hy)
  have hin := ipPS_correct x.length (C1.foldl psStep (basisPS x)) (C2.foldl psStep (basisPS x))
    wl1 wl2
  unfold inner at hin
  have hrun : gsum (allVecs x.length) (fun y => gmul (gconj (run C1 (basisState x) y)) (run C2 (basisState x) y)) =
      gsum (allVecs x.length) (fun y => gmul (gconj (psVal (C1.foldl psStep (basisPS x)) y))
        (psVal (C2.foldl psStep (basisPS x)) y)) :=
    gsum_congr _ _ _ (fun y hy => by rw [run_eq C1 hC1 y hy, run_eq C2 hC2 y hy])
  symm
  rw [hrun, hin, eval_correct, aqAmp, gsum_allVecs_add, e1, e2]
  apply gsum_congr; intro v1 hv1
  apply gsum_congr; intro v2 hv2
  have hl1 : v1.length = (C1.foldl psStep (basisPS x)).h := by rw [e1]; exact length_of_mem_allVecs _ _ hv1
  have hl2 : v2.length = (C2.foldl psStep (basisPS x)).h := by rw [e2]; exact length_of_mem_allVecs _ _ hv2
  unfold choiAQ
  rw [← e1, ← e2]
  exact (aterm_big _ _ _ _ x v1 v2 r1 r2 hl1 hl2).symm

end BookedPhase.Choi
