import GenesisAtlas.Ch06_SignedBell
import GenesisAtlas.Ch07_AuthTriadOpenTerms

/-!
# Chapter 8 — Direct Typed Interface into the Witnessed Difference Programme (`06_wdp`)

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. `WD2` finite Moore-machine horizon equivalence (`related_refl`, `related_symm`,
   `related_trans`, `related_mono`, `word_kernel_agreement`, `factored_report_preserves_related`,
   `unfactored_report_splits_r0`);
2. `WDP-CH14` / `WDP-CH15` five-field `AuthorityPacket`, single-presentation collapse
   (`same_presentation_same_output`), and the four-step authority refusal chain;
3. `GEN-WDP-73` bounded arena count `1 + 15 + 495 + 4 * C(22, 4) = 29771`;
4. `TFQ-0581` `Int` affine classifier (`classifyThickenedAffine`) and exact linear
   covering inequality `L ≤ N * (2 * eps)` (preserving the open ceiling boundary);
5. `TFQ-0570` constant-true Boolean jurisdiction split, `TFQ-0566` irreflexive cut
   equivalence, `TFQ-0555` four antisymmetry theorems, and the explicit open-frontier export.
-/

namespace GenesisAtlas.Ch08

private theorem ite_of_true {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_of_false {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-! ## 8.1 `WD2` Finite Moore-Machine Horizon Relations -/

structure MooreMachine (S A O : Type) where
  obs  : S → O
  step : S → A → S

def wordEval {S A O : Type} (M : MooreMachine S A O) : List A → S → S
  | [], s => s
  | a :: rest, s => wordEval M rest (M.step s a)

def Related {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x y : S) : Prop :=
  ∀ w : List A, w.length ≤ n → M.obs (wordEval M w x) = M.obs (wordEval M w y)

theorem related_refl {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x : S) :
    Related M n x x := fun _ _ => rfl

theorem related_symm {S A O : Type} {M : MooreMachine S A O} {n : Nat} {x y : S}
    (h : Related M n x y) : Related M n y x := fun w hw => (h w hw).symm

theorem related_trans {S A O : Type} {M : MooreMachine S A O} {n : Nat} {x y z : S}
    (hxy : Related M n x y) (hyz : Related M n y z) : Related M n x z :=
  fun w hw => (hxy w hw).trans (hyz w hw)

theorem related_mono {S A O : Type} {M : MooreMachine S A O} {m n : Nat} {x y : S}
    (hmn : m ≤ n) (h : Related M n x y) : Related M m x y :=
  fun w hw => h w (Nat.le_trans hw hmn)

theorem word_kernel_agreement {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x y : S) :
    Related M n x y ↔
      ∀ w : List A, w.length ≤ n → M.obs (wordEval M w x) = M.obs (wordEval M w y) :=
  Iff.rfl

theorem factored_report_preserves_related {S A O V : Type}
    (M : MooreMachine S A O) (g : O → V) (n : Nat) (x y : S)
    (h : Related M n x y) :
    ∀ w : List A, w.length ≤ n → g (M.obs (wordEval M w x)) = g (M.obs (wordEval M w y)) :=
  fun w hw => congrArg g (h w hw)

theorem unfactored_report_splits_r0 :
    let M : MooreMachine Bool Unit Bool := { obs := fun _ => false, step := fun s _ => s }
    Related M 0 false true ∧ (id false ≠ id true) :=
  ⟨fun w hw => by
     cases w with
     | nil => rfl
     | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hw)),
   Bool.noConfusion⟩

/-! ## 8.2 `WDP-CH14` / `WDP-CH15` Authority Five-Tuple & Refusal Chain -/

/-- Five-field institutional authority packet `(R, J, Perm, Proc, Appeal)`,
    explicitly distinct from Chapter 2's `(D, F, I, U, Q)` regime tuple. -/
structure AuthorityPacket where
  receipt      : Bool
  jurisdiction : Nat
  perm         : Bool
  proc         : Bool
  appeal       : Bool
  deriving DecidableEq

theorem same_presentation_same_output {X P Y : Type} (q : X → P) (out : P → Y)
    {x y : X} (hq : q x = q y) : out (q x) = out (q y) :=
  congrArg out hq

theorem four_step_authority_refusal_chain :
    let pWitnessOnly : AuthorityPacket := { receipt := true, jurisdiction := 0, perm := false, proc := false, appeal := false }
    let pAccepted    : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := false, proc := true,  appeal := false }
    let pPermitted   : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := true,  proc := true,  appeal := false }
    let pStood       : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := true,  proc := true,  appeal := true }
    (pWitnessOnly.receipt = true ∧ pWitnessOnly.proc = false) ∧
    (pAccepted.proc = true ∧ pAccepted.perm = false) ∧
    (pPermitted.perm = true ∧ pPermitted.appeal = false) ∧
    (pStood.appeal = true) := by
  decide

/-! ## 8.3 `GEN-WDP-73` Bounded Arena Count (`29,771`) -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem gen_wdp_73_arena_count :
    1 + 15 + 495 + 4 * chooseNat 22 4 = 29771 := by
  decide

/-! ## 8.4 `TFQ-0581` `Int` Affine Classifier & Linear Covering Bound (No Ceiling) -/

inductive AffineVerdict where
  | decide0
  | decide1
  | abstainNoRule
  deriving DecidableEq, Repr

def classifyThickenedAffine (c0 c1 eps y : Int) : AffineVerdict :=
  if y ≤ c0 + eps ∧ y < c1 - eps then .decide0
  else if c1 - eps ≤ y ∧ c0 + eps < y then .decide1
  else .abstainNoRule

theorem thickened_affine_decide0_sound {c0 c1 eps y : Int}
    (hSep : c0 + 2 * eps < c1) (hy : y ≤ c0 + eps) :
    classifyThickenedAffine c0 c1 eps y = .decide0 := by
  have hLt : y < c1 - eps := by omega
  unfold classifyThickenedAffine
  exact ite_of_true ⟨hy, hLt⟩

theorem thickened_affine_decide1_sound {c0 c1 eps y : Int}
    (hSep : c0 + 2 * eps < c1) (hy : c1 - eps ≤ y) :
    classifyThickenedAffine c0 c1 eps y = .decide1 := by
  have hGt : c0 + eps < y := by omega
  have hNot0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
  unfold classifyThickenedAffine
  rw [ite_of_false hNot0]
  exact ite_of_true ⟨hy, hGt⟩

theorem thickened_affine_boundary_abstains {c0 c1 eps y : Int}
    (hLo : c1 - eps ≤ y) (hHi : y ≤ c0 + eps) :
    classifyThickenedAffine c0 c1 eps y = .abstainNoRule := by
  have hNot0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
  have hNot1 : ¬ (c1 - eps ≤ y ∧ c0 + eps < y) := by omega
  unfold classifyThickenedAffine
  rw [ite_of_false hNot0, ite_of_false hNot1]

theorem thickened_affine_far_exterior_decided :
    classifyThickenedAffine 0 10 2 (-100) = .decide0 ∧
    classifyThickenedAffine 0 10 2 100 = .decide1 := by
  decide

theorem thickened_affine_dyadic_covering_bound (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps) (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps) := by
  have hMul : (N : Int) * cellWidth ≤ (N : Int) * (2 * eps) :=
    Int.mul_le_mul_of_nonneg_left hwidth hN
  exact Int.le_trans hcover hMul

/-! ## 8.5 `TFQ-0570` Boolean Firewall, `TFQ-0566` Cut Equivalence & `TFQ-0555` Antisymmetry -/

structure ReceiptStandingModel where
  jurisdiction  : Nat
  appealAllowed : Bool
  verifyReceipt : Bool → Bool

def modelWithStanding : ReceiptStandingModel :=
  { jurisdiction := 1, appealAllowed := true, verifyReceipt := fun _ => true }

def modelWithoutStanding : ReceiptStandingModel :=
  { jurisdiction := 0, appealAllowed := false, verifyReceipt := fun _ => true }

theorem receipt_verification_independent_of_jurisdiction :
    (∀ digest : Bool,
      modelWithStanding.verifyReceipt digest = modelWithoutStanding.verifyReceipt digest) ∧
    modelWithStanding.jurisdiction ≠ modelWithoutStanding.jurisdiction ∧
    modelWithStanding.appealAllowed ≠ modelWithoutStanding.appealAllowed := by
  decide

theorem irrefl_cut_iff_observer_separates {X : Type} [DecidableEq X] (x y : X) :
    x ≠ y ↔ ∃ obs : X → Bool, obs x ≠ obs y := by
  constructor
  · intro hne
    refine ⟨fun z => z == x, ?_⟩
    have hx : (x == x) = true := beq_self_eq_true x
    have hy : (y == x) = false := beq_false_of_ne hne.symm
    dsimp only
    rw [hx, hy]
    exact Bool.noConfusion
  · rintro ⟨obs, hobs⟩ heq
    apply hobs
    rw [heq]

def antisymExcess (e : Fin 3 → Fin 3 → Int) (x y : Fin 3) : Int :=
  e x y - e y x

theorem antisym_excess_loop_zero (e : Fin 3 → Fin 3 → Int) (x : Fin 3) :
    antisymExcess e x x = 0 := by
  unfold antisymExcess
  omega

theorem antisym_excess_skew (e : Fin 3 → Fin 3 → Int) (x y : Fin 3) :
    antisymExcess e x y + antisymExcess e y x = 0 := by
  unfold antisymExcess
  omega

theorem antisym_excess_raising_is_coboundary (e : Fin 3 → Fin 3 → Int) (g : Fin 3 → Int)
    (x y : Fin 3) :
    antisymExcess (fun u v => e u v + (g u - g v)) x y =
      antisymExcess e x y + 2 * (g x - g y) := by
  unfold antisymExcess
  dsimp only
  omega

theorem carrier_identification_breaks_same23_loop :
    let e : Fin 3 → Fin 3 → Int := fun _ _ => 0
    let eIdent : Fin 3 → Fin 3 → Int := fun u v =>
      if u == 0 && v == 1 then 1 else e u v
    antisymExcess eIdent 0 1 + antisymExcess eIdent 1 2 + antisymExcess eIdent 2 0 ≠ 0 := by
  decide

/-! ## 8.6 Explicit Open-Frontier Register Export (`GEN-WDP-O01..O05`, `OWE-*`) -/

inductive FrontierStatus where
  | openObligation
  deriving DecidableEq, Repr

inductive FrontierId where
  | owe05
  | glyphSpellingBridge
  | seeds15Partial
  | genWdpO01
  | genWdpO02
  | genWdpO03
  | genWdpO04
  | genWdpO05
  | owe06Window
  | owe4264
  | tfq0330
  | owe350
  | r7Img10
  deriving DecidableEq, Repr

def frontierStatusOf : FrontierId → FrontierStatus
  | _ => .openObligation

theorem all_frontier_items_remain_open (fid : FrontierId) :
    frontierStatusOf fid = .openObligation := rfl

end GenesisAtlas.Ch08

