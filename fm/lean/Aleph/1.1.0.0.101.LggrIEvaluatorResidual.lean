import WitnessedDifference.LggrIKernelComposition
import Aleph.«1.1.0.0.21.EvaluatorGluingDefect»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIEvaluatorResidual.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! LGGR I D2: retain the published integer residual proof, reconstruct its
independent global-corpus bridge, and derive a carrier-general weighted residual
identity with an explicit additive inverse. G3 is not assumed. Real-exponential
weight realization and operational corpus adequacy are separate obligations. -/
namespace WitnessedDifference.LggrIEvaluatorResidual
open PathSum LggrIKernelComposition

/-! Exact published definitions and proof terms, under a nested namespace. -/
namespace Source
def flatten {α : Type} : List (List α) → List α
  | [] => []
  | row :: rows => row ++ flatten rows

def flatKernel {α : Type} (rows : List (List α)) (contribution : α → Int) : Int :=
  ((flatten rows).map contribution).sum

theorem list_sum_map_congr_mem {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      have hx : x ∈ x :: xs := by simp
      have htail : ∀ y, y ∈ xs → f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      simp [h x hx, ih htail]

def weightedKernel {α : Type}
    (rows : List (List α)) (eval weight : α → Int) : Int :=
  flatKernel rows (fun p => eval p * weight p)

def evaluatorResidual {α : Type}
    (rows : List (List α)) (delta weight : α → Int) : Int :=
  flatKernel rows (fun p => delta p * weight p)

theorem pointwise_eval_defect_identity {α : Type}
    (localEval delta weight : α → Int) (p : α) :
    (localEval p + delta p) * weight p =
      localEval p * weight p + delta p * weight p := by
  rw [Int.add_mul]

theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum =
      (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      simp [ih, Int.add_assoc, Int.add_left_comm]

theorem defect_corrected_kernel_identity {α : Type}
    (rows : List (List α)) (localEval delta weight : α → Int) :
    weightedKernel rows (fun p => localEval p + delta p) weight =
      weightedKernel rows localEval weight + evaluatorResidual rows delta weight := by
  unfold weightedKernel evaluatorResidual flatKernel
  calc
    ((flatten rows).map (fun p => (localEval p + delta p) * weight p)).sum
        = ((flatten rows).map
            (fun p => localEval p * weight p + delta p * weight p)).sum := by
            exact list_sum_map_congr_mem (flatten rows)
              (fun p => (localEval p + delta p) * weight p)
              (fun p => localEval p * weight p + delta p * weight p)
              (fun p _hp => pointwise_eval_defect_identity localEval delta weight p)
    _ = ((flatten rows).map (fun p => localEval p * weight p)).sum +
          ((flatten rows).map (fun p => delta p * weight p)).sum :=
            list_sum_map_add (flatten rows)
              (fun p => localEval p * weight p)
              (fun p => delta p * weight p)
end Source

def bit (b : Bool) : Int := if b then 1 else 0
def defect (eg er el : Bool) : Int := bit eg - bit (er && el)

theorem evaluated_eq_bit_mul (e : Bool) (w : Int) :
    evaluated intAmps e w = bit e * w := by
  cases e <;> simp [evaluated,bit,intAmps]

theorem local_add_defect (eg er el : Bool) :
    bit (er && el) + defect eg er el = bit eg := by
  cases eg <;> cases er <;> cases el <;> rfl

theorem pointwise_residual (eg er el : Bool) (w : Int) :
    evaluated intAmps eg w = evaluated intAmps (er && el) w + defect eg er el * w := by
  rw [evaluated_eq_bit_mul,evaluated_eq_bit_mul,← local_add_defect eg er el]
  exact Source.pointwise_eval_defect_identity (fun _ : Unit => bit (er && el))
    (fun _ => defect eg er el) (fun _ => w) ()

#print axioms pointwise_residual

theorem evaluated_int_product (er el : Bool) (wr wl : Int) :
    evaluated intAmps (er && el) (wr * wl) =
      evaluated intAmps er wr * evaluated intAmps el wl :=
  evaluated_product intAmps er el wr wl

theorem sum_int_add {X : Type} (xs : List X) (f g : X → Int) :
    sum intAmps xs (fun x => f x + g x) = sum intAmps xs f + sum intAmps xs g :=
  sum_add intAmps xs f g


/-- A weighted Boolean disagreement, using an admitted additive inverse. -/
def weightedResidual {A : Type} (C : AmpCarrier A) (neg : A → A)
    (eg localPass : Bool) (w : A) : A :=
  if eg then (if localPass then C.zero else w)
  else (if localPass then neg w else C.zero)

theorem weighted_residual_identity {A : Type} (C : AmpCarrier A) (neg : A → A)
    (cancel : ∀ w, C.add w (neg w) = C.zero) (eg localPass : Bool) (w : A) :
    evaluated C eg w = C.add (evaluated C localPass w) (weightedResidual C neg eg localPass w) := by
  cases eg <;> cases localPass <;> simp only [evaluated, weightedResidual, ↓reduceIte]
  · exact ((C.add_comm _ _).trans (C.zero_add _)).symm
  · exact (cancel w).symm
  · exact (C.zero_add _).symm
  · exact ((C.add_comm _ _).trans (C.zero_add _)).symm

theorem residual_int_eq_delta_mul (eg er el : Bool) (w : Int) :
    weightedResidual intAmps (fun x => -x) eg (er && el) w = defect eg er el * w := by
  cases eg <;> cases er <;> cases el <;> simp [weightedResidual, defect, bit, intAmps]

theorem defect_eq_existing (eg er el : Bool) :
    defect eg er el = EvaluatorGluingDefect.delta ⟨er,el,eg⟩ := by
  cases eg <;> cases er <;> cases el <;> rfl

section Kernel
variable {State Boundary : Type} {toState : Boundary → State} {a c : State}
  {Path : State → State → Type}

/-- D2 needs G1 and G2, while the evaluator defect records failure of G3. -/
theorem D2_defect_corrected_independent_kernel
    [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (wg : Path a c → Int)
    (wr : (b : Boundary) → Path (toState b) c → Int)
    (wl : (b : Boundary) → Path a (toState b) → Int)
    (eg : Path a c → Bool)
    (er : (b : Boundary) → Path (toState b) c → Bool)
    (el : (b : Boundary) → Path a (toState b) → Bool)
    (g2 : ∀ b r l, wg (g1.concat (b := b) r l) = wr b r * wl b l) :
    sum intAmps global.items (fun p => evaluated intAmps (eg p) (wg p)) =
      sum intAmps bs.items (fun b =>
        (sum intAmps (rights b).items (fun r => evaluated intAmps (er b r) (wr b r))) *
        (sum intAmps (lefts b).items (fun l => evaluated intAmps (el b l) (wl b l)))) +
      sum intAmps (pairCorpus bs rights lefts).items (fun p =>
        defect (eg (g1.concat p.2.1 p.2.2)) (er p.1 p.2.1) (el p.1 p.2.2) *
          (wr p.1 p.2.1 * wl p.1 p.2.2)) := by
  rw [sum_perm intAmps _ (independent_corpus_reindexing g1 global bs rights lefts)]
  change sum intAmps ((pairCorpus bs rights lefts).items.map (g1_set_isomorphism g1).invFun) _ = _
  rw [sum_map]
  calc
    _ = sum intAmps (pairCorpus bs rights lefts).items (fun p =>
        (evaluated intAmps (er p.1 p.2.1) (wr p.1 p.2.1) *
          evaluated intAmps (el p.1 p.2.2) (wl p.1 p.2.2)) +
        defect (eg (g1.concat p.2.1 p.2.2)) (er p.1 p.2.1) (el p.1 p.2.2) *
          (wr p.1 p.2.1 * wl p.1 p.2.2)) := by
      apply sum_congr
      intro ⟨b,r,l⟩
      change evaluated intAmps (eg (g1.concat r l)) (wg (g1.concat r l)) = _
      rw [g2,pointwise_residual _ (er b r) (el b l),evaluated_int_product]
    _ = _ := by
      rw [sum_int_add]
      exact congrArg (fun t : Int => t + _)
        (pair_sum_product intAmps bs rights lefts
          (fun b r => evaluated intAmps (er b r) (wr b r))
          (fun b l => evaluated intAmps (el b l) (wl b l)))
/-- D2 needs G1 and G2, while the evaluator defect records failure of G3. -/
theorem D2_weighted_residual_over_carrier
    {A : Type} (C : AmpCarrier A) (neg : A → A)
    (cancel : ∀ w, C.add w (neg w) = C.zero)
    [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (wg : Path a c → A)
    (wr : (b : Boundary) → Path (toState b) c → A)
    (wl : (b : Boundary) → Path a (toState b) → A)
    (eg : Path a c → Bool)
    (er : (b : Boundary) → Path (toState b) c → Bool)
    (el : (b : Boundary) → Path a (toState b) → Bool)
    (g2 : ∀ b r l, wg (g1.concat (b := b) r l) = C.mul (wr b r) (wl b l)) :
    sum C global.items (fun p => evaluated C (eg p) (wg p)) =
      C.add (sum C bs.items (fun b => C.mul
        (sum C (rights b).items (fun r => evaluated C (er b r) (wr b r)))
        (sum C (lefts b).items (fun l => evaluated C (el b l) (wl b l)))))
      (sum C (pairCorpus bs rights lefts).items (fun p =>
        weightedResidual C neg (eg (g1.concat p.2.1 p.2.2))
          (er p.1 p.2.1 && el p.1 p.2.2) (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2)))) := by
  rw [sum_perm C _ (independent_corpus_reindexing g1 global bs rights lefts)]
  change sum C ((pairCorpus bs rights lefts).items.map (g1_set_isomorphism g1).invFun) _ = _
  rw [sum_map]
  calc
    _ = sum C (pairCorpus bs rights lefts).items (fun p => C.add
        (C.mul (evaluated C (er p.1 p.2.1) (wr p.1 p.2.1))
          (evaluated C (el p.1 p.2.2) (wl p.1 p.2.2)))
        (weightedResidual C neg (eg (g1.concat p.2.1 p.2.2))
          (er p.1 p.2.1 && el p.1 p.2.2) (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2)))) := by
      apply sum_congr
      intro ⟨b,r,l⟩
      change evaluated C (eg (g1.concat r l)) (wg (g1.concat r l)) = _
      rw [g2,weighted_residual_identity C neg cancel _ (er b r && el b l),evaluated_product]
    _ = _ := by
      rw [sum_add]
      exact congrArg (fun t => C.add t _)
        (pair_sum_product C bs rights lefts
          (fun b r => evaluated C (er b r) (wr b r))
          (fun b l => evaluated C (el b l) (wl b l)))

end Kernel
#print axioms D2_defect_corrected_independent_kernel
#print axioms D2_weighted_residual_over_carrier

namespace Example
open LggrIKernelComposition.Example
def globalPass : Path .start .finish → Bool
  | Sum.inl (false,false) => false
  | _ => true

theorem g3_fails : globalPass (g1.concat (b:=false) false false) ≠ (true && true) := by decide

theorem example_residual_identity :
    sum intAmps global.items (fun p => evaluated intAmps (globalPass p) (wg p)) =
      sum intAmps bools.items (fun b =>
        (sum intAmps (rights b).items (wr b)) * (sum intAmps (lefts b).items (wl b))) +
      sum intAmps (pairCorpus bools rights lefts).items (fun p =>
        defect (globalPass (g1.concat p.2.1 p.2.2)) true true * (wr p.1 p.2.1 * wl p.1 p.2.2)) :=
  D2_defect_corrected_independent_kernel g1 global bools rights lefts wg wr wl
    globalPass (fun _ _ => true) (fun _ _ => true) example_g2

theorem example_generic_residual_identity :
    sum intAmps global.items (fun p => evaluated intAmps (globalPass p) (wg p)) =
      sum intAmps bools.items (fun b =>
        (sum intAmps (rights b).items (wr b)) * (sum intAmps (lefts b).items (wl b))) +
      sum intAmps (pairCorpus bools rights lefts).items (fun p =>
        defect (globalPass (g1.concat p.2.1 p.2.2)) true true * (wr p.1 p.2.1 * wl p.1 p.2.2)) := by
  have h := D2_weighted_residual_over_carrier intAmps (fun x => -x) (fun w => Int.add_right_neg w)
      g1 global bools rights lefts wg wr wl globalPass
      (fun _ _ => true) (fun _ _ => true) example_g2
  simp only [residual_int_eq_delta_mul] at h
  simpa only [evaluated, ↓reduceIte, intAmps, PathAction.intPhases] using h

theorem example_totals :
    sum intAmps global.items (fun p => evaluated intAmps (globalPass p) (wg p)) = 53 ∧
    sum intAmps (pairCorpus bools rights lefts).items (fun p =>
      defect (globalPass (g1.concat p.2.1 p.2.2)) true true * (wr p.1 p.2.1 * wl p.1 p.2.2)) = -10 := by
  constructor <;> rfl

theorem weighted_cancellation_retains_two_defects :
    weightedResidual intAmps (fun x => -x) false true 5 +
      weightedResidual intAmps (fun x => -x) true false 5 = 0 ∧
    defect false true true = -1 ∧ defect true false false = 1 := by decide
end Example

end WitnessedDifference.LggrIEvaluatorResidual
