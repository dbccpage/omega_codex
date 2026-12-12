import Aleph.«1.1.0.0.101.LggrIEvaluatorResidual»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIFullResidual.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! LGGR I D3: exact four-term correction when both evaluator and weight gluing
fail. G1 reindexes the independent finite corpora; neither G2 nor G3 is assumed.
The real-exponential realization and operational corpus adequacy are separate. -/
namespace WitnessedDifference.LggrIFullResidual
open PathSum LggrIKernelComposition LggrIEvaluatorResidual

namespace Source
open LggrIEvaluatorResidual.Source
def correctedCompositeContribution {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) : Int :=
  (localEval p + deltaEval p) * (localWeight p + deltaWeight p)

def fullyCorrectedExpansion {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) : Int :=
  localEval p * localWeight p +
  deltaEval p * localWeight p +
  localEval p * deltaWeight p +
  deltaEval p * deltaWeight p

theorem pointwise_full_defect_expansion {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) :
    correctedCompositeContribution localEval deltaEval localWeight deltaWeight p =
      fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight p := by
  simp [
    correctedCompositeContribution,
    fullyCorrectedExpansion,
    Int.add_mul,
    Int.mul_add,
    Int.add_assoc,
    Int.add_left_comm,
    Int.add_comm
  ]

theorem fully_corrected_kernel_identity {α : Type}
    (rows : List (List α))
    (localEval deltaEval localWeight deltaWeight : α → Int) :
    flatKernel rows
        (correctedCompositeContribution localEval deltaEval localWeight deltaWeight) =
      flatKernel rows
        (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight) := by
  unfold flatKernel
  exact list_sum_map_congr_mem (flatten rows)
    (correctedCompositeContribution localEval deltaEval localWeight deltaWeight)
    (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight)
    (fun p _hp =>
      pointwise_full_defect_expansion localEval deltaEval localWeight deltaWeight p)
end Source

def weightDefect (wg wr wl : Int) : Int := wg - wr * wl

theorem weight_reconstruct (wg wr wl : Int) :
    wr * wl + weightDefect wg wr wl = wg := by
  unfold weightDefect
  omega

theorem pointwise_four_term (eg er el : Bool) (wg wr wl : Int) :
    evaluated intAmps eg wg =
      (evaluated intAmps er wr * evaluated intAmps el wl) +
      defect eg er el * (wr * wl) +
      bit (er && el) * weightDefect wg wr wl +
      defect eg er el * weightDefect wg wr wl := by
  have h := Source.pointwise_full_defect_expansion
    (fun _ : Unit => bit (er && el)) (fun _ => defect eg er el)
    (fun _ => wr * wl) (fun _ => weightDefect wg wr wl) ()
  simp only [Source.correctedCompositeContribution, Source.fullyCorrectedExpansion,
    local_add_defect, weight_reconstruct] at h
  rw [evaluated_eq_bit_mul, ← evaluated_int_product, evaluated_eq_bit_mul]
  exact h

/-- A supplied additive inverse constructs the weight discrepancy from actual weights. -/
def carrierWeightDefect {A : Type} (C : AmpCarrier A) (neg : A → A) (wg product : A) : A :=
  C.add wg (neg product)

theorem carrier_weight_reconstruct {A : Type} (C : AmpCarrier A) (neg : A → A)
    (cancel : ∀ w, C.add w (neg w) = C.zero) (wg product : A) :
    C.add product (carrierWeightDefect C neg wg product) = wg := by
  unfold carrierWeightDefect
  rw [← C.add_assoc, C.add_comm product wg, C.add_assoc, cancel,
    C.add_comm wg C.zero, C.zero_add]

theorem evaluated_add {A : Type} (C : AmpCarrier A) (e : Bool) (x y : A) :
    evaluated C e (C.add x y) = C.add (evaluated C e x) (evaluated C e y) := by
  cases e <;> simp only [evaluated, ↓reduceIte]
  exact (C.zero_add C.zero).symm

theorem pointwise_four_term_carrier {A : Type} (C : AmpCarrier A) (neg : A → A)
    (cancel : ∀ w, C.add w (neg w) = C.zero)
    (eg er el : Bool) (wg wr wl : A) :
    evaluated C eg wg =
      C.add (C.add (C.add
        (C.mul (evaluated C er wr) (evaluated C el wl))
        (weightedResidual C neg eg (er && el) (C.mul wr wl)))
        (evaluated C (er && el) (carrierWeightDefect C neg wg (C.mul wr wl))))
        (weightedResidual C neg eg (er && el) (carrierWeightDefect C neg wg (C.mul wr wl))) := by
  conv => lhs; rw [← carrier_weight_reconstruct C neg cancel wg (C.mul wr wl)]
  rw [evaluated_add, weighted_residual_identity C neg cancel eg (er && el),
    weighted_residual_identity C neg cancel eg (er && el), evaluated_product]
  exact (C.add_assoc _ _ _).symm

theorem carrier_weight_int (wg wr wl : Int) :
    carrierWeightDefect intAmps (fun x => -x) wg (wr * wl) = weightDefect wg wr wl := by
  simp [carrierWeightDefect, weightDefect, intAmps, Int.sub_eq_add_neg]

section Kernel
variable {State Boundary : Type} {toState : Boundary → State} {a c : State}
  {Path : State → State → Type}

theorem D3_fully_corrected_independent_kernel
    [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (wg : Path a c → Int) (wr : (b : Boundary) → Path (toState b) c → Int)
    (wl : (b : Boundary) → Path a (toState b) → Int)
    (eg : Path a c → Bool) (er : (b : Boundary) → Path (toState b) c → Bool)
    (el : (b : Boundary) → Path a (toState b) → Bool) :
    sum intAmps global.items (fun p => evaluated intAmps (eg p) (wg p)) =
      sum intAmps bs.items (fun b =>
        (sum intAmps (rights b).items (fun r => evaluated intAmps (er b r) (wr b r))) *
        (sum intAmps (lefts b).items (fun l => evaluated intAmps (el b l) (wl b l)))) +
      sum intAmps (pairCorpus bs rights lefts).items (fun p =>
        defect (eg (g1.concat p.2.1 p.2.2)) (er p.1 p.2.1) (el p.1 p.2.2) *
          (wr p.1 p.2.1 * wl p.1 p.2.2)) +
      sum intAmps (pairCorpus bs rights lefts).items (fun p =>
        bit (er p.1 p.2.1 && el p.1 p.2.2) *
          weightDefect (wg (g1.concat p.2.1 p.2.2)) (wr p.1 p.2.1) (wl p.1 p.2.2)) +
      sum intAmps (pairCorpus bs rights lefts).items (fun p =>
        defect (eg (g1.concat p.2.1 p.2.2)) (er p.1 p.2.1) (el p.1 p.2.2) *
          weightDefect (wg (g1.concat p.2.1 p.2.2)) (wr p.1 p.2.1) (wl p.1 p.2.2)) := by
  rw [sum_perm intAmps _ (independent_corpus_reindexing g1 global bs rights lefts)]
  change sum intAmps ((pairCorpus bs rights lefts).items.map (g1_set_isomorphism g1).invFun) _ = _
  rw [sum_map]
  calc
    _ = sum intAmps (pairCorpus bs rights lefts).items (fun p =>
        (evaluated intAmps (er p.1 p.2.1) (wr p.1 p.2.1) *
          evaluated intAmps (el p.1 p.2.2) (wl p.1 p.2.2)) +
        defect (eg (g1.concat p.2.1 p.2.2)) (er p.1 p.2.1) (el p.1 p.2.2) *
          (wr p.1 p.2.1 * wl p.1 p.2.2) +
        bit (er p.1 p.2.1 && el p.1 p.2.2) *
          weightDefect (wg (g1.concat p.2.1 p.2.2)) (wr p.1 p.2.1) (wl p.1 p.2.2) +
        defect (eg (g1.concat p.2.1 p.2.2)) (er p.1 p.2.1) (el p.1 p.2.2) *
          weightDefect (wg (g1.concat p.2.1 p.2.2)) (wr p.1 p.2.1) (wl p.1 p.2.2)) := by
      apply sum_congr
      intro ⟨b,r,l⟩
      exact pointwise_four_term (eg (g1.concat r l)) (er b r) (el b l) (wg (g1.concat r l)) (wr b r) (wl b l)
    _ = _ := by
      rw [sum_int_add, sum_int_add, sum_int_add]
      exact congrArg (fun t : Int => ((t + _) + _) + _)
        (pair_sum_product intAmps bs rights lefts
          (fun b r => evaluated intAmps (er b r) (wr b r))
          (fun b l => evaluated intAmps (el b l) (wl b l)))

theorem D3_fully_corrected_over_carrier
    {A : Type} (C : AmpCarrier A) (neg : A → A)
    (cancel : ∀ w, C.add w (neg w) = C.zero)
    [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (wg : Path a c → A) (wr : (b : Boundary) → Path (toState b) c → A)
    (wl : (b : Boundary) → Path a (toState b) → A)
    (eg : Path a c → Bool) (er : (b : Boundary) → Path (toState b) c → Bool)
    (el : (b : Boundary) → Path a (toState b) → Bool) :
    sum C global.items (fun p => evaluated C (eg p) (wg p)) =
      C.add (C.add (C.add
        (sum C bs.items (fun b => C.mul
          (sum C (rights b).items (fun r => evaluated C (er b r) (wr b r)))
          (sum C (lefts b).items (fun l => evaluated C (el b l) (wl b l)))))
        (sum C (pairCorpus bs rights lefts).items (fun p =>
          weightedResidual C neg (eg (g1.concat p.2.1 p.2.2))
            (er p.1 p.2.1 && el p.1 p.2.2) (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2)))))
        (sum C (pairCorpus bs rights lefts).items (fun p =>
          evaluated C (er p.1 p.2.1 && el p.1 p.2.2)
            (carrierWeightDefect C neg (wg (g1.concat p.2.1 p.2.2))
              (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2))))))
        (sum C (pairCorpus bs rights lefts).items (fun p =>
          weightedResidual C neg (eg (g1.concat p.2.1 p.2.2))
            (er p.1 p.2.1 && el p.1 p.2.2)
            (carrierWeightDefect C neg (wg (g1.concat p.2.1 p.2.2))
              (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2))))) := by
  rw [sum_perm C _ (independent_corpus_reindexing g1 global bs rights lefts)]
  change sum C ((pairCorpus bs rights lefts).items.map (g1_set_isomorphism g1).invFun) _ = _
  rw [sum_map]
  calc
    _ = sum C (pairCorpus bs rights lefts).items (fun p =>
      C.add (C.add (C.add
        (C.mul (evaluated C (er p.1 p.2.1) (wr p.1 p.2.1))
          (evaluated C (el p.1 p.2.2) (wl p.1 p.2.2)))
        (weightedResidual C neg (eg (g1.concat p.2.1 p.2.2))
          (er p.1 p.2.1 && el p.1 p.2.2) (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2))))
        (evaluated C (er p.1 p.2.1 && el p.1 p.2.2)
          (carrierWeightDefect C neg (wg (g1.concat p.2.1 p.2.2))
            (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2)))))
        (weightedResidual C neg (eg (g1.concat p.2.1 p.2.2))
          (er p.1 p.2.1 && el p.1 p.2.2)
          (carrierWeightDefect C neg (wg (g1.concat p.2.1 p.2.2))
            (C.mul (wr p.1 p.2.1) (wl p.1 p.2.2))))) := by
      apply sum_congr
      intro ⟨b,r,l⟩
      exact pointwise_four_term_carrier C neg cancel (eg (g1.concat r l))
        (er b r) (el b l) (wg (g1.concat r l)) (wr b r) (wl b l)
    _ = _ := by
      rw [sum_add, sum_add, sum_add]
      exact congrArg (fun t => C.add (C.add (C.add t _) _) _)
        (pair_sum_product C bs rights lefts
          (fun b r => evaluated C (er b r) (wr b r))
          (fun b l => evaluated C (el b l) (wl b l)))

end Kernel

namespace Example
open LggrIKernelComposition.Example
-- Both hypotheses fail, while the independently supplied finite corpus is retained.
def fullWeight (p : Path .start .finish) : Int := wg p + 2
def globalPass := LggrIEvaluatorResidual.Example.globalPass

theorem g2_fails : fullWeight (g1.concat (b:=false) false false) ≠ wr false false * wl false false := by decide

theorem g3_fails : globalPass (g1.concat (b:=false) false false) ≠ (true && true) := by decide

def globalTotal : Int := sum intAmps global.items (fun p => evaluated intAmps (globalPass p) (fullWeight p))
def localTotal : Int := sum intAmps bools.items (fun b => (sum intAmps (rights b).items (wr b)) * (sum intAmps (lefts b).items (wl b)))
def evalResidual : Int := sum intAmps (pairCorpus bools rights lefts).items (fun p =>
  defect (globalPass (g1.concat p.2.1 p.2.2)) true true * (wr p.1 p.2.1 * wl p.1 p.2.2))
def weightResidual : Int := sum intAmps (pairCorpus bools rights lefts).items (fun p =>
  bit (true && true) * weightDefect (fullWeight (g1.concat p.2.1 p.2.2)) (wr p.1 p.2.1) (wl p.1 p.2.2))
def crossResidual : Int := sum intAmps (pairCorpus bools rights lefts).items (fun p =>
  defect (globalPass (g1.concat p.2.1 p.2.2)) true true *
    weightDefect (fullWeight (g1.concat p.2.1 p.2.2)) (wr p.1 p.2.1) (wl p.1 p.2.2))

theorem example_four_term_identity : globalTotal = localTotal + evalResidual + weightResidual + crossResidual :=
  D3_fully_corrected_independent_kernel g1 global bools rights lefts fullWeight wr wl
    globalPass (fun _ _ => true) (fun _ _ => true)

theorem example_generic_four_term_identity : globalTotal = localTotal + evalResidual + weightResidual + crossResidual := by
  have h := D3_fully_corrected_over_carrier intAmps (fun x => -x) (fun w => Int.add_right_neg w)
    g1 global bools rights lefts fullWeight wr wl globalPass (fun _ _ => true) (fun _ _ => true)
  simp only [residual_int_eq_delta_mul, evaluated_eq_bit_mul] at h
  exact h

theorem example_four_terms_nonzero : globalTotal = 63 ∧ localTotal = 63 ∧
    evalResidual = -10 ∧ weightResidual = 12 ∧ crossResidual = -2 := by decide

theorem cross_term_is_required : globalTotal ≠ localTotal + evalResidual + weightResidual := by decide
end Example

end WitnessedDifference.LggrIFullResidual
