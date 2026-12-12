import Aleph.«1.1.0.0.28.FiniteHermitianization»
import WitnessedDifference.LggrIFiveTraceSource
import Aleph.«1.1.0.0.21.EvaluatorGluingDefect»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIMetricDefinitions.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! E1: exact metric definitions with explicit admission and denominator rules.
The source count partition is transported from Omega's existing constructive proof.
RKE is a kernel-mass discrepancy; the deprecated Python report.rke alias is only
the absolute pass-rate gap. The scalar formula and checked kernel interface are
kept separate. No exponential weight realization or empirical claim is made. -/
namespace WitnessedDifference.LggrIMetricDefinitions
open FiniteHermitianization
local instance : NatCast Q := ⟨fun n => Q.ofInt (Int.ofNat n)⟩
local instance : IntCast Q := ⟨Q.ofInt⟩

def qAbs (a : Q) : Q := if a < 0 then -a else a

theorem qAbs_zero_iff (a : Q) : qAbs a = 0 ↔ a = 0 := by
  unfold qAbs
  split
  · constructor
    · intro h; have hn := congrArg (fun x : Q => -x) h
      simpa only [Q.neg_neg,Q.neg_zero] using hn
    · intro h; rw [h,Q.neg_zero]
  · exact Iff.rfl

theorem q_cast_sub (a b : Int) : Q.ofInt (a-b) = Q.ofInt a - Q.ofInt b := by
  apply Quotient.sound
  change RawRat.equiv (RawRat.ofInt (a-b)) (RawRat.sub (RawRat.ofInt a) (RawRat.ofInt b))
  dsimp [RawRat.equiv,RawRat.ofInt,RawRat.sub]
  int_ring

namespace Source
open PaperAE004
def isNGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == -1
def isPGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == 1
def isZDR (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == 0

structure EvalTriple where
  e1 : Bool
  e2 : Bool
  eg : Bool

def isNGDTriple (t : EvalTriple) : Bool := isNGD t.e1 t.e2 t.eg
def isPGDTriple (t : EvalTriple) : Bool := isPGD t.e1 t.e2 t.eg
def isZDRTriple (t : EvalTriple) : Bool := isZDR t.e1 t.e2 t.eg

def classCount (cls : EvalTriple → Bool) : List EvalTriple → Nat
  | [] => 0
  | x :: xs => (if cls x then 1 else 0) + classCount cls xs

end Source
open EvaluatorGluingDefect

def toOmega (t : Source.EvalTriple) : EvalTriple := ⟨t.e1,t.e2,t.eg⟩

theorem source_ngd (t : Source.EvalTriple) : Source.isNGDTriple t = ngd (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem source_pgd (t : Source.EvalTriple) : Source.isPGDTriple t = pgd (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem source_zdr (t : Source.EvalTriple) : Source.isZDRTriple t = zdr (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem source_class_count (s : List Source.EvalTriple)
    (cls : Source.EvalTriple → Bool) (p : EvalTriple → Bool)
    (h : ∀ t, cls t = p (toOmega t)) :
    Source.classCount cls s = cnt p (s.map toOmega) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    simp only [Source.classCount,List.map_cons,cnt,h,ih]
    cases p (toOmega t) <;> rfl

theorem E1_ngd_pgd_zdr_partition (samples : List Source.EvalTriple) :
    Source.classCount Source.isNGDTriple samples +
    Source.classCount Source.isPGDTriple samples +
    Source.classCount Source.isZDRTriple samples = samples.length := by
  rw [source_class_count samples _ _ source_ngd,
      source_class_count samples _ _ source_pgd,
      source_class_count samples _ _ source_zdr]
  have h := defect_kinds_partition_length (samples.map toOmega)
  have hl : (samples.map toOmega).length = samples.length := List.length_map toOmega
  omega

structure NonemptySample where
  traces : List EvalTriple
  positive : 0 < traces.length

def countRate (n d : Nat) : Q := (n : Q) / (d : Q)
def ngdConditional (ts : List EvalTriple) : Option Q :=
  if cnt loc ts = 0 then none else some (countRate (cnt ngd ts) (cnt loc ts))
structure MetricReport where
  size : Nat
  lpr : Q
  gpr : Q
  meanDelta : Q
  ngdAll : Q
  ngdCond : Option Q
  pgdRate : Q
  zdrRate : Q
  egdRate : Q
  deriving DecidableEq

def rates (s : NonemptySample) : MetricReport :=
  let ts := s.traces
  let n := ts.length
  ⟨n, countRate (cnt loc ts) n, countRate (cnt gpass ts) n,
   (sumDelta ts : Q) / (n : Q), countRate (cnt ngd ts) n,
   ngdConditional ts, countRate (cnt pgd ts) n, countRate (cnt zdr ts) n,
   countRate (cnt ngd ts + cnt pgd ts) n⟩

def metrics (ts : List EvalTriple) : Option MetricReport :=
  if h : 0 < ts.length then some (rates ⟨ts,h⟩) else none

theorem empty_sample_refused : metrics [] = none := rfl

theorem nonempty_sample_accepted (ts : List EvalTriple) (h : 0 < ts.length) :
    metrics ts = some (rates ⟨ts,h⟩) := by simp only [metrics,dif_pos h]

theorem E1_rate_definitions (s : NonemptySample) :
    (rates s).lpr = countRate (cnt loc s.traces) s.traces.length ∧
    (rates s).gpr = countRate (cnt gpass s.traces) s.traces.length ∧
    (rates s).meanDelta = (sumDelta s.traces : Q) / (s.traces.length : Q) ∧
    (rates s).ngdAll = countRate (cnt ngd s.traces) s.traces.length ∧
    (rates s).pgdRate = countRate (cnt pgd s.traces) s.traces.length ∧
    (rates s).zdrRate = countRate (cnt zdr s.traces) s.traces.length ∧
    (rates s).egdRate = countRate (cnt ngd s.traces + cnt pgd s.traces) s.traces.length :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem conditional_ngd_none_iff (ts : List EvalTriple) :
    ngdConditional ts = none ↔ cnt loc ts = 0 := by
  simp [ngdConditional]

theorem conditional_ngd_formula (ts : List EvalTriple) (h : cnt loc ts ≠ 0) :
    ngdConditional ts = some (countRate (cnt ngd ts) (cnt loc ts)) := by
  simp only [ngdConditional,if_neg h]

theorem absolute_defect_rate_from_omega (s : NonemptySample) :
    (rates s).egdRate = countRate (egd s.traces) s.traces.length := by
  unfold rates
  rw [egd_eq_ngd_add_pgd]

theorem sub_div (a b c : Q) : a/c - b/c = (a-b)/c := by
  simp only [Q.div_def,Q.sub_eq_add_neg,Q.add_mul,Q.neg_mul]

theorem normalized_count_balance (s : NonemptySample) :
    (rates s).gpr - (rates s).lpr = (rates s).meanDelta := by
  change (cnt gpass s.traces : Q)/(s.traces.length : Q) -
    (cnt loc s.traces : Q)/(s.traces.length : Q) = _
  rw [sub_div]
  have h := congrArg (fun z : Int => (z : Q)) (global_minus_local_eq_sumDelta s.traces)
  change Q.ofInt ((cnt gpass s.traces : Int) - cnt loc s.traces) = Q.ofInt (sumDelta s.traces) at h
  rw [q_cast_sub] at h
  change (Q.ofInt (Int.ofNat (cnt gpass s.traces)) - Q.ofInt (Int.ofNat (cnt loc s.traces))) /
    Q.ofInt (Int.ofNat s.traces.length) = Q.ofInt (sumDelta s.traces) / Q.ofInt (Int.ofNat s.traces.length)
  exact congrArg (fun z : Q => z / Q.ofInt (Int.ofNat s.traces.length)) h

def absolutePassRateGap (s : NonemptySample) : Q := qAbs (rates s).meanDelta

theorem pass_rate_gap_formula (s : NonemptySample) :
    absolutePassRateGap s = qAbs ((rates s).gpr - (rates s).lpr) := by
  rw [normalized_count_balance]; rfl

/-- Exact mathematical value of the published decimal default 1e-12. -/
def defaultEpsilon : Q := 1 / 1000000000000

def rke (direct composed : Q) : Q := qAbs (direct-composed)
/-- Preserve the source scalar formula; refuse its zero denominator explicitly. -/
def nrke (direct composed epsilon : Q) : Option Q :=
  if direct + epsilon = 0 then none
  else some (rke direct composed / (direct + epsilon))

theorem rke_zero_iff (a b : Q) : rke a b = 0 ↔ a = b := by
  unfold rke
  rw [qAbs_zero_iff]
  constructor
  · intro h
    exact Q.eq_of_sub_eq_zero h
  · intro h; subst b; exact Q.sub_self a

theorem nrke_zero_denominator (a b e : Q) (h : a+e=0) : nrke a b e = none := by
  simp only [nrke,if_pos h]

theorem nrke_formula (a b e : Q) (h : a+e≠0) :
    nrke a b e = some (qAbs (a-b) / (a+e)) := by
  simp only [nrke,if_neg h,rke]

theorem nrke_defined_iff (a b e : Q) : nrke a b e ≠ none ↔ a+e≠0 := by
  simp [nrke]

theorem default_epsilon_positive : 0 < defaultEpsilon := by decide +kernel

inductive KernelMode where
  | action | proposalCostRisk | hybrid
  deriving DecidableEq, Repr
structure KernelValue where
  mode : KernelMode
  mass : Q
structure KernelError where
  absolute : Q
  normalized : Q
  denominator : Q
  deriving DecidableEq

def checkedKernelMetrics (a b : KernelValue) (e : Q := defaultEpsilon) : Option KernelError :=
  if a.mode ≠ b.mode then none
  else if a.mass < 0 ∨ b.mass < 0 ∨ e < 0 then none
  else (nrke a.mass b.mass e).map (fun n => ⟨rke a.mass b.mass,n,a.mass+e⟩)

theorem mismatched_modes_refused (a b : KernelValue) (e : Q) (h : a.mode ≠ b.mode) :
    checkedKernelMetrics a b e = none := by
  simp only [checkedKernelMetrics,if_pos h]

theorem checked_kernel_formula (a b : KernelValue) (e : Q)
    (hm : a.mode = b.mode) (ha : ¬ a.mass < 0) (hb : ¬ b.mass < 0)
    (he : ¬ e < 0) (hd : a.mass+e≠0) :
    checkedKernelMetrics a b e = some ⟨qAbs (a.mass-b.mass),
      qAbs (a.mass-b.mass)/(a.mass+e),a.mass+e⟩ := by
  simp [checkedKernelMetrics,hm,ha,hb,he,nrke,hd,rke]

/-- The deprecated report alias's value differs from unnormalized kernel RKE. -/
def twoNegative : NonemptySample :=
  ⟨[⟨true,true,false⟩,⟨true,true,false⟩],by decide⟩

theorem rate_gap_is_not_kernel_error :
    absolutePassRateGap twoNegative = 1 ∧ rke 0 2 = 2 ∧
    absolutePassRateGap twoNegative ≠ rke 0 2 := by decide +kernel

theorem zero_kernels_default_normalization : nrke 0 0 defaultEpsilon = some 0 := by decide +kernel

theorem zero_direct_positive_composed : nrke 0 2 defaultEpsilon = some 2000000000000 := by decide +kernel

theorem zero_epsilon_zero_direct_refused : nrke 0 2 0 = none := by decide +kernel

end WitnessedDifference.LggrIMetricDefinitions
