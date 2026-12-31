import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.LocalTerm
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.DegreeConcavity
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Properties
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Build
open GaussianFoundations GaussianFoundations.Motives Host NeutralBundleDegrees FiniteCoverTheory.Flags MeasureTheory ProbabilityTheory
open GaussianFoundations.Integers (placesOver PrimePlace)
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {D : PrimeDivisors W Nat.Primes} {G : Type} [Fintype G] [Nonempty G] (K : Cells D G)
  {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {S : Finset ℕ}

theorem sum_chance {p : Nat.Primes} {f : G → W.Place → ℝ} (i : ∀ γ, Integrable (f γ) (placesOver D p)) (u : ∀ γ γ', ¬K.Split p → f γ = f γ') :
    (∑ γ, ∫ ω, f γ ω ∂chance K p γ) / Nat.card G = ∫ ω, f (K.cell p ω) ω ∂placesOver D p := by
  classical
  by_cases s : K.Split p; swap
  · simp [chance, places, s, u _ (Classical.arbitrary G) s]
  have m (γ) := (K.isPart γ s).measurableSet
  simp only [chance, ProbabilityTheory.cond, places, s, true_imp_iff, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, K.law _ s, inv_inv,
    ← Finset.smul_sum, ← integral_indicator (m _), ← integral_finsetSum _ fun γ _ => (i γ).indicator (m γ)]
  simp [Set.indicator_apply]

def primesIn (S : Finset ℕ) : Finset Nat.Primes := S.preimage (fun p : Nat.Primes => p.val) Nat.Primes.coe_nat_injective.injOn

@[simp] theorem mem_primesIn {p : Nat.Primes} : p ∈ primesIn S ↔ p.val ∈ S := Finset.mem_preimage

def load (S : Finset ℕ) : Nat.Primes →₀ ℝ := ⟨primesIn S, fun p => if p.val ∈ S then 1 else 0, by simp⟩

def marks (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (ω : PrimePlace W) : W.SubspaceFlag := (C (ω.1.val, K.cell ω.1 ω.2))

variable {K}

theorem avg_marks (h : IsMarking K.Split C) (S) : Avg D (load S) 1 (marks K C) := by
  refine ⟨fun p => ite_nonneg zero_le_one le_rfl, one_pos,
    fun p => (Set.finite_range fun γ => (C (p.val, γ))).subset (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩), fun p U => ?_⟩
  by_cases s : K.Split p
  · convert IsPart.biUnion (Set.toFinite {γ | (C (p.val, γ)) ∈ U}) (K.isPart · s) using 1
    ext; simp [marks]
  · simpa only [marks, h.unsplit p _ (Classical.arbitrary G) s] using (IsMarks.const (D := D) (C (p.val, Classical.arbitrary G))).isPart p U

theorem mass_term (h : IsMarking K.Split C) (z : ∀ v : ℕ × G, v.1 ∉ S → C v = 0) (y) : (mass fun v => term K v y (C v)) =
    Motives.Averages.gain D (load S) 1 (marks K C) y + ∑ n ∈ S with ¬n.Prime, Flag.pair (C (n, Classical.arbitrary G)) y := by
  have a := avg_marks h S
  rw [mass_eq_sum (A := S) fun v n => by simp [z v n], ← Finset.sum_filter_add_sum_filter_not S Nat.Prime, Motives.Averages.gain,
    integral_loads a.nonneg (S := primesIn S) subset_rfl (Motives.Averages.integrable_gain a _)]
  refine congrArg₂ _ (Finset.sum_nbij (fun p : Nat.Primes => p.val) (fun p m => Finset.mem_filter.2 ⟨mem_primesIn.1 m, p.2⟩)
    Nat.Primes.coe_nat_injective.injOn (fun n m => have m := Finset.mem_filter.1 m; ⟨⟨n, m.2⟩, mem_primesIn.2 m.1, rfl⟩) fun p m => ?_).symm
    (Finset.sum_congr rfl fun n m => ?_)
  · simp only [term_prime]
    rw [sum_chance K (fun _ => integrable_rampPairing ..) fun γ γ' s => by rw [h.unsplit p γ γ' s]]
    simp [load, markOrder, marks, mem_primesIn.1 m]
  · have k := (Finset.mem_filter.1 m).2
    simp -failIfUnchanged [term_generic K (v := (n, _)) _ _ k, h.unsplit n _ (Classical.arbitrary G) (mt K.prime k), Flag.pair_comm]

theorem isLoc (h : IsMarking K.Split C) : IsLoc fun y => mass fun v => term K v (y) (C v) := by
  obtain ⟨S, z⟩ := h.supp
  simp only [mass_term h z]
  induction S.filter (¬·.Prime) using Finset.cons_induction with
  | empty => simpa using isLoc_gain (avg_marks h S)
  | cons n T _ ih => convert ih.add_pair (C (n, Classical.arbitrary G)) using 2; rw [Finset.sum_cons]; ring

theorem term_top (v m) : term K v (GaussianFoundations.Flag.ind ⊤) m = GaussianFoundations.Flag.mean m := by
  simpa [shift_origin, show term K v 0 m = 0 by simpa using (isTerm K v).map_dil 0 m le_rfl] using (isTerm K v).map_shift 0 m 1 0

theorem term_layers (v y m) : Flag.Integrates (fun t => term K v (GaussianFoundations.Flag.ind (DFunLike.coe (F := GaussianFoundations.Flag _) y t)) m - if t ≤ 0 then GaussianFoundations.Flag.mean m else 0) (term K v y m) := by
  classical
  let P (u : ℕ × G) := u.1 = v.1 ∧ (K.Split u.1 → u.2 = v.2)
  have h {α : Type} [Zero α] (m : α) : IsMarking K.Split fun u => if P u then m else 0 := ⟨⟨{v.1}, by simp +contextual [P]⟩, by simp +contextual [P]⟩
  have e (u y) : term K u y (if P u then m else 0) = (if P u then 1 else 0) * term K v y m := by
    split_ifs with k; swap; · simp
    obtain ⟨p, γ⟩ := u; obtain ⟨rfl, k⟩ := k
    rw [one_mul]
    by_cases s : K.Split v.1
    exacts [by rw [show γ = v.2 from k s], term_unsplit K γ v.2 y m s]
  have l := (isLoc (h m)).layers y
  have p := le_card_mul_mass (h 1).toSupp (fun _ => by positivity) v
  simp only [e, mass_mul_const] at l
  generalize mass _ = c at l p
  have n : c ≠ 0 := by rintro rfl; norm_num [P] at p
  refine (l.mul c⁻¹).congr (fun t => ?_) (inv_mul_cancel_left₀ n _)
  rw [← term_top (K := K) v m, ← mul_ite_zero, ← mul_sub, inv_mul_cancel_left₀ n]

theorem term_quad (v y y' m m') : |term K v y m - term K v y m' - term K v y' m + term K v y' m'| ≤ dist y y' * dist m m' :=
  abs_le.2 ⟨by linarith [dist_comm y' y ▸ (isTerm K v).quad y' y m m'], (isTerm K v).quad ..⟩

variable (K) in
open Classical in
def maxDegreeFlag (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : GaussianFoundations.Flag (W.Sub Unit) := if h : IsMarking K.Split C then ((isLoc h).gain.flag) else 0

theorem maxDegreeFlag_eq (h : IsMarking K.Split C) : maxDegreeFlag K C = ((isLoc h).gain.flag) := dite_eq_left h

theorem maxDegreeFlag_mono (h : IsMarking K.Split C) (k : IsMarking K.Split C') (le : ∀ v, C v ≤ C' v) : maxDegreeFlag K C ≤ maxDegreeFlag K C' := by
  have u (y) := h.toSupp.map fun v => term K v y
  have w (y) := k.toSupp.map fun v => term K v y
  rw [maxDegreeFlag_eq h, maxDegreeFlag_eq k]
  simpa using (isLoc h).gain.shift_le (c := 0) (isLoc k).gain fun X Y l => by
    have := mass_le_mass ((w _).map₂ (u _) fun _ a b => a - b) ((w _).map₂ (u _) fun _ a b => a - b) fun v => (isTerm K v).mono l (le v)
    simp -failIfUnchanged only [mass_sub (w _) (u _)] at this; linarith

variable (W) in
class Uses {D : outParam (PrimeDivisors W Nat.Primes)} {G : outParam Type} (K : outParam (Cells D G)) where
  [fintype : Fintype G]
  [nonempty : Nonempty G]

omit [Fintype G] [Nonempty G] in
instance averages [u : Uses W K] : Av.Averages G K.Split (W.Sub Unit) :=
  letI := u.fintype
  haveI := u.nonempty
  { height y := y.height
    Neutral y := y.height = 0
    J := term K
    av := maxDegreeFlag K
    total_one := total_eq
    height_dil y _ := Flag.height_smul ..
    height_shift _ := Flag.height_shift _
    height_add_le₂ _ _ := Flag.height_add_le ..
    height_neutral := id
    neutral_zero := Flag.height_zero
    neutral_dil _ (h : _ = _) := by simp [h]
    neutral_shift t := (Flag.height_shift _ t).trans
    neutral_flag_add (h : _ = _) (k : _ = _) := le_zero_iff.1 ((Flag.height_add_le ..).trans (by simp [h, k]))
    neutral_sup (h : _ = _) (k : _ = _) := le_zero_iff.1 ((Flag.height_sup_le ..).trans (by simp [h, k]))
    neutral_inf (h : _ = _) (k : _ = _) := le_zero_iff.1 ((Flag.height_inf_le ..).trans (by simp [h, k]))
    isClosed_neutral := by
      simpa [Set.preimage] using (@LowerSemicontinuous.comp _ _ _ Flag.instMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ _
        Flag.lowerSemicontinuous_height (F.continuous_val (L := W.Sub Unit))).isClosed_preimage 0
    J_generic := term_generic K
    J_eq_of_not_split := term_unsplit K
    J_dil v _ := (isTerm K v).map_dil
    J_zero v := (isTerm K v).zero
    J_shift v := (isTerm K v).map_shift
    pair_le_J v := (isTerm K v).pair_le
    J_neutral v _ _ a b := (isTerm K v).neutral (Flag.height_eq_zero.1 a) (Flag.height_eq_zero.1 b)
    J_quad := term_quad
    J_add_pair_le v y _ _ a b := (isTerm K v).add_pair_le_term y (Flag.height_eq_zero.1 a) (Flag.height_eq_zero.1 b)
    J_anti v := (isTerm K v).anti
    deg_flag_add {C y z} h := (isLoc h).le_add (M := mass fun v => ‖(C v : GaussianFoundations.Flag _)‖)
      (fun t p y => (congrArg mass (funext fun v => (isTerm K v).map_dil (y) _ p.le)).trans (mass_const_mul ..)) fun y z => by
        have s (y) := h.toSupp.map fun v => term K v y
        rw [← mass_sub (s _) (s _), ← mass_const_mul]
        exact le_of_abs_le (abs_mass_le (h.map fun m => Flag.d2 y z * ‖(m : GaussianFoundations.Flag _)‖).toSupp fun v => by
          simpa [FiniteCoverTheory.Flags.dist_eq_d2] using term_quad (K := K) v (y) (z) (C v) 0)
    heightAverageNeTop h := maxDegreeFlag_eq h ▸ (isLoc h).isAverage.finite
    deg_average h := by (try with_reducible rfl); exact maxDegreeFlag_eq h ▸ (isLoc h).isAverage.eq
    deg_le h f := by rw [GaussianFoundations.Flag.pair_comm]; exact maxDegreeFlag_eq h ▸ (isLoc h).isAverage.le f
    averageMono := maxDegreeFlag_mono }

theorem av_eq_gain_flag [Uses W K] (h : IsMarking K.Split C) : (av C) = (isLoc h).gain.flag := congrArg id (dite_eq_left h)

theorem average_eq_motives_average [Uses W K] (h : MarkedAt K.Split Nat.Prime S C) : (av C) = Motives.average D (load S) 1 (marks K C) := by
  rw [av_eq_gain_flag h.isMarking, Motives.Averages.average_eq (avg_marks h.isMarking S)]
  congr 1 with X
  rw [mass_term h.isMarking h.zero, Finset.filter_false_of_mem fun n m => not_not.2 (h.good n m)]; simp

end FiniteCoverTheory.DivisibilityMarkings.Av.Build
