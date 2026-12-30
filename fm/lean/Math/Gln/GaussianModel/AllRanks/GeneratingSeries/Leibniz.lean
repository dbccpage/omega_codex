import Gln.GaussianModel.AllRanks.GeneratingSeries.TotalFlux
import Gln.GaussianModel.AllRanks.Zeros.GeneratingSeriesHypotheses
import Gln.GaussianModel.AllRanks.Chart.Hodge

noncomputable section
namespace Grand.Series
open Limit Tube Label Ample Finset Filter Topology
open _root_.Grand.Zero (StandsIn StepMeetsChart)
open scoped SchwartzMap
variable {n M : ℕ} [HasField n] {P ι : Type} [Setting n P] {N : Window} {j : ℤ} {p : P} {R : ι → ℝ}

def hodgeAt (N : Window) (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) (j : ℤ) (c : Chain n) : ℝ := if f then -hodge' N j φ c else hodge (exactCut N j 0) φ c

def hodgeMass (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) (B : AtomicBall n N) : ℝ := if f then B.dualMass φ else B.zeroMass φ

variable (P) in
theorem exists_hodgeIn (f φ) : ∃ u : Window × ℝ × ℤ → P → ℝ, BoundedTame (fun a => max a.1.size (max |a.2.1| ((11 / 10) ^ a.2.2.natAbs))) u ∧
    ∀ a p, chain p ∈ Omega (.sym a.1.mod) a.2.1 → u a p = hodgeAt (.sym a.1.mod) f φ a.2.2 (chain p) := by
  set R := fun a : Window × ℝ × ℤ => max (a.1.size : ℝ) (max |a.2.1| ((11 / 10) ^ a.2.2.natAbs))
  have a : Bounded R fun a => (a.1.mod : ℝ) := Bounded.self.of_nonneg (fun _ => by positivity) fun _ => le_max_of_le_left (mod_le_size _)
  have b : Bounded R (·.2.1) := Bounded.self.of_le fun _ => le_max_of_le_right (le_max_left ..)
  have c : Bounded R fun a => (11 / 10 : ℝ) ^ a.2.2.natAbs := Bounded.self.of_nonneg (fun _ => by positivity) fun _ => le_max_of_le_right (le_max_right ..)
  cases f
  · exact ⟨_, (basic_basicCut (N := fun a : Window × ℝ × ℤ => .sym a.1.mod) (a := fun _ => 0) ((a.pow 2).congr fun _ => (Nat.cast_pow ..).symm) (b.max c) c (.const _)).bounded_hodge P
      (φ := fun _ => φ) fun _ => .const _, fun _ _ m => (inReach_of_le (le_max_right ..)).hodge_eq (Omega_mono ((le_max_left ..).trans le_reach) m) _⟩
  · obtain ⟨u, t, e⟩ := multiplier_hodge' P (φ := fun _ => φ) a c b fun _ => .const _
    exact ⟨_, t.neg, fun a p m => congrArg _ (e a p m)⟩

def hodgeIn (N : Window) (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) (j : ℤ) (R : ℝ) : P → ℝ := (exists_hodgeIn P f φ).choose (N, R, j)

def hodgeFun (U : Chart n N) (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) (j : ℤ) : P → ℝ := hodgeIn N f φ (clamp U j) (2 * U.height)

theorem bounded_hodgeIn {N : ι → Window} {j : ι → ℤ} {S : ι → ℝ} (a : Bounded R fun i => ((N i).size : ℝ)) (b : Bounded R S)
    (c : Bounded R fun i => (11 / 10 : ℝ) ^ (j i).natAbs) (f φ) : BoundedTame R fun i => hodgeIn (P := P) (N i) f φ (j i) (S i) :=
  ((exists_hodgeIn P f φ).choose_spec.1.comp fun i => (N i, S i, j i)).trans (a.max (b.abs.max c))

theorem bounded_hodgeFun {N : ι → Window} {U : ∀ i, Chart n (N i)} (h : Chart.IsBounded R U) (f φ) (j : ι → ℤ) :
    BoundedTame R fun i => hodgeFun (P := P) (U i) f φ (j i) := bounded_hodgeIn h.size ((Bounded.const _).mul h.height) (bounded_clamp h j) f φ

theorem tame_hodgeFun (U : Chart n N) (f φ j) : Tame (hodgeFun (P := P) U f φ j) := (bounded_hodgeFun (R := id) U.isBounded f φ fun _ => j).tame 0

theorem bounded_hodgeMass {M : ι → ℕ} [∀ i, NeZero (M i)] {U : ∀ i, Chart n (.sym (M i))} (h : Chart.IsBounded R U) (f φ) (j : ι → ℤ) :
    BoundedSupported R (fun i => timeOf P (U i)) fun i => weightedExceptionalDivisor (U i) (j i) (hodgeMass f φ) := by
  have s := smooth_rise h j
  cases f
  · exact ⟨(h.tame_zero P s (φ := fun _ => φ) fun _ => .const _).ofReal, _, .const _, fun _ => norm_eAt_le _ _ fun _ _ => abs_zeroMass_le _ φ⟩
  · obtain ⟨l, b, c, e⟩ := h.abs_dual_le s
    exact ⟨(h.tame_dual P s (φ := fun _ => φ) fun _ => .const _).ofReal, _, c.mul (.const _), fun i _ => (Complex.norm_real _).trans_le (e i φ _)⟩

theorem exists_of_eAt {U : Chart n N} {W} (ne : weightedExceptionalDivisor U j W p ≠ 0) : ∃ t x, U.Meets (chain p) t x ∧ U.box.ω x ≠ 0 ∧ rise U j x ≠ 0 := by
  contrapose! ne
  rw [weightedExceptionalDivisor, U.E_congr (F' := fun _ => 0) fun t x m z => by rw [ne t x m z, zero_mul]]; simp

variable [NeZero M]

theorem hodgeIn_eq {R} (m : chain p ∈ Omega (.sym M) R) (f φ j) : hodgeIn (.sym M) f φ j R p = hodgeAt (.sym M) f φ j (chain p) :=
  (exists_hodgeIn P f φ).choose_spec.2 (.sym M, R, j) p m

theorem hodgeFun_eq {U : Chart n (.sym M)} (m : chain p ∈ U.patch) (f φ j) : hodgeFun U f φ j p = hodgeAt (.sym M) f φ (clamp U j) (chain p) :=
  hodgeIn_eq (U.patch_subset m) ..

theorem supports_hodgeMass (U : Chart n (.sym M)) (f φ j) : U.Supports (weightedExceptionalDivisor (P := P) U j (hodgeMass f φ)) :=
  (bounded_hodgeMass (R := id) (M := fun _ => M) U.isBounded f φ fun _ => j).supported 0

variable (P M) in
theorem standsIn_hodgeIn (f φ) : StandsIn (.sym M) (hodgeIn (.sym M) f φ 0) fun p : P => hodgeAt (.sym M) f φ 0 (chain p) :=
  ⟨bounded_hodgeIn (.const _) .self (.const _) f φ, fun _ _ m => hodgeIn_eq m ..⟩

theorem hodgeAt_step (h : 3 ≤ (Window.sym M).size) {R S} (a : InReach n (.sym M) R j 0) (b : InReach n (.sym M) R (j + 1) 0)
    (m : chain p ∈ Omega (.sym M) (reach n (.sym M) R)) (l : coverHeight n (.sym M) R ≤ S) (f φ) :
    (hodgeAt (.sym M) f φ (j + 1) (chain p) - hodgeAt (.sym M) f φ j (chain p) : ℂ) = ∑ i ∈ indices n (.sym M) S, weightedExceptionalDivisor (.of h i) j (hodgeMass f φ) p := by
  simp only [weightedExceptionalDivisor, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.ofReal_inj]
  cases f
  · refine (a.hodge_step b h m l φ).trans (sum_congr rfl fun i _ => .trans ?_ ((Chart.of h i).E_ball (fun B => (exactCut _ (j + 1) 0 B - exactCut _ j 0 B) * B.zeroMass φ) _).symm)
    simp only [hodge, Chart.step, mul_assoc]
  · exact (neg_sub_neg ..).trans (a.hodge'_step b h m l φ)

omit [NeZero M] in
def between (y : ℤ × Index n N) : Finset (ℤ × Index n N) := Ico y.1 0 ×ˢ indices n N (2 * (2 * coverHeight n N ((atlas n).box y.2.1).height))

omit [NeZero M] in
theorem inReach_between {U : Chart n N} {l} (A : U.Adapted l) (a : l ≤ j) (b : j ≤ 0) : InReach n N U.height j 0 :=
  ⟨(pow_le_pow_right₀ (by norm_num) (by omega)).trans (A.inReach le_rfl).1, (A.inReach le_rfl).2⟩

theorem leibniz (h : 3 ≤ (Window.sym M).size) {f φ} {τ : ℤ × Index n (.sym M) → Class P} {S} (live : ∀ x, τ x ≠ 0 → (Chart.of h x.2).Adapted x.1)
    (neg : Negligible (fun x => (Chart.of h x.2).height) τ) (kill : ∀ x (D : P → ℂ), (∀ p, chain p ∈ (Chart.of h x.2).patch → D p = 0) → cls D * τ x = 0)
    (sum : HasSum (fun x : {x : ℤ × Index n (.sym M) // x.1 < 0} => cls (hodgeFun (.of h x.1.2) f φ x.1.1) * τ x +
      cls (weightedExceptionalDivisor (.of h x.1.2) x.1.1 (hodgeMass f φ)) * ∑' y : {y : ℤ × Index n (.sym M) // y.1 < x.1.1 + 1}, τ y) S) :
    Tendsto (fun R => cls (hodgeIn (.sym M) f φ 0 R) * ∑' y : {y : ℤ × Index n (.sym M) // y.1 < 0}, τ y) atTop (𝓝 S) := by
  obtain ⟨tu, eu⟩ := standsIn_hodgeIn M P f φ
  generalize hodgeIn (P := P) (.sym M) f φ 0 = u at tu eu
  have te := (bounded_hodgeMass (P := P) (M := fun _ => M) (isBounded_of (n := n) h (Prod.snd (α := ℤ)) .self) f φ Prod.fst).tame
  have same (y) {D D' : P → ℂ} (t : Tame D) (t' : Tame D') (e : ∀ p, chain p ∈ (Chart.of h y.2).patch → D p = D' p) : cls D * τ y = cls D' * τ y := by
    rw [← sub_eq_zero, ← sub_mul, ← cls_sub t t', kill y _ fun p m => sub_eq_zero.2 (e p m)]
  have st := (summable_steps h neg live).of_norm
  let g (a : (ℤ × Index n (.sym M)) × ℤ × Index n (.sym M)) := if a.2.1 ∈ Ico a.1.1 0 then cls (weightedExceptionalDivisor (.of h a.2.2) a.2.1 (hodgeMass f φ)) * τ a.1 else 0
  have supp (a) (ne : g a ≠ 0) : (Chart.of h a.1.2).Adapted a.1.1 ∧ a.2 ∈ between a.1 := by
    obtain ⟨i, ne⟩ := ite_ne_right_iff.1 ne
    have A := live _ (right_ne_zero_of_mul ne)
    obtain ⟨p, m, ne⟩ := not_forall₂.1 (mt (kill _ _) ne)
    obtain ⟨t, x, k, o, r⟩ := exists_of_eAt ne
    obtain ⟨a, b⟩ := mem_Ico.1 i
    exact ⟨A, mem_product.2 ⟨i, mem_indices.2 (height_lt (k.ω_eq ▸ o) (heightLE_of_cover (ne_of_eq_of_ne
      ((inReach_between A a b.le).cover_eq_one (inReach_between A (Int.le_add_one a) b) (Chart.mem_reach m le_rfl) k.time (k.ball ▸ sub_ne_zero.1 r) le_rfl) one_ne_zero))).le⟩⟩
  have sg : Summable g := by
    refine (Subtype.val_injective (p := (g · ≠ 0)).summable_iff (by simp)).1 ?_
    have b := (isBounded_of h _ .self).adapted fun a : {a // g a ≠ 0} => (supp _ a.2).1
    have c := ((Bounded.const 2).mul ((Bounded.const 2).mul (bounded_coverHeight (n := n) (N := fun _ => .sym M) (.const _) .self))).of_nonneg
      (fun _ => (Box.height_pos _).le) fun a : {a // g a ≠ 0} => mem_indices.1 (mem_product.1 (supp _ a.2).2).2
    have d := b.of_nonneg (a := fun a => (11 / 10 : ℝ) ^ a.1.2.1.natAbs) (fun _ => by positivity) fun a =>
      pow_le_pow_right₀ (by norm_num) (by have := mem_Ico.1 (mem_product.1 (supp _ a.2).2).1; omega)
    have k := ((counted_stepSize (n := n) (N := .sym M)).prod (counted_stepSize (n := n) (N := .sym M)) (T := fun a => max |stepSize a.1| |stepSize a.2|)
      (Bounded.self.of_le fun _ => le_max_left ..) (Bounded.self.of_le fun _ => le_max_right ..)).comp (Subtype.val_injective (p := (g · ≠ 0)))
    refine (((neg.comp _).of_le_mul ((te.comp _).trans c).cls fun a => ?_).trans ((b.max .self).abs.max (d.max c).abs)).summable k
    simp only [Function.comp_apply, g, (ite_ne_right_iff.1 a.2).1, ↓reduceIte]
    exact (norm_mul_le ..).trans (mul_comm ..).le
  have rows := sg.hasSum.prod_fiberwise (g := {y | y.1 < 0}.indicator fun y => cls (u (2 * (Chart.of h y.2).height)) * τ y - cls (hodgeFun (.of h y.2) f φ y.1) * τ y) fun y => by
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := between y) fun x => not_imp_comm.1 fun ne => (supp (y, x) ne).2 using 1
    by_cases z : τ y = 0
    · simp [g, z]
    by_cases o : y.1 < 0
    swap; · rw [Set.indicator_of_notMem (by exact o), between, Ico_eq_empty o, empty_product, sum_empty]
    have A := live y z
    rw [Set.indicator_of_mem (by exact o), sum_congr (s₁ := between y) (f := fun x => g (y, x)) rfl fun x m => ite_eq_left_iff.2 fun z => (z (mem_product.1 m).1).elim]
    dsimp only
    rw [← sum_mul, ← cls_sum fun x _ => te.tame x, ← sub_mul, ← cls_sub (tu.tame _) (tame_hodgeFun _ f φ _), ← cls_ofReal]
    refine same y ((tu.tame _).sub (tame_hodgeFun _ f φ _)).ofReal (.sum fun x _ => te.tame x) fun p m => ?_
    rw [eu _ p (Chart.patch_subset _ m), hodgeFun_eq m, clamp_eq A, between, sum_product, Complex.ofReal_sub, ← sum_Ico_steps (fun j => (hodgeAt _ f φ j (chain p) : ℂ)) o.le]
    refine sum_congr rfl fun j i => ?_
    obtain ⟨a, b⟩ := mem_Ico.1 i
    have : 0 ≤ coverHeight n (.sym M) (Chart.of h y.2).height := mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_reach) _)
    exact hodgeAt_step h (inReach_between A a b.le) (inReach_between A (Int.le_add_one a) b) (Chart.mem_reach m le_rfl)
      (show _ ≤ 2 * (2 * coverHeight n _ (Chart.of h y.2).height) by linarith) f φ
  have cols := ((Equiv.prodComm ..).hasSum_iff.2 sg.hasSum).prod_fiberwise
    (g := {x | x.1 < 0}.indicator fun x => cls (weightedExceptionalDivisor (.of h x.2) x.1 (hodgeMass f φ)) * ∑' y : {y : ℤ × Index n (.sym M) // y.1 < x.1 + 1}, τ y) fun x => by
    by_cases o : x.1 < 0
    swap; · simp [g, o]
    rw [Set.indicator_of_mem (by exact o)]
    exact (((hasSum_subtype_iff_indicator (s := {y : ℤ × Index n (.sym M) | y.1 < x.1 + 1})).1 (st.subtype _).hasSum).mul_left _).congr_fun fun y => by
      simp [g, o, Set.indicator_apply]
  have total := sum.add ((hasSum_subtype_iff_indicator.2 rows).sub (hasSum_subtype_iff_indicator.2 cols))
  rw [sub_self, add_zero] at total
  rw [← (total.congr_fun (g := fun y : {y : ℤ × Index n (.sym M) // y.1 < 0} => cls (u (2 * (Chart.of h y.1.2).height)) * τ y) fun _ => by simp only [Function.comp_apply]; ring).tsum_eq]
  have e (R y) (l : 2 * (Chart.of h y.2).height ≤ R) : cls (u R) * τ y = cls (u (2 * (Chart.of h y.2).height)) * τ y := by
    simpa only [cls_ofReal] using same y (tu.tame R).ofReal (tu.tame _).ofReal fun p m => by rw [eu _ p (Chart.patch_subset _ m), eu _ p (Omega_mono l (Chart.patch_subset _ m))]
  obtain ⟨C, c⟩ := tu.cls
  have b := ((Bounded.const (2 : ℝ)).mul (Bounded.self (R := fun y : ℤ × Index n (.sym M) => (Chart.of h y.2).height))).big.pow C
  have dom := summable_steps h (b.mul_negligible neg.norm) fun y ne => live y (norm_ne_zero_iff.1 (right_ne_zero_of_mul ne))
  refine (tendsto_tsum_of_dominated_convergence (f := fun R (y : {y : ℤ × Index n (.sym M) // y.1 < 0}) => cls (u R) * τ y) (dom.of_norm.subtype _)
    (fun y => tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun R l => (e R y l).symm)) ((eventually_ge_atTop 0).mono fun R p y => ?_)).congr
      fun _ => (st.subtype _).tsum_mul_left _
  rcases le_total (2 * (Chart.of h y.1.2).height) R with l | l
  · exact e R y l ▸ norm_mul_le_of_le (c _) le_rfl
  · exact norm_mul_le_of_le ((c R).trans (pow_le_pow_left₀ (big_pos _).le (max_le_max le_rfl (abs_le_abs_of_nonneg p l)) C)) le_rfl

omit [NeZero M] in
theorem adapted_and_adapted_succ_of_live (h : 3 ≤ N.size) {x : ℤ × Index n N} (l : StepMeetsChart x) : (Chart.of h x.2).Adapted x.1 ∧ (Chart.of h x.2).Adapted (x.1 + 1) :=
  let ⟨_, v, z, ne⟩ := l
  adapted_of_rise (Box.mem_of_ne _ v z) (by simpa [rise, sub_eq_zero] using ne)

end Grand.Series
