import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open Finset Module
noncomputable section
namespace LocalHarmonicAnalysis.Lr.E
variable {S : Type} [AddCommGroup S] [Module ℂ S] {e f h : End ℂ S}
structure IsSl2Triple₂ (e f h : End ℂ S) : Prop where
  he : ∀ v, h (e v) = e (h v) + (2 : ℂ) • e v
  hf : ∀ v, h (f v) = f (h v) - (2 : ℂ) • f v
  ef : ∀ v, e (f v) = f (e v) + h v
theorem IsSl2Triple₂.symm (s : IsSl2Triple₂ e f h) : IsSl2Triple₂ f e (-h) :=
  ⟨fun v => by simp [s.hf]; abel, fun v => by simp [s.he]; abel, fun v => by simp [s.ef]⟩
theorem pw (e : End ℂ S) (n : ℕ) (v) : (e ^ (n + 1)) v = e ((e ^ n) v) := by rw [pow_succ']; rfl
theorem pw' (e : End ℂ S) (n : ℕ) (v) : (e ^ (n + 1)) v = (e ^ n) (e v) := by rw [pow_succ]; rfl
theorem pa (e : End ℂ S) (m n : ℕ) (v) : (e ^ (m + n)) v = (e ^ m) ((e ^ n) v) := by rw [pow_add]; rfl
theorem IsSl2Triple₂.hen (s : IsSl2Triple₂ e f h) (n : ℕ) (v) : h ((e ^ n) v) = (e ^ n) (h v) + (2 * n : ℂ) • (e ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pw, s.he, ih, map_add, map_smul]; push_cast; module
theorem IsSl2Triple₂.hfn (s : IsSl2Triple₂ e f h) (n : ℕ) (v) : h ((f ^ n) v) = (f ^ n) (h v) - (2 * n : ℂ) • (f ^ n) v := by
  have := s.symm.hen n v
  simp only [LinearMap.neg_apply, map_neg] at this
  linear_combination (norm := module) (-1 : ℂ) • this
theorem IsSl2Triple₂.we (s : IsSl2Triple₂ e f h) {v} {μ : ℂ} (hv : h v = μ • v) (n : ℕ) : h ((e ^ n) v) = (μ + 2 * n) • (e ^ n) v := by
  rw [s.hen, hv, map_smul, add_smul]
theorem IsSl2Triple₂.wf (s : IsSl2Triple₂ e f h) {v} {μ : ℂ} (hv : h v = μ • v) (n : ℕ) : h ((f ^ n) v) = (μ - 2 * n) • (f ^ n) v := by
  rw [s.hfn, hv, map_smul, sub_smul]
theorem IsSl2Triple₂.e1 (s : IsSl2Triple₂ e f h) {w} {l : ℂ} (h0 : e w = 0) (hw : h w = l • w) (j : ℕ) :
    e ((f ^ j) w) = (j * (l - j + 1)) • (f ^ (j - 1)) w := by
  rcases j with _ | j
  · simpa using h0
  induction j with
  | zero => simp [s.ef, h0, hw]
  | succ j ih =>
    rw [pw, s.ef, ih, s.wf hw, map_smul, Nat.add_sub_cancel, Nat.add_sub_cancel, ← pw]; push_cast; module
def kp (l : ℂ) (i N : ℕ) : ℂ := ∏ s ∈ range N, ((i : ℂ) - s) * (l - i + s + 1)
theorem weightStringCoeff_eq_zero (l) {i N} (h : i < N) : kp l i N = 0 := prod_eq_zero (mem_range.2 h) (by simp)
theorem weightStringCoeff_succ (l i N) : kp l i (N + 1) = kp l i N * (((i : ℂ) - N) * (l - i + N + 1)) := prod_range_succ _ _
theorem weightStringCoeff_ne_zero (c : ℕ) {l : ℂ} {i N : ℕ} (h : N ≤ i) (e : l - i = c) : kp l i N ≠ 0 :=
  prod_ne_zero_iff.2 fun s hs => mul_ne_zero (sub_ne_zero.2 (by have := mem_range.1 hs; norm_cast; omega))
    (by rw [e]; norm_cast)
theorem IsSl2Triple₂.en (s : IsSl2Triple₂ e f h) {w} {l : ℂ} (h0 : e w = 0) (hw : h w = l • w) (i N : ℕ) :
    (e ^ N) ((f ^ i) w) = kp l i N • (f ^ (i - N)) w := by
  induction N with
  | zero => simp [kp]
  | succ N ih =>
    rw [pw, ih, map_smul, s.e1 h0 hw, smul_smul, weightStringCoeff_succ, Nat.sub_sub]
    by_cases c : i < N
    · simp [weightStringCoeff_eq_zero l c]
    · rw [Nat.cast_sub (not_lt.1 c)]; congr 1; ring
theorem IsSl2Triple₂.lowering_pow_raising_pow_apply (s : IsSl2Triple₂ e f h) {w} {l : ℂ} (h0 : e w = 0) (hw : h w = l • w) (i N : ℕ) :
    (f ^ N) ((e ^ N) ((f ^ i) w)) = kp l i N • (f ^ i) w := by
  rw [s.en h0 hw, map_smul]
  by_cases c : i < N
  · simp [weightStringCoeff_eq_zero l c]
  · rw [← pa, Nat.add_sub_cancel' (not_lt.1 c)]
theorem pow_mem {U : Submodule ℂ S} (hU : ∀ v ∈ U, e v ∈ U) (n : ℕ) {v} (hv : v ∈ U) : (e ^ n) v ∈ U := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pw]; exact hU _ ih
theorem IsSl2Triple₂.dec (s : IsSl2Triple₂ e f h) {U : Submodule ℂ S} (ue : ∀ v ∈ U, e v ∈ U) (uf : ∀ v ∈ U, f v ∈ U) (r N : ℕ)
    (Y : Submodule ℂ S) (hY : ∀ i < N, ∀ w ∈ U, e w = 0 → h w = (r + 2 * i : ℂ) • w → (f ^ i) w ∈ Y) :
    ∀ φ ∈ U, h φ = (r : ℂ) • φ → (e ^ N) φ = 0 → φ ∈ Y := by
  induction N with
  | zero => intro φ _ _ a; simp at a; simp [a]
  | succ N ih =>
    intro φ u a b
    have h0 : e ((e ^ N) φ) = 0 := by rw [← pw, b]
    have hw := s.we a N
    have c : kp (r + 2 * N) N N ≠ 0 := weightStringCoeff_ne_zero (r + N) le_rfl (by push_cast; ring)
    have m := pow_mem ue N u
    have := ih (fun i hi => hY i (by omega)) (φ - (kp (r + 2 * N) N N)⁻¹ • (f ^ N) ((e ^ N) φ))
      (U.sub_mem u (U.smul_mem _ (pow_mem uf N m)))
      (by rw [map_sub, map_smul, s.wf hw, a]; module)
      (by rw [map_sub, map_smul, s.en h0 hw, smul_smul, inv_mul_cancel₀ c]; simp)
    simpa using Y.add_mem this (Y.smul_mem (kp (r + 2 * N) N N)⁻¹ (hY N (by omega) _ m h0 hw))
theorem nil_fd [FiniteDimensional ℂ S] (he : ∀ v, h (e v) = e (h v) + (2 : ℂ) • e v) : IsNilpotent e := by
  have key : ∀ (μ : ℂ) (k : ℕ) v, ((h - (μ + 2) • 1) ^ k) (e v) = e (((h - μ • 1) ^ k) v) := fun μ k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro v
      rw [pw', pw', ← ih]; congr 1
      simp [he]; module
  rw [Module.End.isNilpotent_iff_of_finite]
  have st : ∀ (μ : ℂ), ∀ v ∈ h.maxGenEigenspace μ, ∀ N : ℕ, (e ^ N) v ∈ h.maxGenEigenspace (μ + 2 * N) := by
    intro μ v hv N
    induction N with
    | zero => simpa using hv
    | succ N ih =>
      obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 ih
      refine (End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
      rw [pw, show μ + 2 * ((N + 1 : ℕ) : ℂ) = μ + 2 * N + 2 by push_cast; ring, key, hk, map_zero]
  intro v
  have : v ∈ ⨆ μ, h.maxGenEigenspace μ := by rw [End.iSup_maxGenEigenspace_eq_top]; trivial
  induction this using Submodule.iSup_induction' with
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
    exact ⟨m + n, by rw [map_add, pa e m n y, b, add_comm m, pa, a]; simp⟩
  | mem μ x hx =>
    have inj : Function.Injective fun N : ℕ => μ + 2 * N := fun a b c => by simpa using c
    obtain ⟨N, hN⟩ := ((End.finite_hasEigenvalue h).preimage inj.injOn).exists_notMem
    refine ⟨N, by_contra fun c => hN ?_⟩
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 (st μ x hx N)
    refine End.hasEigenvalue_of_hasGenEigenvalue (k := k) ((Submodule.ne_bot_iff _).2 ⟨_, ?_, c⟩)
    rw [End.mem_genEigenspace_nat]; exact hk
theorem nil_loc (W : Submodule ℂ S) [FiniteDimensional ℂ W] (he : ∀ v, h (e v) = e (h v) + (2 : ℂ) • e v)
    (a : ∀ v ∈ W, e v ∈ W) (b : ∀ v ∈ W, h v ∈ W) : ∃ N, ∀ v ∈ W, (e ^ N) v = 0 := by
  obtain ⟨N, hN⟩ := nil_fd (e := e.restrict a) (h := h.restrict b) fun v => Subtype.ext (he v)
  refine ⟨N, fun v hv => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hN ⟨v, hv⟩)
  rwa [Module.End.pow_restrict] at this
def gg (r N : ℕ) : ℂ := (-1) ^ N / (N.factorial * (N + r).factorial)
theorem alternatingFactorialCoeff_succ (r N : ℕ) : gg r (N + 1) * ((N + 1) * (N + 1 + r)) = -gg r N := by
  have a : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have b : ((N + r).factorial : ℂ) ≠ 0 := by exact_mod_cast (N + r).factorial_ne_zero
  have c : (N + 1 : ℂ) ≠ 0 := by norm_cast
  have d : (N + r + 1 : ℂ) ≠ 0 := by norm_cast
  rw [gg, gg, Nat.add_right_comm, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast; field_simp; ring
theorem weightStringCoeff_add_succ (l : ℂ) (c N : ℕ) : kp l (c + (N + 1)) (N + 1) = kp l (c + N) N * ((c + N + 1) * (l - c - N)) := by
  rw [kp, prod_range_succ', kp]; push_cast
  congr 1
  · exact prod_congr rfl fun s _ => by ring
  · ring
theorem IsSl2Triple₂.rel (s : IsSl2Triple₂ e f h) (ε : S →ₗ[ℂ] ℂ) (r M : ℕ) {y} (a : h y = -(r : ℂ) • y) (b : (f ^ M) y = 0) :
    HasSum (fun N : ℕ => (N + r : ℂ) * gg r N * ε ((f ^ N) ((e ^ (N + r - 1)) y))) 0 := by
  let Y : Submodule ℂ S :=
    { carrier := {y | HasSum (fun N : ℕ => (N + r : ℂ) * gg r N * ε ((f ^ N) ((e ^ (N + r - 1)) y))) 0}
      add_mem' := fun a b => by simpa [mul_add] using a.add b
      zero_mem' := by simp [hasSum_zero]
      smul_mem' := fun c y a => by simpa [mul_left_comm c] using a.mul_left c }
  refine s.symm.dec (U := ⊤) (by simp) (by simp) r M Y (fun i _ w _ h0 hw => ?_) y trivial (by simp [a]) b
  change HasSum _ _
  rcases Nat.eq_zero_or_pos (r + i) with z | z
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ i = 0 := by omega
    convert hasSum_zero with N
    rcases N with _ | N
    · simp
    · simp only [add_zero, Nat.add_sub_cancel, pow_zero, End.one_apply]
      have t := s.symm.en h0 hw N (N + 1)
      rw [weightStringCoeff_eq_zero _ N.lt_succ_self, zero_smul] at t
      simp [t]
  obtain ⟨c, hc⟩ : ∃ c, r + i = c + 1 := ⟨r + i - 1, by omega⟩
  have hc' : (c : ℂ) = r + i - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast hc.symm
  have t : ∀ N : ℕ, (N + r : ℂ) * gg r N * ε ((f ^ N) ((e ^ (N + r - 1)) ((e ^ i) w))) =
      (N + r : ℂ) * gg r N * kp (r + 2 * i) (c + N) N * ε ((e ^ c) w) := fun N => by
    rcases Nat.eq_zero_or_pos (N + r) with z | z
    · have : (N + r : ℂ) = 0 := by exact_mod_cast z
      simp [this]
    · rw [← pa, show N + r - 1 + i = c + N by omega, s.symm.en h0 hw]; simp [mul_assoc]
  have kz : ∀ N, i + 2 ≤ N → kp (r + 2 * i) (c + N) N = 0 := fun N hN => by
    induction hN with
    | refl => rw [weightStringCoeff_add_succ, hc']; push_cast; ring
    | step _ ih => rw [weightStringCoeff_add_succ, ih, zero_mul]
  have tel : ∀ K : ℕ, (r + i : ℂ) * (i + 1) * ∑ N ∈ range (K + 1), (N + r : ℂ) * gg r N * kp (r + 2 * i) (c + N) N =
      (K + r) * gg r K * kp (r + 2 * i) (c + (K + 1)) (K + 1) := fun K => by
    induction K with
    | zero => simp [kp, hc']; ring
    | succ K ih =>
      rw [sum_range_succ, mul_add, ih, weightStringCoeff_add_succ _ c (K + 1), hc']; push_cast
      linear_combination (K + r : ℂ) * kp (r + 2 * i) (c + (K + 1)) (K + 1) * alternatingFactorialCoeff_succ r K
  simp only [t]
  have := tel (i + 1)
  rw [kz _ le_rfl, mul_zero] at this
  have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (by exact_mod_cast z.ne') (by norm_cast))
  have e' := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range (i + 1 + 1))
    (f := fun N : ℕ => (N + r : ℂ) * gg r N * kp (r + 2 * i) (c + N) N) fun N hN => by
      rw [kz N (by simp at hN; omega), mul_zero]
  rw [this] at e'
  simpa using e'.mul_right (ε ((e ^ c) w))
theorem fd1 {x : ℂ} (hx : ∀ N : ℕ, x + N ≠ 0) (i : ℕ) : ∀ y : ℕ, (fwdDiff 1)^[i] (fun N : ℕ => (x + N)⁻¹) y =
    (-1) ^ i * i.factorial / ∏ N ∈ range (i + 1), (x + (y + N : ℕ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro y
    have p := prod_ne_zero_iff.2 fun N (_ : N ∈ range (i + 1 + 1)) => hx (y + N)
    have a := hx (y + 0); have b := hx (y + (i + 1))
    have c1 := (div_eq_iff b).2 (prod_range_succ (fun N => x + (y + N : ℕ)) (i + 1))
    have c2 := (div_eq_iff a).2 (prod_range_succ' (fun N => x + (y + N : ℕ)) (i + 1))
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih]
    simp only [show ∀ N, y + 1 + N = y + (N + 1) from fun N => by omega]
    rw [Nat.factorial_succ, ← c1, ← c2]
    generalize ∏ N ∈ range (i + 1 + 1), (x + (y + N : ℕ)) = P at *
    push_cast at *; field_simp; ring
def al (i : ℕ) (F : ℕ → ℂ) : ℂ := ∑ N ∈ range (i + 1), (-1) ^ N * i.choose N * F N
theorem iterate_fwdDiff_eq_alternatingSum (i F) : (fwdDiff 1)^[i] F 0 = (-1) ^ i * al i F := by
  rw [fwdDiff_iter_eq_sum_shift, al, mul_sum]
  refine sum_congr rfl fun N hN => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hN))
  simp only [Nat.add_sub_cancel_left, zsmul_eq_mul, pow_add, smul_eq_mul, mul_one, zero_add]; push_cast
  have : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  linear_combination (-(-1) ^ d * ((N + d).choose N) * F N) * this
theorem al_eval_polynomial_eq_zero (i) (P : Polynomial ℂ) (h : P.natDegree < i) : al i (fun N => P.eval (N : ℂ)) = 0 := by
  have a := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h) 0
  have b := iterate_fwdDiff_eq_alternatingSum i fun N => P.eval (N : ℂ)
  rw [fwdDiff_iter_eq_sum_shift] at a b
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul, Pi.zero_apply] at a b
  rw [a] at b; simpa using b.symm
theorem al_prod_mul_inv {x : ℂ} (hx : ∀ N : ℕ, x + N ≠ 0) (r i j : ℕ) (hj : j ≤ i) :
    al i (fun N => (∏ s ∈ range j, ((N : ℂ) + (r + 1 + s))) * (x + N)⁻¹) =
      (∏ s ∈ range j, ((r : ℂ) + 1 + s - x)) * al i fun N => (x + N)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := al_eval_polynomial_eq_zero i (∏ s ∈ range j, (Polynomial.X + Polynomial.C ((r : ℂ) + 1 + s)))
      (by rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
          simp only [Polynomial.natDegree_X_add_C]; simpa using hj)
    rw [prod_range_succ _ j, mul_right_comm, ← ih (by omega), ← add_zero (_ * _), ← this]
    simp only [al, sum_mul, ← sum_add_distrib, prod_range_succ, Polynomial.eval_prod]
    refine sum_congr rfl fun N _ => ?_
    have := hx N
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    field_simp; ring
theorem factorial_mul_gg_mul_kp (r i N : ℕ) : ((r + i).factorial : ℂ) * (gg r N * kp (r + 2 * i) i N) =
    (-1) ^ N * i.choose N * ∏ s ∈ range i, ((N : ℂ) + (r + 1 + s)) := by
  induction N with
  | zero =>
    have : ((r + i).factorial : ℂ) = r.factorial * ∏ s ∈ range i, ((r : ℂ) + 1 + s) := by
      induction i with
      | zero => simp
      | succ i ih => rw [← add_assoc, Nat.factorial_succ, prod_range_succ]; push_cast; rw [ih]; ring
    have a : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    simp [gg, kp, this]; field_simp
  | succ N ih =>
    have c : ((N + 1 : ℂ) * (N + 1 + r)) ≠ 0 := mul_ne_zero (by norm_cast) (by norm_cast; omega)
    refine mul_right_cancel₀ c ?_
    have a : (i.choose (N + 1) : ℂ) * (N + 1) = i.choose N * (i - N) := by
      by_cases l : N ≤ i
      · exact_mod_cast Nat.choose_succ_right_eq i N
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
    have b : (∏ s ∈ range i, (((N + 1 : ℕ) : ℂ) + (r + 1 + s))) * (N + 1 + r) =
        (∏ s ∈ range i, ((N : ℂ) + (r + 1 + s))) * (N + (r + 1 + i)) := by
      rw [← prod_range_succ (fun s : ℕ => (N : ℂ) + (r + 1 + s)), prod_range_succ']
      push_cast; congr 1
      · exact prod_congr rfl fun _ _ => by ring
      · ring
    rw [weightStringCoeff_succ, pow_succ]
    generalize ∏ s ∈ range i, (((N + 1 : ℕ) : ℂ) + (r + 1 + s)) = A at *
    generalize ∏ s ∈ range i, ((N : ℂ) + (r + 1 + s)) = B at *
    linear_combination ((r + i).factorial : ℂ) * kp (r + 2 * i) i N * ((i - N) * (r + i + N + 1)) * alternatingFactorialCoeff_succ r N
      - ((i - N) * (r + i + N + 1)) * ih + (-1) ^ N * i.choose (N + 1) * (N + 1) * b + (-1) ^ N * B * (N + (r + 1 + i)) * a
def cc (x : ℂ) (r i : ℕ) : ℂ := ∑ N ∈ range (i + 1), gg r N / (x + N) * kp (r + 2 * i) i N
theorem cc_ne {x : ℂ} (hx : ∀ N : ℕ, x + N ≠ 0) (r i : ℕ) (h : ∀ s < i, x ≠ r + 1 + s) : cc x r i ≠ 0 := fun z => by
  have a : ((r + i).factorial : ℂ) * cc x r i = _ := Eq.trans ?_ (al_prod_mul_inv hx r i i le_rfl)
  · have b := (iterate_fwdDiff_eq_alternatingSum i _).symm.trans (fd1 hx i 0)
    rw [z, mul_zero, eq_comm, mul_eq_zero] at a
    rcases a with a | a
    · exact prod_ne_zero_iff.2 (fun s hs => sub_ne_zero.2 (h s (mem_range.1 hs)).symm) a
    · rw [a, mul_zero] at b
      exact div_ne_zero (mul_ne_zero (by simp) (by exact_mod_cast i.factorial_ne_zero))
        (prod_ne_zero_iff.2 fun N _ => hx _) b.symm
  · rw [cc, al, mul_sum]
    exact sum_congr rfl fun N _ => by rw [← mul_assoc _ _ (x + N)⁻¹, ← factorial_mul_gg_mul_kp]; ring
end LocalHarmonicAnalysis.Lr.E
end
end
section
open Finset Module
noncomputable section
namespace LocalHarmonicAnalysis.Lr.E
variable {S : Type} [AddCommGroup S] [Module ℂ S] {e f h : End ℂ S}
theorem summable_of_eventually_zero {u : ℕ → ℂ} (K) (h : ∀ N, K ≤ N → u N = 0) : Summable u :=
  summable_of_ne_finset_zero (s := range K) fun N hN => h N (by simpa using hN)
theorem hasSum_telescope_zero_of_eventually_zero {u : ℕ → ℂ} (K) (h : ∀ N, K ≤ N → u N = 0) (z : u 0 = 0) : HasSum (fun N => u (N + 1) - u N) 0 := by
  have a := (summable_of_eventually_zero K h).hasSum
  simpa [z] using ((hasSum_nat_add_iff' 1).2 a).sub a
theorem hsc {u u' : ℕ → ℂ} {a a' : ℂ} (h : HasSum u a) (e : a' = a) (e' : ∀ N, u' N = u N) : HasSum u' a' := by
  rw [e, funext e']; exact h
theorem pz {v K N} (h : (e ^ K) v = 0) (l : K ≤ N) : (e ^ N) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' l; rw [pa, h, map_zero]
theorem IsSl2Triple₂.exists_weight_vector_hasSum (s : IsSl2Triple₂ e f h) {U : Submodule ℂ S} (ue : ∀ v ∈ U, e v ∈ U) (uf : ∀ v ∈ U, f v ∈ U) (r M : ℕ) {x : ℂ}
    (hc : ∀ i < M, cc x r i ≠ 0) {y} (u : y ∈ U) (a : h y = (r : ℂ) • y) (b : (e ^ M) y = 0) :
    ∃ z ∈ U, h z = -(r : ℂ) • z ∧ ∀ ε : S →ₗ[ℂ] ℂ,
      HasSum (fun N : ℕ => gg r N / (x + N) * ε ((f ^ N) ((e ^ (N + r)) z))) (ε y) := by
  let Y : Submodule ℂ S :=
    { carrier := {y | ∃ z ∈ U, h z = -(r : ℂ) • z ∧ ∀ ε : S →ₗ[ℂ] ℂ,
        HasSum (fun N : ℕ => gg r N / (x + N) * ε ((f ^ N) ((e ^ (N + r)) z))) (ε y)}
      add_mem' := fun ⟨z, a, b, c⟩ ⟨z', a', b', c'⟩ => ⟨z + z', U.add_mem a a', by simp [b, b'],
        fun ε => by simpa [mul_add] using (c ε).add (c' ε)⟩
      zero_mem' := ⟨0, U.zero_mem, by simp, by simp [hasSum_zero]⟩
      smul_mem' := fun t y ⟨z, a, b, c⟩ => ⟨t • z, U.smul_mem _ a, by simp [b, smul_comm t],
        fun ε => by simpa [mul_left_comm t] using (c ε).mul_left t⟩ }
  refine s.dec ue uf r M Y (fun i hi w wu h0 hw => ?_) y u a b
  have k0 : kp (r + 2 * i) (i + r) r ≠ 0 := weightStringCoeff_ne_zero i (by omega) (by push_cast; ring)
  have := Y.smul_mem (kp (r + 2 * i) (i + r) r * cc x r i)⁻¹ (x := (kp (r + 2 * i) (i + r) r * cc x r i) • (f ^ i) w)
    ⟨(f ^ (i + r)) w, pow_mem uf _ wu, by rw [s.wf hw]; push_cast; module, fun ε => by
      simp only [pa e _ r, s.en h0 hw (i + r) r, map_smul, Nat.add_sub_cancel, s.lowering_pow_raising_pow_apply h0 hw, smul_eq_mul]
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range (i + 1))
        (f := fun N : ℕ => gg r N / (x + N) * kp (r + 2 * i) i N) fun N hN => by
          rw [weightStringCoeff_eq_zero _ (by simpa using hN), mul_zero]
      exact hsc ((this.mul_left (kp (r + 2 * i) (i + r) r)).mul_right (ε ((f ^ i) w))) rfl fun N => by ring⟩
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero k0 (hc i hi)), one_smul] at this
theorem IsSl2Triple₂.exists_weight_vector_pow_raising_eq (s : IsSl2Triple₂ e f h) {U : Submodule ℂ S} (ue : ∀ v ∈ U, e v ∈ U) (uf : ∀ v ∈ U, f v ∈ U) (r c M : ℕ)
    {y} (u : y ∈ U) (a : h y = (r + 2 * c : ℂ) • y) (b : (e ^ M) y = 0) :
    ∃ z ∈ U, h z = (r : ℂ) • z ∧ (e ^ c) z = y := by
  let Y : Submodule ℂ S := (U ⊓ h.eigenspace r).map (e ^ c)
  have : y ∈ Y := s.dec ue uf (r + 2 * c) M Y (fun i hi w wu h0 hw => ?_) y u (by exact_mod_cast a) b
  · obtain ⟨z, ⟨a, b⟩, c⟩ := this
    exact ⟨z, a, End.mem_eigenspace_iff.1 b, c⟩
  have k0 : kp ((r + 2 * c : ℕ) + 2 * i) (i + c) c ≠ 0 := weightStringCoeff_ne_zero (r + c + i) (by omega) (by push_cast; ring)
  refine ⟨(kp ((r + 2 * c : ℕ) + 2 * i) (i + c) c)⁻¹ • (f ^ (i + c)) w, Submodule.smul_mem _ _
    ⟨pow_mem uf _ wu, End.mem_eigenspace_iff.2 (by rw [s.wf hw]; push_cast; module)⟩, ?_⟩
  rw [map_smul, s.en h0 hw, smul_smul, inv_mul_cancel₀ k0]; simp
variable {E F H E' F' H' : End ℂ S}
structure Two (E F H E' F' H' : End ℂ S) : Prop where
  s : IsSl2Triple₂ E F H
  s' : IsSl2Triple₂ E' F' H'
  ee : ∀ v, E (E' v) = E' (E v)
  ef : ∀ v, E (F' v) = F' (E v)
  eh : ∀ v, E (H' v) = H' (E v)
  fe : ∀ v, F (E' v) = E' (F v)
  ff : ∀ v, F (F' v) = F' (F v)
  fh : ∀ v, F (H' v) = H' (F v)
  he : ∀ v, H (E' v) = E' (H v)
  hf : ∀ v, H (F' v) = F' (H v)
  hh : ∀ v, H (H' v) = H' (H v)
theorem Two.sl (t : Two E F H E' F' H') : IsSl2Triple₂ (E - F') (F - E') (H - H') :=
  ⟨fun v => by simp [t.s.he, t.s'.hf, t.eh, t.hf]; module, fun v => by simp [t.s.hf, t.s'.he, t.fh, t.he]; module,
    fun v => by simp [t.s.ef, t.s'.ef, t.ee, t.ff]; module⟩
theorem cpow {A B : End ℂ S} (h : ∀ v, A (B v) = B (A v)) (n : ℕ) (v) : (A ^ n) (B v) = B ((A ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pw, ih, h, pw]
structure HighestWeightPair (E H E' H' : End ℂ S) (ε : S →ₗ[ℂ] ℂ) (l l' : ℂ) : Prop where
  e : ∀ v, ε (E v) = 0
  e' : ∀ v, ε (E' v) = 0
  h : ∀ v, ε (H v) = l * ε v
  h' : ∀ v, ε (H' v) = l' * ε v
variable {ε : S →ₗ[ℂ] ℂ} {l l' : ℂ} (t : Two E F H E' F' H') (w : HighestWeightPair E H E' H' ε l l')
include t w
theorem p0 (a : ℕ) (v) : ε (((F - E') ^ a) v) = ε ((F ^ a) v) := by
  induction a generalizing v with
  | zero => simp
  | succ a ih => rw [pw', ih, pw']; simp [cpow t.fe, w.e']
theorem functional_pow_cartan_apply (a : ℕ) (v) : ε (((F - E') ^ a) (H v)) = (l + 2 * a) * ε (((F - E') ^ a) v) := by
  have := congrArg ε (t.s.hfn a v)
  simp only [p0 t w, w.h, map_sub, map_smul, smul_eq_mul] at *
  linear_combination -this
theorem pE' (a : ℕ) (v) : ε (((F - E') ^ a) (E' v)) = 0 := by rw [p0 t w, cpow t.fe, w.e']
theorem pH' (a : ℕ) (v) : ε (((F - E') ^ a) (H' v)) = l' * ε (((F - E') ^ a) v) := by
  rw [p0 t w, cpow t.fh, w.h', p0 t w]
theorem pE (a : ℕ) (v) : ε (((F - E') ^ a) (E v)) = -(a * (l + a - 1)) * ε (((F - E') ^ (a - 1)) v) := by
  induction a generalizing v with
  | zero => simp [w.e]
  | succ a ih =>
    have : (F - E') (E v) = E ((F - E') v) - H v := by simp [t.s.ef, t.ee]; abel
    rw [pw', this, map_sub, map_sub, ih, functional_pow_cartan_apply t w, ← pw']
    rcases a with _ | a <;> simp <;> ring
theorem hwD (a : ℕ) (ha : l = 1 - a) : HighestWeightPair E H E' H' (ε ∘ₗ (F - E') ^ a) (l + 2 * a) l' :=
  ⟨fun v => by simp [pE t w, ha], pE' t w a, functional_pow_cartan_apply t w a, pH' t w a⟩
omit w
theorem sub_pow_apply_raising_comm (N : ℕ) (v) : ((E - F') ^ N) (E v) = E (((E - F') ^ N) v) := cpow (fun v => by simp [t.ef]) N v
theorem qF (N : ℕ) (v) : ((E - F') ^ N) (F' v) = F' (((E - F') ^ N) v) := cpow (fun v => by simp [t.ef]) N v
theorem qH (N : ℕ) (v) : ((E - F') ^ N) (H v) = H (((E - F') ^ N) v) - (2 * N : ℂ) • E (((E - F') ^ (N - 1)) v) := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    have : (E - F') (H v) = H ((E - F') v) - (2 : ℂ) • E v := by simp [t.s.he, t.hf]; abel
    rw [pw', this, map_sub, ih, map_smul, sub_pow_apply_raising_comm t, ← pw', ← pw']
    rcases N with _ | N <;> simp <;> module
theorem qH' (N : ℕ) (v) : ((E - F') ^ N) (H' v) = H' (((E - F') ^ N) v) - (2 * N : ℂ) • F' (((E - F') ^ (N - 1)) v) := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    have : (E - F') (H' v) = H' ((E - F') v) - (2 : ℂ) • F' v := by simp [t.s'.hf, t.eh]; abel
    rw [pw', this, map_sub, ih, map_smul, qF t, ← pw', ← pw']
    rcases N with _ | N <;> simp <;> module
theorem qE' (N : ℕ) (v) : ((E - F') ^ N) (E' v) = E' (((E - F') ^ N) v) + (N : ℂ) • H' (((E - F') ^ (N - 1)) v)
    - (N * (N - 1) : ℂ) • F' (((E - F') ^ (N - 2)) v) := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    have : (E - F') (E' v) = E' ((E - F') v) + H' v := by simp [t.s'.ef, t.ee]; abel
    rw [pw', this, map_add, ih, qH' t, ← pw', ← pw', ← pw']
    rcases N with _ | _ | N <;> simp <;> module
omit t
def Lam (e f : End ℂ S) (ε : S →ₗ[ℂ] ℂ) (r : ℕ) (x : ℂ) (nil : ∀ v, ∃ K, (e ^ K) v = 0) : S →ₗ[ℂ] ℂ :=
  have sm v : Summable fun N : ℕ => gg r N / (x + N) * ε ((f ^ (N + r)) ((e ^ N) v)) :=
    let ⟨K, h⟩ := nil v; summable_of_eventually_zero K fun N l => by simp [pz h l]
  { toFun v := ∑' N : ℕ, gg r N / (x + N) * ε ((f ^ (N + r)) ((e ^ N) v))
    map_add' a b := by simp only [map_add, mul_add]; exact (sm a).tsum_add (sm b)
    map_smul' c a := by simp only [map_smul, smul_eq_mul, mul_left_comm _ c, tsum_mul_left, RingHom.id_apply] }
theorem Lam_sum (ε : S →ₗ[ℂ] ℂ) (r : ℕ) (x : ℂ) (nil : ∀ v, ∃ K, (e ^ K) v = 0) (v) :
    HasSum (fun N : ℕ => gg r N / (x + N) * ε ((f ^ (N + r)) ((e ^ N) v))) (Lam e f ε r x nil v) :=
  let ⟨K, h⟩ := nil v; (summable_of_eventually_zero K fun N l => by simp [pz h l]).hasSum
include t w
theorem hwL (r : ℕ) {x : ℂ} (hl : l = x + 1 - r) (hl' : l' = x + 1) (hx : ∀ N : ℕ, x + N ≠ 0)
    (nil : ∀ v, ∃ K, ((E - F') ^ K) v = 0)
    (R : ∀ v, HasSum (fun N : ℕ => (N + r : ℂ) * gg r N * ε (((F - E') ^ (N + r - 1)) (((E - F') ^ N) v))) 0) :
    HighestWeightPair E H E' H' (Lam (E - F') (F - E') ε r x nil) (2 - l) (2 - l') := by
  have hH : ∀ v, Lam (E - F') (F - E') ε r x nil (H v) = (2 - l) * Lam (E - F') (F - E') ε r x nil v := fun v => by
    obtain ⟨K, hK⟩ := nil v
    have := hasSum_telescope_zero_of_eventually_zero (u := fun N => if N = 0 then 0 else
      2 * gg r (N - 1) * ε (((F - E') ^ (N - 1 + r)) (((E - F') ^ (N - 1)) v))) (K + 1)
      (fun N l => by simp [pz hK (show K ≤ N - 1 by omega)]) rfl
    refine (Lam_sum ε r x nil _).unique ?_
    refine hsc (((Lam_sum (f := F - E') ε r x nil v).mul_left (2 - l)).add this) (by simp) fun N => ?_
    have hN := hx N
    rw [qH t, map_sub, map_sub, map_smul, map_smul, functional_pow_cartan_apply t w, pE t w, hl]
    rcases N with _ | N
    · simp at hN ⊢; field_simp; ring
    · simp only [Nat.add_sub_cancel, Nat.add_right_comm N 1 r, Nat.succ_ne_zero, if_false, smul_eq_mul]
      rw [← neg_eq_iff_eq_neg.2 (alternatingFactorialCoeff_succ r N)]; push_cast at *; field_simp; ring
  refine ⟨fun v => (Lam_sum ε r x nil _).unique ?_, fun v => (Lam_sum ε r x nil _).unique ?_, hH, fun v => ?_⟩
  · refine hsc (R v).neg (by simp) fun N => ?_
    have hN := hx N
    rw [sub_pow_apply_raising_comm t, pE t w, hl]; push_cast; field_simp; ring
  · obtain ⟨K, hK⟩ := nil v
    have := hasSum_telescope_zero_of_eventually_zero (u := fun N => ((N - 1 : ℕ) : ℂ) * gg r (N - 1) * ε (((F - E') ^ (N - 1 + r)) (((E - F') ^ (N - 2)) v)))
      (K + 2) (fun N l => by simp [pz hK (show K ≤ N - 2 by omega)]) (by simp)
    refine hsc this rfl fun N => ?_
    have hN := hx N
    rw [qE' t]
    simp only [map_sub, map_add, map_smul, pE' t w, pH' t w, smul_eq_mul]
    rcases N with _ | _ | N
    · simp
    · simp [hl'] at hN ⊢; field_simp
    · have a : ∀ y, F' y = E y - (E - F') y := by simp
      rw [a, map_sub, map_sub, pE t w, ← pw, hl, hl']
      simp only [Nat.add_sub_cancel, show N + 1 + 1 + r - 1 = N + 1 + r by omega, show N + 1 + 1 - 2 = N by omega,
        show N + 1 + 1 + 1 - 2 = N + 1 by omega]
      rw [← neg_eq_iff_eq_neg.2 (alternatingFactorialCoeff_succ r (N + 1))]; push_cast at *; field_simp; ring
  · have a : Lam (E - F') (F - E') ε r x nil ((H - H') v) = r * Lam (E - F') (F - E') ε r x nil v := by
      refine (Lam_sum ε r x nil _).unique ?_
      refine hsc ((Lam_sum (f := F - E') ε r x nil v).mul_left (r : ℂ)) rfl fun N => ?_
      have a := congrArg (fun y => ε (((F - E') ^ (N + r)) y)) (t.sl.hen N v)
      simp only [map_add, map_smul, smul_eq_mul] at a
      rw [LinearMap.sub_apply, map_sub, map_sub, functional_pow_cartan_apply t w, pH' t w, hl, hl'] at a
      push_cast at a
      linear_combination -(gg r N / (x + N)) * a
    rw [LinearMap.sub_apply, map_sub, hH] at a
    rw [hl, hl'] at *
    linear_combination -a
end LocalHarmonicAnalysis.Lr.E
end
end
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.E
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
abbrev Mx (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Fn (n : ℕ) := G ℂ n → ℂ
theorem lieDeriv_bracket {f : Fn n} (h : SmoothG f) (X Y : Mx n) : lD X (lD Y f) = lD Y (lD X f) + lD (X * Y - Y * X) f := by
  obtain ⟨F, h, e⟩ := h
  funext g
  have c : ContDiffAt ℝ ∞ F (ent g) := h.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))
  have d : DifferentiableAt ℝ (fderiv ℝ F) (ent g) :=
    (c.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have k (X Y : Mx n) : lD X (lD Y f) g = fderiv ℝ (fderiv ℝ F) (ent g) (fun a b => (g.val * X) a b) (fun a b => (g.val * Y) a b)
      + fderiv ℝ F (ent g) fun a b => (g.val * X * Y) a b := by
    refine lD_eq_of_hasDerivAt ?_
    simp only [fun x => lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e Y x)]
    have a := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d.hasFDerivAt (ent_deriv g X) (by simp [expG_zero])
    have b : HasDerivAt (fun t => fun a b => ((g * matrixExpGL X t).val * Y) a b) (fun a b => (g.val * X * Y) a b) 0 :=
      hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
        simp only [mul_apply (N := Y)]
        exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_pi.1 (hasDerivAt_pi.1 (ent_deriv g X) a) c).mul_const _
    simpa [expG_zero] using a.clm_apply b
  rw [Pi.add_apply, k, k, lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e _ g), (c.isSymmSndFDerivAt (by simp)).eq, add_assoc, ← map_add]
  congr 2; funext a b; simp [mul_sub, mul_assoc]
variable {P : Submodule ℂ (Fn n)} (hP : IsGK P)
def DD : Mx n →ₗ[ℝ] End ℂ P where
  toFun X := opM hP (.inr X)
  map_add' X Y := LinearMap.ext fun v => Subtype.ext ((lX (hP _ v.2).1).map_add X Y)
  map_smul' c X := LinearMap.ext fun v => Subtype.ext ((lX (hP _ v.2).1).map_smul c X)
def RR (k : MaximalCompactGL ℂ n) : End ℂ P := opM hP (.inl k)
theorem restrictedLieDeriv_val (X v) : (DD hP X v).1 = lD X v.1 := rfl
theorem RR_val_eq_rt (k v) : (RR hP k v).1 = rt k.1 v.1 := rfl
theorem restrictedTranslate_mul (a b v) : RR hP (a * b) v = RR hP a (RR hP b v) := Subtype.ext (rightTranslate_mul_eq _ _ _)
theorem restrictedTranslate_one (v) : RR hP 1 v = v := Subtype.ext (funext fun g => by simp [RR_val_eq_rt, rt])
theorem DD_commutator (X Y v) : DD hP X (DD hP Y v) = DD hP Y (DD hP X v) + DD hP (X * Y - Y * X) v :=
  Subtype.ext (lieDeriv_bracket (hP _ v.2).1 X Y)
def HolomorphicDerivative : Mx n →ₗ[ℝ] End ℂ P where
  toFun X := (2⁻¹ : ℂ) • (DD hP X - I • DD hP (I • X))
  map_add' X Y := by simp only [smul_add, map_add]; module
  map_smul' c X := by simp only [smul_comm I c, map_smul, RingHom.id_apply]; module
def AntiholomorphicDerivative : Mx n →ₗ[ℝ] End ℂ P where
  toFun X := (2⁻¹ : ℂ) • (DD hP X + I • DD hP (I • X))
  map_add' X Y := by simp only [smul_add, map_add]; module
  map_smul' c X := by simp only [smul_comm I c, map_smul, RingHom.id_apply]; module
theorem Ho_ap (X v) : HolomorphicDerivative hP X v = (2⁻¹ : ℂ) • (DD hP X v - I • DD hP (I • X) v) := rfl
theorem An_apply (X v) : AntiholomorphicDerivative hP X v = (2⁻¹ : ℂ) • (DD hP X v + I • DD hP (I • X) v) := rfl
theorem br4 (X Y : Mx n) (v) :
    DD hP (I • X) (DD hP Y v) = DD hP Y (DD hP (I • X) v) + DD hP (I • (X * Y - Y * X)) v ∧
    DD hP X (DD hP (I • Y) v) = DD hP (I • Y) (DD hP X v) + DD hP (I • (X * Y - Y * X)) v ∧
    DD hP (I • X) (DD hP (I • Y) v) = DD hP (I • Y) (DD hP (I • X) v) - DD hP (X * Y - Y * X) v := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [DD_commutator]
  · simp [smul_sub]
  · simp [smul_sub]
  · simp [smul_smul, sub_eq_add_neg, add_comm]
theorem holomorphicDerivative_bracket (X Y v) : HolomorphicDerivative hP X (HolomorphicDerivative hP Y v) = HolomorphicDerivative hP Y (HolomorphicDerivative hP X v) + HolomorphicDerivative hP (X * Y - Y * X) v := by
  obtain ⟨a, b, c⟩ := br4 hP X Y v
  simp only [Ho_ap, map_smul, map_sub (DD hP _), a, b, c, DD_commutator hP X Y]
  match_scalars <;> ring_nf <;> simp <;> norm_num
theorem An_commutator (X Y v) : AntiholomorphicDerivative hP X (AntiholomorphicDerivative hP Y v) = AntiholomorphicDerivative hP Y (AntiholomorphicDerivative hP X v) + AntiholomorphicDerivative hP (X * Y - Y * X) v := by
  obtain ⟨a, b, c⟩ := br4 hP X Y v
  simp only [An_apply, map_smul, map_add (DD hP _), a, b, c, DD_commutator hP X Y]
  match_scalars <;> ring_nf <;> simp <;> norm_num
theorem Ho_An_comm (X Y v) : HolomorphicDerivative hP X (AntiholomorphicDerivative hP Y v) = AntiholomorphicDerivative hP Y (HolomorphicDerivative hP X v) := by
  obtain ⟨a, b, c⟩ := br4 hP X Y v
  simp only [Ho_ap, An_apply, map_smul, map_add (DD hP _), map_sub (DD hP _), a, b, c, DD_commutator hP X Y]
  match_scalars <;> ring_nf <;> simp <;> norm_num
theorem DD_smul_eq_Ho_add_An (c : ℂ) (X v) : DD hP (c • X) v = c • HolomorphicDerivative hP X v + conj c • AntiholomorphicDerivative hP X v := by
  have : c • X = c.re • X + c.im • I • X := by
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, real_smul, smul_eq_mul]
    conv_lhs => rw [← re_add_im c]
    ring
  rw [this, map_add, map_smul, map_smul, Ho_ap, An_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, ← Complex.coe_smul]
  match_scalars <;> apply Complex.ext <;> simp <;> ring
abbrev sE (i j : Fin n) : Mx n := single i j 1
abbrev sH (i j : Fin n) : Mx n := single i i 1 - single j j 1
theorem sl_of {S : Type} [AddCommGroup S] [Module ℂ S] [Module ℝ S] [SMulCommClass ℂ ℝ S] (L : Mx n →ₗ[ℝ] End ℂ S)
    (br : ∀ X Y v, L X (L Y v) = L Y (L X v) + L (X * Y - Y * X) v) {i j : Fin n} (h : i ≠ j) :
    IsSl2Triple₂ (L (sE i j)) (L (sE j i)) (L (sH i j)) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩ <;> rw [br] <;>
    simp [sub_mul, mul_sub, single_mul_single_same, single_mul_single_of_ne, h, h.symm, two_smul] <;> abel
theorem two {i j : Fin n} (h : i ≠ j) : Two (HolomorphicDerivative hP (sE i j)) (HolomorphicDerivative hP (sE j i)) (HolomorphicDerivative hP (sH i j))
    (AntiholomorphicDerivative hP (sE i j)) (AntiholomorphicDerivative hP (sE j i)) (AntiholomorphicDerivative hP (sH i j)) :=
  ⟨sl_of _ (holomorphicDerivative_bracket hP) h, sl_of _ (An_commutator hP) h, Ho_An_comm hP _ _, Ho_An_comm hP _ _, Ho_An_comm hP _ _, Ho_An_comm hP _ _, Ho_An_comm hP _ _,
    Ho_An_comm hP _ _, Ho_An_comm hP _ _, Ho_An_comm hP _ _, Ho_An_comm hP _ _⟩
abbrev eP (i j : Fin n) : End ℂ P := HolomorphicDerivative hP (sE i j) - AntiholomorphicDerivative hP (sE j i)
theorem rootOperator_eq (i j : Fin n) : eP hP i j = (2⁻¹ : ℂ) • (DD hP (sE i j - sE j i) - I • DD hP (I • (sE i j + sE j i))) := by
  ext1 v; simp [Ho_ap, An_apply]; module
abbrev Sk (n : ℕ) := {Y : Mx n // Yᴴ = -Y}
def exK (Y : Sk n) (t : ℝ) : MaximalCompactGL ℂ n := ⟨matrixExpGL Y.1 t, mem_unitaryMaximalCompact.2 (by
  have : ((t : ℂ) • Y.1)ᴴ = ((-t : ℝ) : ℂ) • Y.1 := by simp [Y.2]
  have e := expG_val Y.1
  simp only [coe_algebraMap] at e
  rw [e, ← Matrix.exp_conjTranspose, this, ← e, ← e, ← Units.val_mul, ← expG_add]
  simp [expG_zero])⟩
def WW (v : P) : Submodule ℂ P := (Submodule.span ℂ ((fun k => rt k v.1) '' UnitaryMaximalCompact ℂ (Fin n))).comap P.subtype
include hP in
theorem finiteDimensional_unitaryTranslateSpan (v : P) : FiniteDimensional ℂ (WW v) :=
  have : FiniteDimensional ℂ _ := (hP _ v.2).2.1
  FiniteDimensional.of_injective (P.subtype.restrict (p := WW v)
    (q := Submodule.span ℂ ((fun k => rt k v.1) '' UnitaryMaximalCompact ℂ (Fin n))) fun _ h => h)
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem RR_mem_WW (k v) : RR hP k v ∈ WW v := rightTranslate_mem_span_translates _ k.2
theorem rep (v : P) : ∃ s : Finset (G ℂ n × P), (∀ t ∈ s, t.2 ∈ WW v) ∧ (∀ w ∈ WW v, w = ∑ t ∈ s, w.1 t.1 • t.2) ∧
    ∀ (Y : Sk n) k, DD hP Y.1 (RR hP k v) = ∑ t ∈ s, (DD hP Y.1 (RR hP k v)).1 t.1 • t.2 := by
  classical
  have := finiteDimensional_unitaryTranslateSpan hP v
  obtain ⟨s, a, b⟩ := interp ((WW v).map P.subtype)
  have c : ∀ t : G ℂ n × Fn n, ∃ w : P, t ∈ s → w ∈ WW v ∧ w.1 = t.2 := fun t => by
    by_cases h : t ∈ s
    · obtain ⟨w, x, y⟩ := a t h; exact ⟨w, fun _ => ⟨x, y⟩⟩
    · exact ⟨0, fun x => absurd x h⟩
  choose w hw using c
  have inj : Set.InjOn (fun t => (t.1, w t)) (s : Set (G ℂ n × Fn n)) := fun x hx y hy e =>
    Prod.ext (congrArg (·.1) e :) (by rw [← (hw x hx).2, ← (hw y hy).2]; exact congrArg (·.2.1) e)
  have b' : ∀ u ∈ WW v, u = ∑ t ∈ s.image fun t => (t.1, w t), u.1 t.1 • t.2 := fun u hu => Subtype.ext (by
    rw [Finset.sum_image inj, b u.1 ⟨u, hu, rfl⟩, Submodule.coe_sum, ← b u.1 ⟨u, hu, rfl⟩]
    conv_lhs => rw [b u.1 ⟨u, hu, rfl⟩]
    exact Finset.sum_congr rfl fun t ht => by simp [(hw t ht).2])
  refine ⟨_, fun t ht => ?_, b', fun Y k => Subtype.ext (funext fun g => ?_)⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht; exact (hw x hx).1
  have sm := (hP _ (RR hP k v).2).1
  refine (hasDerivAt_lD_of_smoothG sm Y.1 g).unique ?_
  have (t : ℝ) := congrFun (congrArg Subtype.val (b' _ (RR_mem_WW hP (exK Y t * k) v))) g
  simp only [restrictedTranslate_mul, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
  exact (HasDerivAt.fun_sum fun t _ => (hasDerivAt_lD_of_smoothG sm Y.1 t.1).mul_const _).congr_of_eventuallyEq (.of_forall this)
theorem DD_mem_WW (Y : Sk n) (v : P) : ∀ w ∈ WW v, DD hP Y.1 w ∈ WW v := fun w hw => by
  obtain ⟨s, a, -, c⟩ := rep hP v
  refine lie_span (X := Y.1) (W := Submodule.span ℂ ((fun k => rt k v.1) '' UnitaryMaximalCompact ℂ (Fin n))) (by rintro _ ⟨k, -, rfl⟩; exact smoothG_rightTranslate (hP _ v.2).1 k) ?_ _ hw
  rintro _ ⟨k, hk, rfl⟩
  change DD hP Y.1 (RR hP ⟨k, hk⟩ v) ∈ WW v
  rw [c]; exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (a t ht)
def s1 (i j : Fin n) : Sk n := ⟨sE i j - sE j i, by simp⟩
def s2 (i j : Fin n) : Sk n := ⟨I • (sE i j + sE j i), by rw [conjTranspose_smul]; simp [add_comm]⟩
def dg (θ : Fin n → ℝ) : Sk n := ⟨diagonal fun a => I * θ a, by simp [diagonal_conjTranspose, Pi.star_def]⟩
def eta (i j : Fin n) : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
theorem hP_eq (i j : Fin n) : HolomorphicDerivative hP (sH i j) - AntiholomorphicDerivative hP (sH i j) = (-I) • DD hP (dg (eta i j)).1 := by
  have : (dg (eta i j)).1 = I • sH i j := by
    ext a b; simp [dg, eta, diagonal_apply, single_apply, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]; grind
  ext1 v; rw [this, LinearMap.smul_apply, DD_smul_eq_Ho_add_An]; simp only [LinearMap.sub_apply (HolomorphicDerivative _ _), conj_I]
  match_scalars <;> simp
theorem exists_rootOperator_pow_translate_eq_zero {i j : Fin n} (h : i ≠ j) (v : P) : ∃ N, ∀ k, (eP hP i j ^ N) (RR hP k v) = 0 := by
  have := finiteDimensional_unitaryTranslateSpan hP v
  obtain ⟨N, hN⟩ := nil_loc (WW v) (two hP h).sl.he (fun w hw => by
    rw [show _ - _ = _ from rootOperator_eq hP i j]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (DD_mem_WW hP (s1 i j) v w hw)
      (Submodule.smul_mem _ _ (DD_mem_WW hP (s2 i j) v w hw))))
    (fun w hw => by rw [hP_eq]; exact Submodule.smul_mem _ _ (DD_mem_WW hP _ v w hw))
  exact ⟨N, fun k => hN _ (RR_mem_WW hP k v)⟩
end LocalHarmonicAnalysis.Lr.E
end
end
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.E
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {P : Submodule ℂ (Fn n)} (hP : IsGK P)
def co (ℓ : Dual ℂ P) : P →ₗ[ℂ] (MaximalCompactGL ℂ n → ℂ) where
  toFun v k := ℓ (RR hP k v)
  map_add' a b := funext fun k => by simp
  map_smul' a b := funext fun k => by simp
theorem co_ap (ℓ v k) : co hP ℓ v k = ℓ (RR hP k v) := rfl
theorem co_der (ℓ v) (Y : Sk n) (k) : HasDerivAt (fun t => co hP ℓ v (exK Y t * k)) (co hP (ℓ ∘ₗ DD hP Y.1) v k) 0 := by
  obtain ⟨s, -, b, c⟩ := rep hP v
  have sm := (hP _ (RR hP k v).2).1
  have (t : ℝ) := congrArg ℓ (b _ (RR_mem_WW hP (exK Y t * k) v))
  rw [co_ap, LinearMap.comp_apply, c]
  simp only [restrictedTranslate_mul, map_sum, map_smul, smul_eq_mul] at this ⊢
  refine (HasDerivAt.fun_sum fun t _ => (hasDerivAt_lD_of_smoothG sm Y.1 t.1).mul_const _).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [co_ap, restrictedTranslate_mul]; exact this t
def CompactCoefficientSpan (n : ℕ) : Submodule ℂ (MaximalCompactGL ℂ n → ℂ) :=
  Submodule.span ℂ {F | ∃ (P : Submodule ℂ (Fn n)) (hP : IsGK P) (ℓ : Dual ℂ P) (v : P), F = co hP ℓ v}
def cs (ℓ : Dual ℂ P) (v : P) : CompactCoefficientSpan n := ⟨co hP ℓ v, Submodule.subset_span ⟨P, hP, ℓ, v, rfl⟩⟩
theorem cs_ap (ℓ v k) : (cs hP ℓ v).1 k = ℓ (RR hP k v) := rfl
theorem mem_of_forall_cs_mem (Y : Submodule ℂ (CompactCoefficientSpan n)) (h : ∀ (P : Submodule ℂ (Fn n)) (hP : IsGK P) ℓ v, cs hP ℓ v ∈ Y) (F : CompactCoefficientSpan n) :
    F ∈ Y := by
  obtain ⟨F, hF⟩ := F
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨P, hP, ℓ, v, rfl⟩ := hx; exact h P hP ℓ v
  | zero => exact Y.zero_mem
  | add _ _ _ _ a b => exact Y.add_mem a b
  | smul c _ _ a => exact Y.smul_mem c a
theorem end_apply_eq_of_cs_eq {A B : End ℂ (CompactCoefficientSpan n)} (h : ∀ (P : Submodule ℂ (Fn n)) (hP : IsGK P) ℓ v, A (cs hP ℓ v) = B (cs hP ℓ v)) (F) :
    A F = B F := mem_of_forall_cs_mem (LinearMap.eqLocus A B) h F
theorem exists_hasDerivAt_exK_mul (Y : Sk n) (F : CompactCoefficientSpan n) : ∃ F' : CompactCoefficientSpan n, ∀ k, HasDerivAt (fun t => F.1 (exK Y t * k)) (F'.1 k) 0 :=
  mem_of_forall_cs_mem { carrier := {F | ∃ F' : CompactCoefficientSpan n, ∀ k, HasDerivAt (fun t => F.1 (exK Y t * k)) (F'.1 k) 0}
                         add_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, fun k => (h k).add (h' k)⟩
                         zero_mem' := ⟨0, fun k => hasDerivAt_const _ _⟩
                         smul_mem' := fun c _ ⟨a, h⟩ => ⟨c • a, fun k => (h k).const_mul c⟩ }
    (fun _ hP ℓ v => ⟨cs hP _ v, co_der hP ℓ v Y⟩) F
theorem choose_hasDerivAt_exp_mul_eq {Y : Sk n} {F F' : CompactCoefficientSpan n} (h : ∀ k, HasDerivAt (fun t => F.1 (exK Y t * k)) (F'.1 k) 0) :
    (exists_hasDerivAt_exK_mul Y F).choose = F' := Subtype.ext (funext fun k => ((exists_hasDerivAt_exK_mul Y F).choose_spec k).unique (h k))
def LeftCompactLieDeriv (Y : Sk n) : End ℂ (CompactCoefficientSpan n) where
  toFun F := (exists_hasDerivAt_exK_mul Y F).choose
  map_add' a b := choose_hasDerivAt_exp_mul_eq fun k => ((exists_hasDerivAt_exK_mul Y a).choose_spec k).add ((exists_hasDerivAt_exK_mul Y b).choose_spec k)
  map_smul' c a := choose_hasDerivAt_exp_mul_eq fun k => ((exists_hasDerivAt_exK_mul Y a).choose_spec k).const_mul c
theorem hasDerivAt_exK_mul_LK (Y : Sk n) (F : CompactCoefficientSpan n) (k) : HasDerivAt (fun t => F.1 (exK Y t * k)) ((LeftCompactLieDeriv Y F).1 k) 0 :=
  (exists_hasDerivAt_exK_mul Y F).choose_spec k
theorem LK_cs_eq_cs_comp_DD (Y : Sk n) (ℓ v) : LeftCompactLieDeriv Y (cs hP ℓ v) = cs hP (ℓ ∘ₗ DD hP Y.1) v := choose_hasDerivAt_exp_mul_eq (co_der hP ℓ v Y)
theorem cs_ext {ℓ ℓ' : Dual ℂ P} (h : ∀ w, ℓ w = ℓ' w) (v) : cs hP ℓ v = cs hP ℓ' v := by rw [LinearMap.ext h]
def eL (i j : Fin n) : End ℂ (CompactCoefficientSpan n) := (2⁻¹ : ℂ) • (LeftCompactLieDeriv (s1 i j) - I • LeftCompactLieDeriv (s2 i j))
def hL (i j : Fin n) : End ℂ (CompactCoefficientSpan n) := (-I) • LeftCompactLieDeriv (dg (eta i j))
theorem eL_cs_eq_cs_comp_eP (i j ℓ v) : eL i j (cs hP ℓ v) = cs hP (ℓ ∘ₗ eP hP i j) v := by
  rw [rootOperator_eq]; ext k; simp [eL, LK_cs_eq_cs_comp_DD, cs_ap, s1, s2, mul_add]
theorem hL_cs_eq_cs_comp_sub (i j ℓ v) : hL i j (cs hP ℓ v) = cs hP (ℓ ∘ₗ (HolomorphicDerivative hP (sH i j) - AntiholomorphicDerivative hP (sH i j))) v := by
  rw [hP_eq]; ext k; simp [hL, LK_cs_eq_cs_comp_DD, cs_ap]
theorem eLn_cs (i j) (N : ℕ) (ℓ v) : (eL i j ^ N) (cs hP ℓ v) = cs hP (ℓ ∘ₗ eP hP i j ^ N) v := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pw, ih, eL_cs_eq_cs_comp_eP]; exact cs_ext hP (fun w => by simp only [LinearMap.comp_apply, pw']) v
theorem slL {i j : Fin n} (h : i ≠ j) : IsSl2Triple₂ (eL j i) (eL i j) (hL i j) := by
  refine ⟨end_apply_eq_of_cs_eq (A := hL i j * eL j i) (B := eL j i * hL i j + (2 : ℂ) • eL j i) fun P hP ℓ v => ?_,
    end_apply_eq_of_cs_eq (A := hL i j * eL i j) (B := eL i j * hL i j - (2 : ℂ) • eL i j) fun P hP ℓ v => ?_,
    end_apply_eq_of_cs_eq (A := eL j i * eL i j) (B := eL i j * eL j i + hL i j) fun P hP ℓ v => ?_⟩ <;>
  have t := (two hP h).sl <;> ext k <;>
  simp only [End.mul_apply, LinearMap.add_apply (eL _ _ * _), LinearMap.sub_apply (eL _ _ * _), LinearMap.smul_apply, eL_cs_eq_cs_comp_eP, hL_cs_eq_cs_comp_sub,
    Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] <;>
  simp only [cs_ap, LinearMap.comp_apply]
  · rw [t.hf]; simp
  · rw [t.he]; simp
  · rw [t.ef]; simp
theorem exists_leftRootOperator_pow_coeff_eq_zero {i j : Fin n} (h : i ≠ j) (ℓ v) : ∃ N, (eL i j ^ N) (cs hP ℓ v) = 0 :=
  let ⟨N, hN⟩ := exists_rootOperator_pow_translate_eq_zero hP h v
  ⟨N, by rw [eLn_cs]; ext k; simp [cs_ap, hN]⟩
theorem LK_comm_of_commute {X Y : Sk n} (h : X.1 * Y.1 = Y.1 * X.1) (F) : LeftCompactLieDeriv X (LeftCompactLieDeriv Y F) = LeftCompactLieDeriv Y (LeftCompactLieDeriv X F) :=
  end_apply_eq_of_cs_eq (A := LeftCompactLieDeriv X * LeftCompactLieDeriv Y) (B := LeftCompactLieDeriv Y * LeftCompactLieDeriv X) (fun P hP ℓ v => by
    simp only [End.mul_apply, LK_cs_eq_cs_comp_DD]
    exact cs_ext hP (fun w => by simp only [LinearMap.comp_apply]; rw [DD_commutator, h]; simp) v) F
def wt (k : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ := I * ∑ a, (k a : ℂ) * θ a
def Wt (k : Fin n → ℤ) (F : CompactCoefficientSpan n) : Prop := ∀ θ, LeftCompactLieDeriv (dg θ) F = wt k θ • F
def SubtorusWeightSpace (i j : Fin n) (k : Fin n → ℤ) : Submodule ℂ (CompactCoefficientSpan n) := ⨅ θ, ⨅ _ : θ i = θ j, (LeftCompactLieDeriv (dg θ)).eigenspace (wt k θ)
theorem mem_subtorusWeightSpace {i j k} {F : CompactCoefficientSpan n} : F ∈ SubtorusWeightSpace i j k ↔ ∀ θ, θ i = θ j → LeftCompactLieDeriv (dg θ) F = wt k θ • F := by
  simp [SubtorusWeightSpace, End.mem_eigenspace_iff]
theorem diagonal_commute_elementary {i j : Fin n} {θ : Fin n → ℝ} (h : θ i = θ j) : (dg θ).1 * sE i j = sE i j * (dg θ).1 := by
  ext a b; simp [dg, single_apply]; grind
theorem eL_mem_UU {i j k a b} (h : ∀ θ : Fin n → ℝ, θ i = θ j → θ a = θ b) : ∀ F ∈ SubtorusWeightSpace i j k, eL a b F ∈ SubtorusWeightSpace i j k :=
  fun F hF => mem_subtorusWeightSpace.2 fun θ e => by
    have a1 := diagonal_commute_elementary (h θ e); have a2 := diagonal_commute_elementary (h θ e).symm
    have b1 := LK_comm_of_commute (X := dg θ) (Y := s1 a b) (by simp only [s1, mul_sub, sub_mul, a1, a2]) F
    have b2 := LK_comm_of_commute (X := dg θ) (Y := s2 a b)
      (by simp only [s2, mul_add, add_mul, a1, a2, mul_smul_comm, smul_mul_assoc]) F
    simp only [eL, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, b1, b2, mem_subtorusWeightSpace.1 hF θ e]; module
theorem wt_eta {i j : Fin n} (k) : wt k (eta i j) = I * (k i - k j) := by
  simp [wt, eta, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]
theorem Wt.h {k} {F : CompactCoefficientSpan n} (w : Wt k F) (i j : Fin n) : hL i j F = (k i - k j : ℂ) • F := by
  simp [hL, w _, wt_eta, ← neg_smul, smul_smul, ← mul_assoc]
theorem Wt.u {k} {F : CompactCoefficientSpan n} (w : Wt k F) (i j : Fin n) : F ∈ SubtorusWeightSpace i j k := mem_subtorusWeightSpace.2 fun θ _ => w θ
theorem wt_of {i j : Fin n} (ij : i ≠ j) {k F} (u : F ∈ SubtorusWeightSpace i j k) (h : hL i j F = (k i - k j : ℂ) • F) : Wt k F := fun θ => by
  obtain ⟨c, hc⟩ : ∃ c, c = (θ i - θ j) / 2 := ⟨_, rfl⟩
  have a := mem_subtorusWeightSpace.1 u (θ - c • eta i j) (by simp [eta, ij, ij.symm, hc]; ring)
  have b : LeftCompactLieDeriv (dg θ) F = LeftCompactLieDeriv (dg (θ - c • eta i j)) F + (c : ℂ) • LeftCompactLieDeriv (dg (eta i j)) F :=
    end_apply_eq_of_cs_eq (B := LeftCompactLieDeriv _ + (c : ℂ) • LeftCompactLieDeriv _) (fun P hP ℓ v => by
      have : (dg θ).1 = (dg (θ - c • eta i j)).1 + c • (dg (eta i j)).1 := by
        ext a b; simp [dg, diagonal_apply]; split_ifs <;> ring
      ext k; simp [LK_cs_eq_cs_comp_DD, cs_ap, this]) F
  have d : LeftCompactLieDeriv (dg (eta i j)) F = wt k (eta i j) • F := by
    rw [wt_eta, mul_smul, ← h]; simp [hL, smul_smul]
  rw [b, a, d, smul_smul, ← add_smul]; congr 1
  simp only [wt, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp; ring
theorem mem_UU_congr {i j : Fin n} (ij : i ≠ j) {k k' : Fin n → ℤ} (h : ∀ a, a ≠ i → a ≠ j → k a = k' a)
    (s : k i + k j = k' i + k' j) {F} (u : F ∈ SubtorusWeightSpace i j k) : F ∈ SubtorusWeightSpace i j k' := mem_subtorusWeightSpace.2 fun θ e => by
  rw [mem_subtorusWeightSpace.1 u θ e]; congr 1
  have : ∑ a, ((k a : ℂ) * θ a - k' a * θ a) = _ :=
    Finset.sum_eq_add i j ij (fun c _ e => by simp [h c e.1 e.2]) (by simp) (by simp)
  rw [Finset.sum_sub_distrib, e] at this
  have s' : (k i + k j : ℂ) = k' i + k' j := by exact_mod_cast s
  unfold wt; linear_combination I * this + I * θ j * s'
theorem Wt.exp {k} {F : CompactCoefficientSpan n} (w : Wt k F) (θ x) : F.1 (exK (dg θ) 1 * x) = Complex.exp (wt k θ) * F.1 x := by
  have ad (s t) : exK (dg θ) (s + t) = exK (dg θ) s * exK (dg θ) t := Subtype.ext (expG_add _ _ _)
  have d (s : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (-(wt k θ * t)) * F.1 (exK (dg θ) t * x)) 0 s := by
    have a := hasDerivAt_exK_mul_LK (dg θ) F (exK (dg θ) s * x)
    rw [w, ← sub_self s] at a
    have b := a.comp_sub_const s s
    simp only [← mul_assoc, ← ad, sub_add_cancel] at b
    refine (((hasDerivAt_id s).ofReal_comp.const_mul (wt k θ)).neg.cexp.mul b).congr_deriv ?_
    simp; ring
  have := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) 1 0
  have z : exK (dg θ) 0 = 1 := Subtype.ext (expG_zero _)
  simp only [z, ofReal_one, ofReal_zero, mul_one, mul_zero, neg_zero, Complex.exp_zero, one_mul] at this
  rw [← this, ← mul_assoc, ← Complex.exp_add]; simp
theorem Wt.tor {k} {F : CompactCoefficientSpan n} (w : Wt k F) (u : Fin n → ℂ) (t : MaximalCompactGL ℂ n) (h : t.1.val.BlockTriangular id) (x) :
    F.1 (t * x) = (∏ a, chC (k a) (u a) (t.1.val a a)) * F.1 x := by
  have i : (t.1⁻¹).val = t.1.valᴴ := by rw [coe_units_inv]; exact inv_eq_left_inv (mem_unitaryMaximalCompact.1 t.2)
  obtain ⟨a, b⟩ := tri_inv h
  rw [i] at a b
  have n1 (c) : ‖t.1.val c c‖ = 1 := by
    have := congrArg norm (b c)
    have z := norm_pos_iff.2 (tri_ne h c)
    simp only [conjTranspose_apply, norm_star, norm_inv] at this
    field_simp at this; nlinarith
  have e (c) : Complex.exp (I * arg (t.1.val c c)) = t.1.val c c := by
    have := norm_mul_exp_arg_mul_I (t.1.val c c); rwa [n1, ofReal_one, one_mul, mul_comm] at this
  have : t = exK (dg fun c => arg (t.1.val c c)) 1 := Subtype.ext (Units.ext (by
    change _ = (matrixExpGL _ 1).val
    rw [expG_val]; simp only [dg, map_one, one_smul, exp_diagonal]
    ext c d
    rcases lt_trichotomy c d with l | rfl | l
    · simpa [l.ne] using a l
    · simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, e]
    · simpa [l.ne'] using h l))
  conv_lhs => rw [this, w.exp]
  congr 1
  rw [wt, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [chC, n1, mul_left_comm, exp_int_mul, e]; simp
theorem SS_exists_smooth_extension (F : CompactCoefficientSpan n) : ∃ Φ : Fn n, SmoothG Φ ∧ (∀ k : MaximalCompactGL ℂ n, Φ k = F.1 k) ∧
    ∃ W : Submodule ℂ (MaximalCompactGL ℂ n → ℂ), FiniteDimensional ℂ W ∧ ∀ k, (fun x => F.1 (x * k)) ∈ W := by
  refine mem_of_forall_cs_mem
    { carrier := {F | ∃ Φ : Fn n, SmoothG Φ ∧ (∀ k : MaximalCompactGL ℂ n, Φ k = F.1 k) ∧
        ∃ W : Submodule ℂ (MaximalCompactGL ℂ n → ℂ), FiniteDimensional ℂ W ∧ ∀ k, (fun x => F.1 (x * k)) ∈ W}
      add_mem' := fun ⟨_, a, b, W, _, c⟩ ⟨_, a', b', W', _, c'⟩ => ⟨_, smoothG_add₂ a a', fun k => by simp [b, b'],
        W ⊔ W', inferInstance, fun k => Submodule.add_mem_sup (c k) (c' k)⟩
      zero_mem' := ⟨_, smoothG_const 0, fun _ => rfl, ⊥, inferInstance, fun _ => rfl⟩
      smul_mem' := fun t _ ⟨_, a, b, W, _, c⟩ => ⟨_, smoothG_smul t a, fun k => by simp [b],
        W, inferInstance, fun k => W.smul_mem t (c k)⟩ } (fun P hP ℓ v => ?_) F
  obtain ⟨s, -, b, -⟩ := rep hP v
  have := finiteDimensional_unitaryTranslateSpan hP v
  refine ⟨∑ t ∈ s, ℓ t.2 • (v.1 ∘ (t.1 * ·)), (SmS ℂ (Fin n)).sum_mem fun t _ => smoothG_smul _ (AutomorphicRepresentationsGL.Loc.smoothG_comp (hP _ v.2).1 fun a b =>
    ⟨fun x => ∑ c, t.1.val a c * x c b, by fun_prop, fun _ => rfl⟩), fun k => ?_, (WW v).map (co hP ℓ), inferInstance,
    fun k => ⟨_, RR_mem_WW hP k v, funext fun x => by simp [cs_ap, co_ap, restrictedTranslate_mul]⟩⟩
  have := congrArg ℓ (b _ (RR_mem_WW hP k v))
  simp only [cs_ap, this, map_sum, map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
abbrev ch (k : Fin n → ℤ) (u : Fin n → ℂ) : Fin n → ℂ → ℂ := fun a => chC (k a) (u a)
theorem qc (k u) : IsQuasiCharacter₂ (chC k u) := ⟨(complexCharHom k u).map_one, fun x y _ _ => (complexCharHom k u).map_mul x y, contDiffOn_complexCharHom k u, fun x h => by
  simp [chC, h]⟩
theorem Wt.ext (hE : Ext ℂ) {k} {F : CompactCoefficientSpan n} (w : Wt k F) (u) : ∃ f ∈ PrincipalSeriesSubmodule₂ (ch k u), ∀ x : MaximalCompactGL ℂ n, f x = F.1 x := by
  obtain ⟨Φ, a, b, W, _, c⟩ := SS_exists_smooth_extension F
  obtain ⟨f, -, e, -, g⟩ := (hE n).2.2 (ch k u) Φ (fun _ => qc _ _) fun t ht h x hx =>
    (b (⟨t, ht⟩ * ⟨x, hx⟩)).trans ((w.tor u ⟨t, ht⟩ h _).trans (by rw [← b]))
  refine ⟨f, g a (Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)), fun x => (e _ x.2).trans (b x)⟩
  rintro _ ⟨y, rfl⟩
  have := c y
  simp only [← b] at this; exact this
end LocalHarmonicAnalysis.Lr.E
end
end
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.E
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {P : Submodule ℂ (Fn n)} (hP : IsGK P)
def bt (p q : Fin n → ℂ) (X : Mx n) : ℂ := ∑ a, (p a * X a a + q a * conj (X a a))
def IsHighestWeightFunctional (ℓ : Dual ℂ P) (p q : Fin n → ℂ) : Prop :=
  ∀ X : Mx n, X.BlockTriangular id → ∀ v, ℓ (DD hP X v) = bt p q X * ℓ v
def pp (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) : ℂ := u a + k a / 2 + rhoB n a
def qq (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) : ℂ := u a - k a / 2 + rhoB n a
def ev : Dual ℂ P := LinearMap.proj 1 ∘ₗ P.subtype
theorem cs_ev (v : P) (x : MaximalCompactGL ℂ n) : (cs hP ev v).1 x = v.1 x := by simp [cs_ap, ev, RR_val_eq_rt, rt]
theorem gk (χ : Fin n → ℂ → ℂ) : IsGK (PrincipalSeriesSubmodule₂ χ) := span_principalSeriesKFinite χ ▸ isGK_span_prin
theorem fac (k : ℤ) (u r : ℂ) {x : ℂ} (h : x ≠ 0) : chC k u x * (‖x‖ : ℂ) ^ ((finrank ℝ ℂ : ℂ) * r) =
    Complex.exp ((u + k / 2 + r) * log x + (u - k / 2 + r) * conj (log x)) := by
  have z := norm_pos_iff.2 h
  have e : x / ‖x‖ = Complex.exp (arg x * I) := by
    rw [div_eq_iff (by simpa using h), mul_comm, norm_mul_exp_arg_mul_I]
  rw [chC, e, ← exp_int_mul, ofReal_cpow_eq_exp_log z, ofReal_cpow_eq_exp_log z, ← Complex.exp_add, ← Complex.exp_add, Complex.log]
  simp only [map_add, map_mul, conj_ofReal, conj_I, finrank_real_complex]
  congr 1; push_cast; ring
variable {k : Fin n → ℤ} {u : Fin n → ℂ}
theorem lD_one_of_blockTriangular {f : Fn n} (h : f ∈ PrincipalSeriesSubmodule₂ (ch k u)) {U : Mx n} (hU : U.BlockTriangular id) :
    lD U f 1 = bt (pp k u) (qq k u) U * f 1 := by
  have d (c) : HasDerivAt (fun t => log ((matrixExpGL U t).val c c)) (U c c) 0 := by
    simpa [expG_zero] using (exp_deriv U 0 c c).clog_real (by simp [expG_zero])
  have b : HasDerivAt (fun t => Complex.exp (∑ c, (pp k u c * log ((matrixExpGL U t).val c c) +
      qq k u c * conj (log ((matrixExpGL U t).val c c)))) * f 1) _ 0 :=
    (HasDerivAt.fun_sum fun c _ => ((d c).const_mul _).fun_add ((d c).star.const_mul _)).cexp.mul_const _
  refine (lD_eq_of_hasDerivAt (b.congr_of_eventuallyEq (.of_forall fun t => ?_))).trans (by simp [expG_zero, bt])
  have tr : (matrixExpGL U t).val.BlockTriangular id := by
    rw [expG_val]; exact BlockTriangular.exp (fun _ _ l => by simp [hU l])
  have := h.2.2 _ 1 tr
  simp only [one_mul, mul_one] at this ⊢
  rw [this, Complex.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun c _ => fac _ _ _ (tri_ne tr c)
theorem isHighestWeightFunctional_eval : IsHighestWeightFunctional (gk (ch k u)) ev (pp k u) (qq k u) := fun _ hX v => lD_one_of_blockTriangular v.2 hX
theorem IsHighestWeightFunctional.wt {ℓ} (h : IsHighestWeightFunctional hP ℓ (pp k u) (qq k u)) (v) : Wt k (cs hP ℓ v) := fun θ => by
  rw [LK_cs_eq_cs_comp_DD]; ext x
  have : bt (pp k u) (qq k u) (dg θ).1 = E.wt k θ := by
    simp only [bt, E.wt, Finset.mul_sum, dg, diagonal_apply_eq, pp, qq, map_mul, conj_I, conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [cs_ap, h (dg θ).1 (blockTriangular_diagonal _), this]
theorem principalSeries_ext_maximalCompact {χ} {f f' : Fn n} (h : f ∈ PrincipalSeriesSubmodule₂ χ) (h' : f' ∈ PrincipalSeriesSubmodule₂ χ) (e : ∀ x : MaximalCompactGL ℂ n, f x = f' x) : f = f' :=
  funext fun g => by
    obtain ⟨b, x, hx, t, rfl⟩ := iwasawa_decomposition₂ g
    rw [h.2.2 _ _ t, h'.2.2 _ _ t, e ⟨x, hx⟩]
theorem RR_DD_eq_DD_conj (x : MaximalCompactGL ℂ n) (X v) : RR hP x (DD hP X v) = DD hP (x.1.val * X * (x.1⁻¹).val) (RR hP x v) :=
  Subtype.ext (rt_lD_eq_lD_conj _ _)
theorem frob (hE : Ext ℂ) {ℓ} (h : IsHighestWeightFunctional hP ℓ (pp k u) (qq k u)) : ∃ A : P →ₗ[ℂ] PrincipalSeriesSubmodule₂ (ch k u),
    (∀ v (x : MaximalCompactGL ℂ n), (A v).1 x = (cs hP ℓ v).1 x) ∧ (∀ x v, A (RR hP x v) = RR (gk _) x (A v)) ∧
      ∀ X v, A (DD hP X v) = DD (gk _) X (A v) := by
  choose A a b using fun v => (IsHighestWeightFunctional.wt hP h v).ext hE u
  let L : P →ₗ[ℂ] PrincipalSeriesSubmodule₂ (ch k u) :=
    { toFun v := ⟨A v, a v⟩
      map_add' v w := Subtype.ext (principalSeries_ext_maximalCompact (a _) (add_mem (a v) (a w)) fun x => by simp [b, cs])
      map_smul' c v := Subtype.ext (principalSeries_ext_maximalCompact (a _) (Submodule.smul_mem _ c (a v)) fun x => by simp [b, cs]) }
  have r : ∀ x v, L (RR hP x v) = RR (gk _) x (L v) := fun x v => Subtype.ext (principalSeries_ext_maximalCompact (a _) (RR (gk _) x (L v)).2
    fun y => (b _ _).trans (Eq.trans (by simp [cs_ap, restrictedTranslate_mul]) (b v (y * x)).symm))
  have o (v) : ev (L v) = ℓ v := (b v 1).trans (by simp [cs_ap, restrictedTranslate_one])
  have key (Y w) : ℓ (DD hP Y w) = ev (DD (gk _) Y (L w)) := by
    let Z : Mx n := of fun a b => if b < a then Y a b else 0
    let S : Sk n := ⟨Z - Zᴴ, by simp⟩
    have t : (Y - S.1).BlockTriangular id := fun a b (l : b < a) => by simp [S, Z, l, l.not_gt]
    have s : ℓ (DD hP S.1 w) = ev (DD (gk _) S.1 (L w)) := by
      have := co_der hP ℓ w S 1
      rw [co_ap, restrictedTranslate_one] at this
      refine (lD_eq_of_hasDerivAt (this.congr_of_eventuallyEq (.of_forall fun t => ?_))).symm
      simp only [mul_one, one_mul]; exact b w (exK S t)
    have := (h _ t w).trans (by rw [← o, ← isHighestWeightFunctional_eval _ t])
    simp only [map_sub, LinearMap.sub_apply] at this
    linear_combination this + s
  refine ⟨L, b, r, fun X v => Subtype.ext (principalSeries_ext_maximalCompact (a _) (DD (gk _) X (L v)).2 fun x => ?_)⟩
  refine (b _ _).trans ?_
  rw [← cs_ev (gk _)]
  simp only [cs_ap, RR_DD_eq_DD_conj, key, r]
variable (i j : Fin n)
def ZZ (X : Mx n) : Prop := X.BlockTriangular id ∧ X i j = 0 ∧ X i i = X j j
def Gd (p q : Fin n → ℂ) (ℓ : Dual ℂ P) : Prop := ∀ X, ZZ i j X → ∀ v, ℓ (DD hP X v) = bt p q X * ℓ v
variable {i j} (ij : i.val + 1 = j.val) {p q p' q' : Fin n → ℂ} {ℓ : Dual ℂ P}
include ij
theorem ZZ.br {X} (h : ZZ i j X) {Y : Mx n} (c : ℂ) (hY : Y = c • sE i j ∨ Y = c • sE j i) :
    ZZ i j (Y * X - X * Y) ∧ ∀ a, (Y * X - X * Y) a a = 0 := by
  obtain ⟨t, a, b⟩ := h
  have t' : ∀ a b : Fin n, b.val < a.val → X a b = 0 := fun a b l => t l
  have e (x y : Fin n) (a b) : ((c • sE x y) * X - X * (c • sE x y)) a b =
      c * ((if a = x then X y b else 0) - if b = y then X a x else 0) := by
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub]
    congr 2
    · simp [mul_apply, single_apply, ite_and, eq_comm]
    · by_cases h : b = y <;> simp [mul_apply, single_apply, ite_and, eq_comm, h]
  rcases hY with rfl | rfl <;> refine ⟨⟨fun a b (l : b.val < a.val) => ?_, ?_, ?_⟩, fun a => ?_⟩ <;> simp only [e] <;> grind
theorem Gd.D (g : Gd hP i j p q ℓ) {Y : Mx n} (c : ℂ) (hY : Y = c • sE i j ∨ Y = c • sE j i) :
    Gd hP i j p q (ℓ ∘ₗ DD hP Y) := fun X h v => by
  obtain ⟨a, b⟩ := h.br ij c hY
  simp only [LinearMap.comp_apply]
  rw [DD_commutator, map_add, g _ h, g _ a]; simp only [bt, b]; simp
theorem Gd.e (g : Gd hP i j p q ℓ) {a b} (h : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) : Gd hP i j p q (ℓ ∘ₗ eP hP a b) :=
  fun X hX v => by
  have a1 := g.D hP ij 1 (.inl rfl) X hX v; have a2 := g.D hP ij 1 (.inr rfl) X hX v
  have a3 := g.D hP ij I (.inl rfl) X hX v; have a4 := g.D hP ij I (.inr rfl) X hX v
  simp only [one_smul, LinearMap.comp_apply] at a1 a2 a3 a4
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [LinearMap.comp_apply, LinearMap.sub_apply (HolomorphicDerivative _ _), Ho_ap, An_apply, map_sub ℓ, map_add ℓ, map_smul ℓ,
    a1, a2, a3, a4, smul_eq_mul] <;> ring
theorem Gd.en (g : Gd hP i j p q ℓ) {a b} (h : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) (N : ℕ) :
    Gd hP i j p q (ℓ ∘ₗ eP hP a b ^ N) := by
  induction N with
  | zero => exact g
  | succ N ih => rw [pow_succ]; exact ih.e hP ij h
theorem Gd.lam (g : Gd hP i j p q ℓ) (r x nil) : Gd hP i j p q (Lam (eP hP i j) (eP hP j i) ℓ r x nil) := fun X h v =>
  (Lam_sum ℓ r x nil _).unique (hsc ((Lam_sum (f := eP hP j i) ℓ r x nil v).mul_left (bt p q X)) rfl fun N => by
    have := (g.en hP ij (.inr ⟨rfl, rfl⟩) (N + r)).en hP ij (.inl ⟨rfl, rfl⟩) N X h v
    simp only [LinearMap.comp_apply] at this
    rw [this]; ring)
abbrev HwP (i j : Fin n) (ℓ : Dual ℂ P) (l l' : ℂ) :=
  HighestWeightPair (HolomorphicDerivative hP (sE i j)) (HolomorphicDerivative hP (sH i j)) (AntiholomorphicDerivative hP (sE i j)) (AntiholomorphicDerivative hP (sH i j)) ℓ l l'
theorem bt_smul_sE (c : ℂ) : bt p q (c • sE i j) = 0 := by
  have : i ≠ j := by grind
  simp [bt, single_apply, show ∀ a, ¬(i = a ∧ j = a) by grind]
theorem weight_smul_coroot (c : ℂ) : bt p q (c • sH i j) = c * (p i - p j) + conj c * (q i - q j) := by
  simp [bt, single_apply, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, apply_ite conj]; ring
theorem tri_E (c : ℂ) : (c • sE i j).BlockTriangular id := fun a b (l : b.val < a.val) => by
  simp [single_apply]; grind
omit ij in
theorem tri_H (c : ℂ) : (c • sH i j).BlockTriangular id := fun a b (l : b.val < a.val) => by
  simp [single_apply]; grind
theorem IsHighestWeightFunctional.hw (h : IsHighestWeightFunctional hP ℓ p q) : HwP hP i j ℓ (p i - p j) (q i - q j) := by
  have a1 := h _ (tri_E ij 1); have a2 := h _ (tri_E ij I)
  have a3 := h _ (tri_H (i := i) (j := j) 1); have a4 := h _ (tri_H (i := i) (j := j) I)
  rw [bt_smul_sE ij] at a1 a2; rw [weight_smul_coroot ij] at a3 a4
  simp only [one_smul, conj_I, map_one] at a1 a2 a3 a4
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩ <;>
  simp only [Ho_ap, An_apply, map_sub ℓ, map_add ℓ, map_smul ℓ, a1, a2, a3, a4, smul_eq_mul]
  · ring
  · ring
  · linear_combination (-2⁻¹ * (p i - p j - (q i - q j)) * ℓ v) * I_sq
  · linear_combination (2⁻¹ * (p i - p j - (q i - q j)) * ℓ v) * I_sq
theorem isHighestWeightFunctional_of_eq_off_pair (g : Gd hP i j p q ℓ) (w : HwP hP i j ℓ (p' i - p' j) (q' i - q' j))
    (h : ∀ a, a ≠ i → a ≠ j → p a = p' a ∧ q a = q' a) (s : p i + p j = p' i + p' j) (s' : q i + q j = q' i + q' j) :
    IsHighestWeightFunctional hP ℓ p' q' := fun X t v => by
  have ne : i ≠ j := by grind
  obtain ⟨y, hy⟩ : ∃ y, y = (X i i - X j j) / 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X - X i j • sE i j - y • sH i j := ⟨_, rfl⟩
  have z : ZZ i j Z := hZ ▸ ⟨(t.sub (tri_E ij _)).sub (tri_H _), by simp [ne, ne.symm], by simp [ne, ne.symm, hy]; ring⟩
  have e : X = Z + X i j • sE i j + y • sH i j := by rw [hZ]; abel
  have b : bt p q Z = bt p' q' Z := by
    have : ∑ a, ((p a * Z a a + q a * conj (Z a a)) - (p' a * Z a a + q' a * conj (Z a a))) = _ :=
      Finset.sum_eq_add i j ne (fun c _ e => by simp [h c e.1 e.2]) (by simp) (by simp)
    rw [Finset.sum_sub_distrib, z.2.2] at this
    unfold bt; linear_combination this + Z j j * s + conj (Z j j) * s'
  have ad (A B : Mx n) : bt p' q' (A + B) = bt p' q' A + bt p' q' B := by
    simp only [bt, Matrix.add_apply, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ad, ad, bt_smul_sE ij, weight_smul_coroot ij, ← b]
  simp only [map_add, LinearMap.add_apply, DD_smul_eq_Ho_add_An, map_smul ℓ, g _ z, w.e, w.e', w.h, w.h', smul_eq_mul]; ring
end LocalHarmonicAnalysis.Lr.E
end
end
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.E
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {P Q M : Submodule ℂ (Fn n)} (hP : IsGK P) (hQ : IsGK Q)
def IsHom (A : P →ₗ[ℂ] Q) : Prop := (∀ x v, A (RR hP x v) = RR hQ x (A v)) ∧ ∀ X v, A (DD hP X v) = DD hQ X (A v)
theorem maps_hom {A : P →ₗ[ℂ] Q} (h : IsHom hP hQ A) {T} (t : IsGKModuleMap (MonoidHom.id _) Q M T) {v} (e : T (A v).1 ≠ 0) :
    Maps (MonoidHom.id _) P M := by
  obtain ⟨B, hB⟩ := (Q.subtype ∘ₗ A).exists_extend
  have b (w : P) : B w.1 = (A w).1 := LinearMap.congr_fun hB w
  refine ⟨T ∘ₗ B, fun f hf => ?_, v.1, v.2, by rwa [LinearMap.comp_apply, b]⟩
  obtain ⟨t1, t2, t3⟩ := t _ (A ⟨f, hf⟩).2
  have b0 : B f = _ := b ⟨f, hf⟩
  simp only [LinearMap.comp_apply, b0]
  refine ⟨t1, fun k hk => ?_, fun X g => ?_⟩
  · rw [show B (rt k f) = _ from b (RR hP ⟨k, hk⟩ ⟨f, hf⟩), h.1]; exact t2 k hk
  · rw [show B (lieDerivativeAlong _ X f) = _ from b (DD hP X ⟨f, hf⟩), h.2]; exact t3 X g
theorem maps_quot {D : P →ₗ[ℂ] Q} (h : IsHom hP hQ D) (s : Function.Surjective D) {T} (t : IsGKModuleMap (MonoidHom.id _) P M T)
    {f} (hf : f ∈ P) (e : T f ≠ 0) (z : ∀ v, D v = 0 → T v.1 = 0) : Maps (MonoidHom.id _) Q M := by
  obtain ⟨S, hS⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  obtain ⟨B, hB⟩ := (T ∘ₗ P.subtype ∘ₗ S).exists_extend
  have b (w : P) : B (D w).1 = T w.1 := (LinearMap.congr_fun hB (D w)).trans (by
    have := z (S (D w) - w) (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hS _)
    rwa [Submodule.coe_sub, map_sub, sub_eq_zero] at this)
  refine ⟨B, fun y hy => ?_, _, (D ⟨f, hf⟩).2, by rwa [b]⟩
  obtain ⟨w, hw⟩ := s ⟨y, hy⟩
  obtain rfl : (D w).1 = y := congrArg Subtype.val hw
  obtain ⟨t1, t2, t3⟩ := t _ w.2
  rw [b]
  refine ⟨t1, fun k hk => ?_, fun X g => ?_⟩
  · rw [show rt k (D w).1 = _ from (congrArg Subtype.val (h.1 ⟨k, hk⟩ w)).symm, b]; exact t2 k hk
  · rw [show lieDerivativeAlong _ X (D w).1 = _ from (congrArg Subtype.val (h.2 X w)).symm, b]; exact t3 X g
def evS (x : MaximalCompactGL ℂ n) : CompactCoefficientSpan n →ₗ[ℂ] ℂ := LinearMap.proj x ∘ₗ (CompactCoefficientSpan n).subtype
theorem evalFunctional_apply (x) (F : CompactCoefficientSpan n) : evS x F = F.1 x := rfl
variable (hE : Ext ℂ) {i j : Fin n} (ij : i.val + 1 = j.val) {k k' : Fin n → ℤ} {u u' : Fin n → ℂ} {r : ℕ}
theorem hasTorusWeight_eval_coefficient (v : PrincipalSeriesSubmodule₂ (ch k u)) : Wt k (cs (gk _) ev v) := IsHighestWeightFunctional.wt _ isHighestWeightFunctional_eval v
include ij
theorem rho_eq_rho_add_one : rhoB n i = rhoB n j + 1 := by simp [rhoB, ← ij]; ring
include hE
theorem lift (o : ∀ a, a ≠ i → a ≠ j → k a = k' a) (s : k i + k j = k' i + k' j) {z} (a : z ∈ SubtorusWeightSpace i j k)
    (b : hL i j z = (k' i - k' j : ℂ) • z) (u') : ∃ v : PrincipalSeriesSubmodule₂ (ch k' u'), cs (gk _) ev v = z := by
  have ne : i ≠ j := by grind
  obtain ⟨v, hv, e⟩ := (wt_of ne (mem_UU_congr ne o s a) b).ext hE u'
  exact ⟨⟨v, hv⟩, Subtype.ext (funext fun x => (cs_ev _ _ _).trans (e x))⟩
theorem opA (hr : (k i : ℂ) - k j = r) (o : ∀ a, a ≠ i → a ≠ j → k a = k' a ∧ u a = u' a)
    (a1 : k' i = k j) (a2 : k' j = k i) (a3 : u' i = u j) (a4 : u' j = u i) {x : ℂ} (ex : x = u j - u i + r / 2)
    (hx : ∀ N : ℕ, x + N ≠ 0) : ∃ A : PrincipalSeriesSubmodule₂ (ch k' u') →ₗ[ℂ] PrincipalSeriesSubmodule₂ (ch k u), IsHom (gk _) (gk _) A ∧
      ∀ f N, (eL j i ^ N) (cs (gk _) ev f) = 0 → (∀ s < N, cc x r s ≠ 0) → ∃ v, A v = f := by
  have ne : i ≠ j := by grind
  have rh := rho_eq_rho_add_one ij
  have nil : ∀ v : PrincipalSeriesSubmodule₂ (ch k' u'), ∃ K, (eP (gk _) i j ^ K) v = 0 := fun v =>
    let ⟨N, h⟩ := exists_rootOperator_pow_translate_eq_zero (gk _) ne v; ⟨N, by simpa [restrictedTranslate_one] using h 1⟩
  have w := hwL (two (gk (ch k' u')) ne) (IsHighestWeightFunctional.hw _ ij isHighestWeightFunctional_eval) r (x := x)
    (by simp only [pp, a1, a2, a3, a4, rh, ex]; linear_combination (-2⁻¹ : ℂ) * hr)
    (by simp only [qq, a1, a2, a3, a4, rh, ex]; linear_combination (2⁻¹ : ℂ) * hr) hx nil fun v => by
      obtain ⟨N, hN⟩ := exists_leftRootOperator_pow_coeff_eq_zero (gk _) ne ev v
      simpa only [eLn_cs, evalFunctional_apply, cs_ap, restrictedTranslate_one, LinearMap.comp_apply] using
        (slL ne).rel (evS 1) r N (y := cs (gk _) ev v) (by rw [(hasTorusWeight_eval_coefficient v).h, a1, a2, ← hr, neg_sub]) hN
  have g : Gd (gk (ch k' u')) i j (pp k' u') (qq k' u') ev := fun X h => isHighestWeightFunctional_eval X h.1
  obtain ⟨A, b, c, d⟩ := frob _ hE (isHighestWeightFunctional_of_eq_off_pair _ ij (p' := pp k u) (q' := qq k u) (g.lam _ ij r x nil)
    (by convert w using 1 <;> simp only [pp, qq, a1, a2, a3, a4, rh] <;> ring)
    (fun a h h' => by simp [pp, qq, o a h h']) (by simp only [pp, a1, a2, a3, a4]; ring)
    (by simp only [qq, a1, a2, a3, a4]; ring))
  refine ⟨A, ⟨c, d⟩, fun f N h h' => ?_⟩
  obtain ⟨z, z1, z2, z3⟩ := (slL ne).exists_weight_vector_hasSum (eL_mem_UU fun _ => Eq.symm) (eL_mem_UU fun _ => id) r N h' ((hasTorusWeight_eval_coefficient f).u i j)
    (by rw [(hasTorusWeight_eval_coefficient f).h, hr]) h
  obtain ⟨v, rfl⟩ := lift hE ij (fun a h h' => (o a h h').1) (by omega) z1 (by rw [z2, a1, a2, ← hr, neg_sub]) u'
  refine ⟨v, Subtype.ext (principalSeries_ext_maximalCompact (A v).2 f.2 fun y => ?_)⟩
  rw [b, ← cs_ev (gk _) f]
  refine (Lam_sum _ r x nil _).unique ?_
  simpa only [eLn_cs, evalFunctional_apply, cs_ap, LinearMap.comp_apply] using z3 (evS y)
theorem opD (hr : (k i : ℂ) - k j = r) (o : ∀ a, a ≠ i → a ≠ j → k a = k' a ∧ u a = u' a) (c : ℕ)
    (a1 : k' i = k i + c) (a2 : k' j = k j - c) (a3 : u' i = u i + c / 2) (a4 : u' j = u j - c / 2)
    (ex : u j - u i - r / 2 = c) : ∃ D : PrincipalSeriesSubmodule₂ (ch k u) →ₗ[ℂ] PrincipalSeriesSubmodule₂ (ch k' u'), IsHom (gk _) (gk _) D ∧ Function.Surjective D ∧
      ∀ f, D f = 0 → (eL j i ^ c) (cs (gk _) ev f) = 0 := by
  have ne : i ≠ j := by grind
  have rh := rho_eq_rho_add_one ij
  have w := hwD (two (gk (ch k u)) ne) (IsHighestWeightFunctional.hw _ ij isHighestWeightFunctional_eval) c
    (by simp only [pp, rh]; linear_combination (2⁻¹ : ℂ) * hr - ex)
  have g : Gd (gk (ch k u)) i j (pp k u) (qq k u) ev := fun X h => isHighestWeightFunctional_eval X h.1
  obtain ⟨D, b, d1, d2⟩ := frob _ hE (isHighestWeightFunctional_of_eq_off_pair _ ij (p' := pp k' u') (q' := qq k' u') (g.en _ ij (.inr ⟨rfl, rfl⟩) c)
    (by convert w using 1 <;> simp only [pp, qq, a1, a2, a3, a4] <;> push_cast <;> ring)
    (fun a h h' => by simp [pp, qq, o a h h']) (by simp only [pp, a1, a2, a3, a4]; push_cast; ring)
    (by simp only [qq, a1, a2, a3, a4]; push_cast; ring))
  refine ⟨D, ⟨d1, d2⟩, fun f => ?_, fun f h => ?_⟩
  · obtain ⟨N, hN⟩ := exists_leftRootOperator_pow_coeff_eq_zero (gk _) ne.symm ev f
    obtain ⟨z, z1, z2, z3⟩ := (slL ne).exists_weight_vector_pow_raising_eq (eL_mem_UU fun _ => Eq.symm) (eL_mem_UU fun _ => id) r c N ((hasTorusWeight_eval_coefficient f).u i j)
      (by rw [(hasTorusWeight_eval_coefficient f).h, a1, a2, ← hr]; push_cast; module) hN
    obtain ⟨v, rfl⟩ := lift hE ij (fun a h h' => (o a h h').1.symm) (by omega) z1 (by rw [z2, hr]) u
    refine ⟨v, Subtype.ext (principalSeries_ext_maximalCompact (D v).2 f.2 fun y => ?_)⟩
    rw [b, ← cs_ev (gk _) f, ← z3, eLn_cs]
  · rw [eLn_cs]; ext y; rw [← b, h]; rfl
omit ij hE in
theorem swp {α} (k : Fin n → α) (a) (h : a ≠ i) (h' : a ≠ j) : k a = k (Equiv.swap i j a) := by
  rw [Equiv.swap_apply_of_ne_of_ne h h']
def sh (i j : Fin n) {α} [AddCommGroup α] (k : Fin n → α) (c : α) : Fin n → α := k + Pi.single i c - Pi.single j c
theorem step (hr : (k i : ℂ) - k j = r) (hu : (u i).re ≤ (u j).re) (h : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch k u)) M) :
    Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j))) M ∨ ∃ c : ℕ, 0 < c ∧ u j - u i - r / 2 = c ∧
      Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch (sh i j k c) (sh i j u (c / 2)))) M := by
  have ne : i ≠ j := by grind
  by_cases hx : ∀ N : ℕ, u j - u i + r / 2 + N ≠ 0
  swap
  · push Not at hx
    obtain ⟨N, hN⟩ := hx
    have := congrArg re hN
    simp at this
    have r0 : (r : ℝ) = 0 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have N0 : (N : ℝ) = 0 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain rfl : r = 0 := by exact_mod_cast r0
    obtain rfl : N = 0 := by exact_mod_cast N0
    have e1 : k i = k j := by exact_mod_cast (by simpa [sub_eq_zero] using hr : (k i : ℂ) = k j)
    have e2 : u j = u i := by simpa [sub_eq_zero] using hN
    left
    rwa [funext (Equiv.apply_swap_eq_self e1) (f := k ∘ _), funext (Equiv.apply_swap_eq_self e2.symm) (f := u ∘ _)]
  obtain ⟨T, t, f, hf, e⟩ := h
  obtain ⟨A, a, b⟩ := opA hE ij (k' := k ∘ Equiv.swap i j) (u' := u ∘ Equiv.swap i j) hr
    (fun a h h' => ⟨swp k a h h', swp u a h h'⟩) (by simp) (by simp) (by simp) (by simp) rfl hx
  by_cases z : ∃ v, T (A v).1 ≠ 0
  · exact .inl (maps_hom _ _ a t z.choose_spec)
  push Not at z
  by_cases s : ∃ s : ℕ, u j - u i + r / 2 = r + 1 + s
  · obtain ⟨s, hs⟩ := s
    have ex : u j - u i - r / 2 = (s + 1 : ℕ) := by push_cast; linear_combination hs
    obtain ⟨D, d1, d2, d3⟩ := opD hE ij (k' := sh i j k (s + 1 : ℕ)) (u' := sh i j u ((s + 1 : ℕ) / 2)) hr
      (fun a h h' => by simp [sh, h, h']) (s + 1) (by simp [sh, ne]) (by simp [sh, ne.symm]) (by simp [sh, ne])
      (by simp [sh, ne.symm]) ex
    refine .inr ⟨s + 1, by omega, ex, maps_quot _ _ d1 d2 t hf e fun v hv => ?_⟩
    obtain ⟨w, rfl⟩ := b v _ (d3 v hv) fun m hm => cc_ne hx r m fun s' h' e' => by
      have : (s : ℂ) = s' := by linear_combination e' - hs
      have : s = s' := by exact_mod_cast this
      omega
    exact z w
  · obtain ⟨N, hN⟩ := exists_leftRootOperator_pow_coeff_eq_zero (gk _) ne.symm ev ⟨f, hf⟩
    obtain ⟨w, hw⟩ := b _ _ hN fun m _ => cc_ne hx r m fun s' _ e' => s ⟨s', e'⟩
    exact absurd (hw ▸ z w :) e
end LocalHarmonicAnalysis.Lr.E
end
end
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.E
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {M M' : Submodule ℂ (Fn n)} {i j : Fin n} {k k' : Fin n → ℤ} {u : Fin n → ℂ}
theorem maps_principalSeries_conj (e : ∀ a, k' a = -k a) (hV : ∀ f ∈ M, f ∘ cjG ∈ M') (h : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch k u)) M) :
    Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch k' u)) M' :=
  maps_aut cjG conjGL_conjGL₃ (fun _ => conjGL_mem_unitaryMaximalCompact) exists_conjGL_expG_eq cjG (Function.RightInverse.surjective conjGL_conjGL₃) (fun _ => rfl) hV
    (fun _ hf => mem_prin_congr (fun i x hx => by simp [ch, chC_conj _ _ hx, e]) (comp_cjG_mem_prin hf))
    (fun _ hf => mem_prin_congr (fun i x hx => by simp [ch, chC_conj _ _ hx, e]) (comp_cjG_mem_prin hf)) h
theorem step' (hE : Ext ℂ) (ij : i.val + 1 = j.val) (hu : (u i).re ≤ (u j).re) (h : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch k u)) M) :
    Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j))) M ∨ ∃ c : ℕ, 0 < c ∧ ∃ ε : ℤ,
      (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * (k i - k j) ∧ u j - u i - ε * (k i - k j) / 2 = c ∧
      Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch (sh i j k (ε * c)) (sh i j u (c / 2)))) M := by
  rcases le_total (k j) (k i) with l | l
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l)
    have hr' : (k i : ℂ) - k j = r := by exact_mod_cast hr
    refine (step hE ij hr' hu h).imp id fun ⟨c, a, b, d⟩ => ⟨c, a, 1, .inl rfl, by omega, by simpa [hr'] using b, ?_⟩
    rwa [one_mul]
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l)
    have hr' : ((-k) i : ℂ) - (-k) j = r := by
      have : (k j : ℂ) - k i = r := by exact_mod_cast hr
      simp [← this]; ring
    have back : ∀ f ∈ M.map (LinearMap.funLeft ℂ ℂ cjG), f ∘ cjG ∈ M := by
      rintro _ ⟨f, hf, rfl⟩
      rwa [show (LinearMap.funLeft ℂ ℂ cjG f) ∘ cjG = f from funext fun g => congrArg f (conjGL_conjGL₃ g)]
    refine (step hE ij hr' hu (maps_principalSeries_conj (M' := M.map (LinearMap.funLeft ℂ ℂ cjG)) (fun _ => rfl)
      (fun f hf => ⟨f, hf, rfl⟩) h)).imp (maps_principalSeries_conj (by simp) back)
      fun ⟨c, a, b, d⟩ => ⟨c, a, -1, .inr rfl, by omega, ?_, maps_principalSeries_conj (fun a => ?_) back d⟩
    · rw [← b, ← hr']; simp; ring
    · simp only [sh, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]; split_ifs <;> ring
theorem sum_swap (ij : i.val + 1 = j.val) (g : Fin n → ℝ) :
    ∑ a : Fin n, (a : ℝ) * g (Equiv.swap i j a) = ∑ a : Fin n, (a : ℝ) * g a + (g i - g j) := by
  have : ∑ a : Fin n, ((a : ℝ) * g (Equiv.swap i j a) - a * g a) = _ :=
    Finset.sum_eq_add i j (by grind) (fun c _ e => by simp [Equiv.swap_apply_of_ne_of_ne e.1 e.2]) (by simp) (by simp)
  have e : (j : ℝ) = i + 1 := by exact_mod_cast ij.symm
  rw [Finset.sum_sub_distrib, e] at this
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  linear_combination this
end LocalHarmonicAnalysis.Lr.E
namespace LocalHarmonicAnalysis.Lr
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification E
theorem swap_complex_of_ext (hE : Ext ℂ) : AdjacentCharacterExchangeComplex := fun n M k u i j ij e h => by
  refine (step' hE ij e.le h).resolve_right fun ⟨c, a, ε, _, b, d, _⟩ => ?_
  have d' : u j - u i - ((ε * (k i - k j) : ℤ) : ℝ) / 2 = c := by push_cast; exact d
  have := congrArg re d'
  simp only [sub_re, e, div_ofNat_re, ofReal_re, natCast_re] at this
  have b' : (0 : ℝ) ≤ (ε * (k i - k j) : ℤ) := by exact_mod_cast b
  have a' : (0 : ℝ) < c := by exact_mod_cast a
  linarith
theorem exC (hE : Ext ℂ) : ComplexExistenceStatement := fun n M k u h => by
  let p : Fin n → ℂ := fun a => u a + k a / 2
  let q : Fin n → ℂ := fun a => u a - k a / 2
  let S : Set (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := {s | ∃ (k' : Fin n → ℤ) (u' : Fin n → ℂ),
    (∀ a, u' a + k' a / 2 = p (s.1 a)) ∧ (∀ a, u' a - k' a / 2 = q (s.2 a)) ∧ Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch k' u')) M}
  obtain ⟨⟨σ, τ⟩, ⟨k', u', a, b, m⟩, mn⟩ := Set.exists_min_image S
    (fun s => ∑ a : Fin n, (a : ℝ) * (p (s.1 a)).re + ∑ a : Fin n, (a : ℝ) * (q (s.2 a)).re) S.toFinite
    ⟨(1, 1), k, u, fun _ => rfl, fun _ => rfl, h⟩
  dsimp only at a b
  have key : ∀ i j : Fin n, i.val + 1 = j.val → (u' j).re ≤ (u' i).re := fun i j ij => not_lt.1 fun l => by
    have ne : i ≠ j := by grind
    have s1 := sum_swap ij fun a => (p (σ a)).re
    have s2 := sum_swap ij fun a => (q (τ a)).re
    have t : ∀ (g : Fin n → ℂ) (g' : Fin n → ℂ), g i = g' j → g j = g' i → (∀ c, c ≠ i → c ≠ j → g c = g' c) →
        ∀ c, g c = g' (Equiv.swap i j c) := fun g g' x y z c => by
      rw [Equiv.swap_apply_def]; split_ifs with h h'
      · rw [h, x]
      · rw [h', y]
      · exact z c h h'
    rcases step' hE ij l.le m with m' | ⟨c, c0, ε, rfl | rfl, -, e, m'⟩
    · have := mn (σ * Equiv.swap i j, τ * Equiv.swap i j) ⟨_, _, fun c => a _, fun c => b _, m'⟩
      simp only [Equiv.Perm.mul_apply, s1, s2] at this
      simp only [← a, ← b, add_re, sub_re] at this
      linarith
    · have := mn (σ * Equiv.swap i j, τ) ⟨_, _, t _ (fun c => p (σ c)) ?_ ?_ fun c x y => ?_, fun c => ?_, m'⟩
      · simp only [Equiv.Perm.mul_apply, s1] at this
        have x : p (σ j) - p (σ i) = c := by rw [← a, ← a, ← e]; push_cast; ring
        have x := congrArg re x
        have : (0 : ℝ) < c := by exact_mod_cast c0
        simp only [sub_re, natCast_re] at x
        linarith
      · simp [← a, sh, ne]; simp at e; linear_combination -e
      · simp [← a, sh, ne.symm]; simp at e; linear_combination e
      · simp [← a, sh, x, y]
      · simp only [← b, sh, Pi.add_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> push_cast <;> ring
    · have := mn (σ, τ * Equiv.swap i j) ⟨_, _, fun c => ?_, t _ (fun c => q (τ c)) ?_ ?_ fun c x y => ?_, m'⟩
      · simp only [Equiv.Perm.mul_apply, s2] at this
        have x : q (τ j) - q (τ i) = c := by rw [← b, ← b, ← e]; push_cast; ring
        have x := congrArg re x
        have : (0 : ℝ) < c := by exact_mod_cast c0
        simp only [sub_re, natCast_re] at x
        linarith
      · simp only [← a, sh, Pi.add_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> push_cast <;> ring
      · simp [← b, sh, ne]; simp at e; linear_combination -e
      · simp [← b, sh, ne.symm]; simp at e; linear_combination e
      · simp [← b, sh, x, y]
  refine ⟨_, fun a => (k' a, u' a), ?_, rfl, by rw [span_principalSeriesKFinite]; exact m⟩
  rcases n with _ | n
  · exact fun a => a.elim0
  · exact Fin.antitone_iff_succ_le.2 fun i => key _ _ (by simp)
end LocalHarmonicAnalysis.Lr
end
end
