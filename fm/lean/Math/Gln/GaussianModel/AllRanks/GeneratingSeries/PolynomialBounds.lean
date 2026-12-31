import Gln.GaussianModel.AllRanks.GeneratingSeries.LatticeShortAtoms
import Gln.GaussianModel.AllRanks.GeneratingSeries.Leibniz

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset Matrix
open Zero (HasSharp Mat value)
open scoped SchwartzMap

variable {n k : ℕ} [HasField n] {P ι κ : Type} [Setting n P] {R T : ι → ℝ} {M : ι → ℕ} [∀ i, NeZero (M i)] {U : ∀ i, Chart n (.sym (M i))} {θ : ι → Test (Fin n) ℝ} {s : Bool}
  {D : ι → P → ℂ}

theorem Uniformly.evenly (h : Uniformly θ) : Evenly R θ := ⟨_, .const 1, by simpa using! h⟩

theorem Evenly.bounded (h : Evenly R θ) (l) : Bounded R fun i => (θ i).seminorm l :=
  let ⟨_, b, u⟩ := h
  (u l).elim fun A => ((Bounded.const A).mul b).of_nonneg fun _ => Test.seminorm_nonneg _ _

theorem Uniformly.fnOf (h : Uniformly θ) (hM : Bounded R fun i => (M i : ℝ)) (lev : ∀ i, (θ i).level ∣ M i) (s) : Evenly R fun i => fnOf s (θ i) := by
  cases s
  · exact h.evenly
  refine ⟨_, hM.pow n, fun r => ?_⟩
  obtain ⟨l, C, p, le⟩ := Test.seminorm_transform_le (Fin n) ℂ r
  obtain ⟨A, a⟩ := h l
  refine ⟨C * A, fun i => (Test.seminorm_map_le _ _ r).trans ?_⟩
  have b : (Test.toComplex (θ i)).seminorm l ≤ A := (Test.seminorm_map_le _ _ l).trans (by simpa using a i)
  have c : ((Test.toComplex (θ i)).level : ℝ) ≤ M i := Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos _) ((Test.level_map_dvd _ _).trans (lev i)))
  have := (Test.toComplex (θ i)).seminorm_nonneg l
  rw [Complex.reCLM_norm, one_mul, mul_assoc, mul_comm A]
  exact (le (Test.toComplex (θ i))).trans (by rw [Fintype.card_fin]; gcongr)

theorem seminorm_fnOf (φ : Test (Fin n) ℝ) (l) : ∀ s, (fnOf s (fnOf s φ)).seminorm l ≤ φ.seminorm l
  | false => le_rfl
  | true => by
    rw [show fnOf true (fnOf true φ) = (2⁻¹ : ℝ) • (φ + φ.reflect) by ext; simp [fnOf, Test.mirror_mirror]; ring]
    grw [Test.seminorm_smul, Test.seminorm_add_le, Test.seminorm_reflect_le]
    norm_num; linarith

theorem half_fnOf {M : ℕ} [NeZero M] {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) (χ : AtomicBall n (.sym M) → ℝ) :
    ∀ s, halfAt (P := P) χ (fnOf s (fnOf s φ)) = halfAt χ φ
  | false => rfl
  | true => funext fun _ => congrArg Complex.ofReal (half_mirror_mirror l χ _)

theorem negligibleOn_ofReal {S : ι → Set P} {u : ι → P → ℝ} (h : NegligibleOn R S u) : NegligibleOn R S fun i p => (u i p : ℂ) := by simpa [NegligibleOn] using h

theorem negligible_on_patch (d : BoundedSupported R (fun i => timeOf P (U i)) D) {u : ι → P → ℝ} (t : BoundedTame R u)
    (h : NegligibleOn R (fun i => {p | chain p ∈ (U i).patch}) u) : Negligible R fun i => cls (D i) * cls (u i) := by
  simpa using negligible_cls_mul_cls d.tame t.ofReal ⟨_, .zero, fun i p m => by simp [(d.supported i).eq_zero ((U i).E_of_notMem m _)]⟩ (negligibleOn_ofReal h)

section

variable (P) (h : Chart.IsBounded R U) (j : ι → ℤ) (lev : ∀ i, (θ i).level ∣ M i)
include h lev

theorem bounded_half (b : ∀ l, Bounded R fun i => (θ i).seminorm l) : BoundedTame R fun i (p : P) => half (cutOf (U i) (j i) 0) (θ i) (chain p) :=
  (basic_cut (a := fun _ => 0) h j (.const _)).bounded_half P (fun i => fits_sym (lev i)) b

theorem bounded_aCls (b : ∀ l, Bounded R fun i => (θ i).seminorm l) : Bounded R fun i => aCls P (U i) (j i) 0 (θ i) := (bounded_half P h j lev b).ofReal.cls

theorem bounded_step (b : ∀ l, Bounded R fun i => (θ i).seminorm l) : BoundedSupported R (fun i => timeOf P (U i)) fun i => weightedExceptionalDivisor (U i) (j i) (·.mass (θ i)) := by
  obtain ⟨C, l, A, le⟩ := exists_mass_le n
  refine ⟨?_, _, ((((Bounded.const 2).mul h.height).max h.size).big.pow C).mul ((Bounded.const A).mul (b l)), fun i => norm_eAt_le _ _ (le _ _)⟩
  simp only [← halfAt_step]
  exact ((exceptional_stepOf (a := fun _ => 0) h j (.const _)).basic.bounded_half P (fun i => fits_sym (lev i)) b).ofReal

variable (clean : ∀ i, (U i).datum.Clean) (hT : Bounded T R) (two : ∀ i, 2 ≤ T i)
include clean hT two

theorem near_half (u : Evenly R θ) (b : ∀ l, Bounded R fun i => (fnOf s (θ i)).seminorm l) (near : ∀ i, Near (U i) (8 * T i) (θ i) s)
    (d : BoundedSupported R (fun i => timeOf P (U i)) D) {v : ι → P → ℝ} (t : BoundedTame R v)
    (e : ∀ i p, chain p ∈ (U i).patch → v i p = hodgeAt (.sym (M i)) s ((θ i).slice 0) (clamp (U i) (j i)) (chain p)) :
    Negligible R fun i => cls (D i) * (aCls P (U i) (j i) 0 (fnOf s (θ i)) - cls (v i)) := by
  obtain ⟨_, c, u⟩ := u
  have a := bounded_half P h j (fun i => level_fnOf (lev i) s) b
  have q (i) : aCls P (U i) (j i) 0 (fnOf s (θ i)) - cls (v i) = _ := congr($(cls_ofReal _) - _).trans (cls_sub (a.tame i) (t.tame i)).symm
  have cut {i} {p : P} (m : chain p ∈ (U i).patch) (φ) := Complex.ofReal_injective (halfAt_cut m small_zero (j i) φ)
  simp only [q]
  cases s
  · refine negligible_on_patch d (a.sub t) (((h.fades_half P clean two (fun i => adapted_clamp _ (j i)) lev near).negligibleOn .self hT two c u).imp
      fun ε => .imp_right fun l i p m => ?_)
    simpa only [cut m, e i p m] using! l i p m
  · have g := boundedTame_G (P := P) ((((bounded_of_sym h.size).pow _).mul (b _)).of_nonneg (fun _ => Test.gauge_nonneg _ _)
      fun i => Test.gauge_le (level_fnOf (lev i) true) (NeZero.ne _) le_rfl)
    refine (negligible_on_patch d ((a.sub t).sub g) (((h.fades_dual P clean two (fun i => adapted_clamp _ (j i)) lev near).negligibleOn .self hT two c u).imp
      fun ε => .imp_right fun l i p m => le_of_eq_of_le ?_ (l i p m))).congr fun i => by rw [cls_sub ((a.sub t).tame i) (g.tame i), cls_G, sub_zero]
    simp only [cut m, e i p m, hodgeAt, ite_true, fnOf, cond]
    rw [← norm_neg]; congr 1; ring

theorem near_step (u : Evenly R θ) (near : ∀ i, Near (U i) (8 * T i) (θ i) s) :
    NegligibleSize R fun i (p : P) => weightedExceptionalDivisor (U i) (j i) (·.mass (fnOf s (θ i))) p - weightedExceptionalDivisor (U i) (j i) (hodgeMass s ((θ i).slice 0)) p := by
  obtain ⟨_, c, u⟩ := u
  have pos (i) := two_pos.trans_le (two i)
  have m (i) : Near (U i) (2 * T i) (θ i) s := (near i).mono (by linarith [pos i])
  simp only [weightedExceptionalDivisor, ← Complex.ofReal_sub]
  refine (negligibleOn_ofReal (S := fun _ => .univ) (HasRapidDecayBound.negligibleOn ?_ .self hT two c u)).imp fun _ => .imp_right fun l i p => l i p trivial
  cases s
  exacts [h.fades_weightedDivisor_sub_zeroMass P (smooth_rise h j) clean pos lev m, h.fades_weightedDivisor_sub_dualMass P (smooth_rise h j) clean pos lev m]

variable (u : Uniformly θ) (far : ∀ i, Far (U i) (8 * T i) (θ i) s)
include u far

theorem far_half (d : BoundedSupported R (fun i => timeOf P (U i)) D) : Negligible R fun i => cls (D i) * aCls P (U i) (j i) 0 (θ i) := by
  refine (near_half P h j (fun i => level_fnOf (lev i) s) clean hT two (u.fnOf (bounded_of_sym h.size) lev s) (fun l => (u.bounded l).of_nonneg
    (fun _ => Test.seminorm_nonneg _ _) fun i => seminorm_fnOf _ l s) (fun i => (far i).near.1) d .zero fun i p _ => ?_).congr fun i => by rw [aCls, half_fnOf (lev i), cls_zero, sub_zero, aCls]
  simp [(far i).near.2, hodgeAt, hodge', hodge_eq_zero]

theorem far_step : Negligible R fun i => cls (weightedExceptionalDivisor (P := P) (U i) (j i) (·.mass (θ i))) := by
  refine (bounded_step P h j lev u.bounded).tame.negligible_cls ?_
  convert near_step P h j (fun i => level_fnOf (lev i) s) clean hT two (u.fnOf (bounded_of_sym h.size) lev s) fun i => (far i).near.1 using 1
  ext i p
  rw [← halfAt_step, ← halfAt_step, half_fnOf (lev i), (far i).near.2]
  simp [weightedExceptionalDivisor, hodgeMass, AtomicBall.dualMass, AtomicBall.zeroMass, BallForms.m, Real.fourier_eq]

end

theorem negligible_value (h : Chart.IsBounded R U) {w : ι → Jet 2 (Mat n)} (b : Bounded R w)
    (small : ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, ∀ x ∈ (U i).box, ‖w i (of.symm x.g)‖ ≤ ε i) (d : BoundedSupported R (fun i => timeOf P (U i)) D) :
    Negligible R fun i => cls (value (U i) (w i) * D i) := by
  obtain ⟨ε, neg, le⟩ := small
  obtain ⟨A, a, l⟩ := d.tame.size
  refine (Zero.bounded_value h b d).tame.negligible_cls ⟨_, neg.mul_bounded a, fun i p => ?_⟩
  obtain ⟨x, m, e⟩ := (U i).exists_g (chain p)
  exact (norm_mul_le_of_le (by rw [value, e]; exact le i x m) (l i p)).trans (mul_assoc ..).ge

variable [NeZero n]

section

variable (P) (h : Chart.IsBounded R U) (j : ι → ℤ) {φ : ι → Fin k → Test (Fin n) ℝ}
include h

theorem bounded_powers (k) : Bounded R fun i => powers k P (U i) (j i) := .sum fun _ _ => .prod fun _ _ => (bounded_xFun h _).cls

theorem negligible_stepPoly2_mul (lev : ∀ i a, (φ i a).level ∣ M i) (u : ∀ a, Uniformly (φ · a)) {c : ι → Class P}
    (neg : ∀ {D : ι → P → ℂ}, BoundedSupported R (fun i => timeOf P (U i)) D → Negligible R fun i => cls (D i) * c i) :
    Negligible R fun i => singleStepPoly P (U i) (j i) 0 (φ i) * c i := by
  simp only [singleStepPoly_zero, sum_mul, mul_right_comm _ _ (c _)]
  exact .sum fun a _ => (neg (bounded_step P h j (lev · a) (u a).bounded)).mul_bounded (.prod fun a _ => bounded_aCls P h _ (lev · a) (u a).bounded)

end

def Fine (K : ι → Kind P k) : Prop := (∃ j : ι → ℤ, K = fun i => weightedDivisorKind k P (j i)) ∨ ∃ C D t j, K = fun _ => restricted k C (D := D) t j

def Kind.S {N : Window} (K : Kind P k) (U : Chart n N) (w : Jet 2 (Mat n)) : Class P := cls (value U w * K.D U) * K.X U

namespace Fine

variable {K : ι → Kind P k} {φ : ι → Fin (k + 1) → Test (Fin n) ℝ} {w : ι → Jet 2 (Mat n)}

theorem comp (f : Fine K) (e : κ → ι) : Fine fun i => K (e i) := by
  rcases f with ⟨j, rfl⟩ | ⟨C, D, t, j, rfl⟩; exacts [.inl ⟨_, rfl⟩, .inr ⟨C, D, t, j, rfl⟩]

variable (f : Fine K) (h : Chart.IsBounded R U)
include f h

theorem supported : BoundedSupported R (fun i => timeOf P (U i)) fun i => (K i).D (U i) := by
  rcases f with ⟨j, rfl⟩ | ⟨C, D, t, j, rfl⟩
  exacts [bounded_jump h j, ⟨(((h.tame_time P).mul (.const _)).clip t.bounded).ofReal, _, .const (C : ℝ), fun _ => norm_truncateDivisorAt_le _ C D⟩]

theorem bounded_X : Bounded R fun i => (K i).X (U i) := by
  rcases f with ⟨j, rfl⟩ | ⟨C, D, t, j, rfl⟩; exacts [bounded_powers P h j _, (bounded_xFun h _).cls.pow _]

theorem bounded_S (b : Bounded R w) : Bounded R fun i => (K i).S (U i) (w i) := (Zero.bounded_value h b (f.supported h)).tame.cls.mul (f.bounded_X h)

theorem negligible_S (b : Bounded R w) (small : ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, ∀ x ∈ (U i).box, ‖w i (of.symm x.g)‖ ≤ ε i) :
    Negligible R fun i => (K i).S (U i) (w i) := (negligible_value h b small (f.supported h)).mul_bounded (f.bounded_X h)

variable (lev : ∀ i a, (φ i a).level ∣ M i) (u : ∀ a, Uniformly (φ · a))
include lev u

theorem bounded_poly : Bounded R fun i => (K i).poly (U i) 0 (φ i) := by
  rcases f with ⟨j, rfl⟩ | ⟨C, D, t, j, e⟩
  · simp only [weightedDivisorKind, singleStepPoly_zero]
    exact .sum fun a _ => (bounded_step P h j (lev · a) (u a).bounded).tame.cls.mul (.prod fun a _ => bounded_aCls P h _ (lev · a) (u a).bounded)
  · have := supported (.inr ⟨C, D, t, j, e⟩) h
    subst e
    exact this.tame.cls.mul (.prod fun a _ => bounded_aCls P h _ (lev · a) (u a).bounded)

theorem negligible_poly (clean : ∀ i, (U i).datum.Clean) (hT : Bounded T R) (two : ∀ i, 2 ≤ T i) {a} (far : ∀ i, Far (U i) (8 * T i) (φ i a) s) :
    Negligible R fun i => (K i).poly (U i) 0 (φ i) := by
  have one {D : ι → P → ℂ} (d : BoundedSupported R (fun i => timeOf P (U i)) D) {t : Finset _} (m : a ∈ t) (j : ι → Fin (k + 1) → ℤ) :
      Negligible R fun i => cls (D i) * ∏ a ∈ t, aCls P (U i) (j i a) 0 (φ i a) := by
    simp only [← mul_prod_erase t _ m, ← mul_assoc]
    exact (far_half P h _ (lev · a) clean hT two (u a) far d).mul_bounded (.prod fun a _ => bounded_aCls P h _ (lev · a) (u a).bounded)
  have d := f.supported h
  rcases f with ⟨j, rfl⟩ | ⟨C, D, t, j, rfl⟩
  · simp only [weightedDivisorKind, singleStepPoly_zero]
    refine .sum fun c _ => ?_
    rcases eq_or_ne a c with rfl | ne
    · exact (far_step P h j (lev · a) clean hT two (u a) far).mul_bounded (.prod fun a _ => bounded_aCls P h _ (lev · a) (u a).bounded)
    · exact one (bounded_step P h j (lev · c) (u c).bounded) (mem_erase_of_ne_of_mem ne (mem_univ a)) _
  · exact one d (mem_univ a) _

end Fine

end Grand.Series
