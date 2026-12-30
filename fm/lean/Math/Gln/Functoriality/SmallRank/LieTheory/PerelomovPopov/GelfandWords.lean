import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.List.Iterate
import Mathlib.GroupTheory.Perm.Cycle.Type
import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GeneratingIdentity
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.LeviCentre
section
open Equiv Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.GelfandWords
variable {N : ℕ} {R : Type*} [Ring R]
def W (E : Matrix (Fin N) (Fin N) R) {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (l : List (Fin k)) : R :=
  ∑ a : Fin k → Fin N, (l.map fun x => (E ^ n x) (a x) (a (σ x))).prod
def Rel (E : Matrix (Fin N) (Fin N) R) : Prop := ∀ a b c d, E a b * E c d - E c d * E a b =
  (if b = c then E a d else 0) - (if d = a then E c b else 0)
def Ch {k : ℕ} (σ : Perm (Fin k)) : Fin k → List (Fin k) → Fin k → Prop
  | x, [], e => σ x = e
  | x, z :: zs, e => σ x = z ∧ Ch σ z zs e
theorem sum_eq_nsmul_sum_of_update {M : Type*} [AddCommMonoid M] {k : ℕ} (y : Fin k) (F G : (Fin k → Fin N) → M)
    (h : ∀ a, G a = ∑ c, F (Function.update a y c)) : ∑ a, G a = N • ∑ a, F a := by
  let φ : Perm ((Fin k → Fin N) × Fin N) :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 y p.2, p.1 y)) (by intro p; simp)
  have h1 : ∑ p, F (φ p).1 = ∑ p : (Fin k → Fin N) × Fin N, F p.1 := Equiv.sum_comp φ (fun p => F p.1)
  have h2 : ∑ a, G a = ∑ p, F (φ p).1 := by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun a _ => h a
  rw [h2, h1, Fintype.sum_prod_type, Finset.smul_sum]
  simp
theorem W_congr (E : Matrix (Fin N) (Fin N) R) {k : ℕ} {σ σ' : Perm (Fin k)} {n n' : Fin k → ℕ} {l : List (Fin k)}
    (h : ∀ x ∈ l, σ' x = σ x ∧ n' x = n x) : W E σ' n' l = W E σ n l := by
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine List.map_congr_left fun x hx => ?_
  rw [(h x hx).1, (h x hx).2]
theorem prod_map_pow_update (E : Matrix (Fin N) (Fin N) R) {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (t : List (Fin k))
    (a : Fin k → Fin N) (z : Fin k) (c : Fin N) (h : ∀ x ∈ t, x ≠ z ∧ σ x ≠ z) :
    (t.map fun x => (E ^ n x) (Function.update a z c x) (Function.update a z c (σ x))).prod =
      (t.map fun x => (E ^ n x) (a x) (a (σ x))).prod := by
  congr 1
  refine List.map_congr_left fun x hx => ?_
  rw [Function.update_of_ne (h x hx).1, Function.update_of_ne (h x hx).2]
theorem contract (E : Matrix (Fin N) (Fin N) R) {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (h z : Fin k)
    (t : List (Fin k)) (hz : σ h = z) (hne : h ≠ z) (ht : ∀ x ∈ t, x ≠ h ∧ x ≠ z) :
    W E (σ * swap h z) (Function.update (Function.update n h (n h + n z)) z 0) (h :: t) =
      N • W E σ n (h :: z :: t) := by
  have hzz : σ z ≠ z := fun e => hne (σ.injective (by rw [hz, e]))
  have hs : ∀ x ∈ t, (σ * swap h z) x = σ x ∧
      Function.update (Function.update n h (n h + n z)) z 0 x = n x := fun x hx => by
    have := ht x hx
    refine ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne this.1 this.2], ?_⟩
    rw [Function.update_of_ne this.2, Function.update_of_ne this.1]
  refine sum_eq_nsmul_sum_of_update z _ _ fun a => ?_
  have hr : ∀ x ∈ t, x ≠ z ∧ σ x ≠ z := fun x hx => ⟨(ht x hx).2, fun e =>
    (ht x hx).1 (σ.injective (by rw [e, hz]))⟩
  have e1 : (t.map fun x => (E ^ Function.update (Function.update n h (n h + n z)) z 0 x) (a x)
      (a ((σ * swap h z) x))).prod = (t.map fun x => (E ^ n x) (a x) (a (σ x))).prod := by
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [(hs x hx).1, (hs x hx).2]
  simp only [List.map_cons, List.prod_cons, prod_map_pow_update E σ n t a z _ hr]
  rw [e1, Function.update_of_ne hne, Function.update_self, Perm.mul_apply, swap_apply_left, pow_add,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hz, Function.update_of_ne hne, Function.update_self, Function.update_of_ne hzz, mul_assoc]
theorem head (E : Matrix (Fin N) (Fin N) R) {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (h : Fin k)
    (t : List (Fin k)) (hf : σ h = h) (ht : ∀ x ∈ t, x ≠ h) :
    trace (E ^ n h) * W E σ n t = N • W E σ n (h :: t) := by
  have hr : ∀ x ∈ t, x ≠ h ∧ σ x ≠ h := fun x hx => ⟨ht x hx, fun e =>
    ht x hx (σ.injective (by rw [e, hf]))⟩
  rw [W, Finset.mul_sum]
  refine sum_eq_nsmul_sum_of_update h _ _ fun a => ?_
  simp only [List.map_cons, List.prod_cons, prod_map_pow_update E σ n t a h _ hr, hf, Function.update_self]
  rw [trace, Finset.sum_mul]; rfl
theorem Ch_congr_of_eq {k : ℕ} {σ σ' : Perm (Fin k)} {h z e : Fin k} {zs : List (Fin k)} (hc : Ch σ z zs e)
    (h1 : σ' h = σ z) (h2 : ∀ x ∈ zs, σ' x = σ x) : Ch σ' h zs e := by
  induction zs generalizing h z with
  | nil => exact h1.trans hc
  | cons w ws ih =>
    exact ⟨h1.trans hc.1, ih hc.2 (h2 w (by simp)) fun x hx => h2 x (by simp [hx])⟩
theorem block (E : Matrix (Fin N) (Fin N) R) {k : ℕ} (rest : List (Fin k)) (zs : List (Fin k)) :
    ∀ (σ : Perm (Fin k)) (n : Fin k → ℕ) (h : Fin k), Ch σ h zs h → (h :: (zs ++ rest)).Nodup →
    trace (E ^ (n h + (zs.map n).sum)) * W E σ n rest = N ^ (zs.length + 1) • W E σ n (h :: (zs ++ rest)) := by
  induction zs with
  | nil =>
    intro σ n h hc hn
    simpa using head E σ n h rest hc (fun x hx e => (List.nodup_cons.1 hn).1 (by simpa [e] using hx))
  | cons z zs ih =>
    intro σ n h hc hn
    have hn' : (h :: z :: (zs ++ rest)).Nodup := hn
    obtain ⟨hh, hz⟩ := List.nodup_cons.1 hn'
    obtain ⟨hz1, hz2⟩ := List.nodup_cons.1 hz
    have hne : h ≠ z := fun e => hh (by simp [e])
    have hx : ∀ x ∈ zs ++ rest, x ≠ h ∧ x ≠ z := fun x hx =>
      ⟨fun e => hh (by simp only [List.mem_cons]; exact Or.inr (e ▸ hx)), fun e => hz1 (e ▸ hx)⟩
    set σ' := σ * swap h z with hσ'
    set n' := Function.update (Function.update n h (n h + n z)) z 0 with hn''
    have hs : ∀ x, x ≠ h ∧ x ≠ z → σ' x = σ x ∧ n' x = n x := fun x h3 => by
      refine ⟨by rw [hσ', Perm.mul_apply, swap_apply_of_ne_of_ne h3.1 h3.2], ?_⟩
      rw [hn'', Function.update_of_ne h3.2, Function.update_of_ne h3.1]
    have hc' : Ch σ' h zs h := Ch_congr_of_eq hc.2 (by rw [hσ', Perm.mul_apply, swap_apply_left])
      fun x hx' => (hs x (hx x (by simp [hx']))).1
    have hnod : (h :: (zs ++ rest)).Nodup := List.nodup_cons.2
      ⟨fun e => hh (by simp only [List.mem_cons]; exact Or.inr e), hz2⟩
    have i1 := ih σ' n' h hc' hnod
    have c1 := contract E σ n h z (zs ++ rest) hc.1 hne hx
    have e1 : n' h + (zs.map n').sum = n h + ((z :: zs).map n).sum := by
      have : (zs.map n') = zs.map n := List.map_congr_left fun x hx' => (hs x (hx x (by simp [hx']))).2
      rw [this, hn'', Function.update_of_ne hne, Function.update_self]
      simp [add_assoc]
    have e2 : W E σ' n' rest = W E σ n rest := W_congr E fun x hx' => hs x (hx x (by simp [hx']))
    rw [← e1, ← e2, i1, c1, List.length_cons, pow_succ (M := ℕ) N (zs.length + 1), mul_smul]
    rfl
theorem mul_swap_of_commutator_eq (A B P Q S T U V : R) (k : P * Q = Q * P + S * T - U * V) :
    A * (P * (Q * B)) = A * (Q * (P * B)) + A * (S * (T * B)) - A * (U * (V * B)) := by
  have : A * (P * (Q * B)) = A * ((P * Q) * B) := by simp only [mul_assoc]
  rw [this, k]; noncomm_ring
theorem swap11 {E : Matrix (Fin N) (Fin N) R} (hE : Rel E) {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (x y : Fin k)
    (l1 l2 : List (Fin k)) (hxy : x ≠ y) (nx : n x = 1) (ny : n y = 1) (h1 : ∀ z ∈ l1, z ≠ x ∧ z ≠ y)
    (h2 : ∀ z ∈ l2, z ≠ x ∧ z ≠ y) :
    W E σ n (l1 ++ x :: y :: l2) = W E σ n (l1 ++ y :: x :: l2) +
      W E (σ * swap x y) (Function.update n y 0) (l1 ++ x :: y :: l2) -
      W E (σ * swap x y) (Function.update n x 0) (l1 ++ x :: y :: l2) := by
  simp only [W, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : ∀ (n' : Fin k → ℕ) (l : List (Fin k)), (∀ z ∈ l, z ≠ x ∧ z ≠ y ∧ n' z = n z) →
      (l.map fun z => (E ^ n' z) (a z) (a ((σ * swap x y) z))).prod =
      (l.map fun z => (E ^ n z) (a z) (a (σ z))).prod := fun n' l hl => by
    congr 1
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨q1, q2, q3⟩ := hl z hz
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne q1 q2, q3]
  have hu : ∀ (w : Fin k) (l : List (Fin k)), (∀ z ∈ l, z ≠ x ∧ z ≠ y) → (w = x ∨ w = y) →
      ∀ z ∈ l, z ≠ x ∧ z ≠ y ∧ Function.update n w 0 z = n z := fun w l hl hw z hz => by
    refine ⟨(hl z hz).1, (hl z hz).2, Function.update_of_ne ?_ _ _⟩
    rcases hw with rfl | rfl
    · exact (hl z hz).1
    · exact (hl z hz).2
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [hp _ l1 (hu y l1 h1 (Or.inr rfl)), hp _ l2 (hu y l2 h2 (Or.inr rfl)), hp _ l1 (hu x l1 h1 (Or.inl rfl)),
    hp _ l2 (hu x l2 h2 (Or.inl rfl))]
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, Function.update_self,
    Function.update_of_ne hxy, Function.update_of_ne hxy.symm, nx, ny, pow_one, pow_zero]
  have key := hE (a x) (a (σ x)) (a y) (a (σ y))
  have k2 : E (a x) (a (σ x)) * E (a y) (a (σ y)) = E (a y) (a (σ y)) * E (a x) (a (σ x)) +
      E (a x) (a (σ y)) * (1 : Matrix (Fin N) (Fin N) R) (a y) (a (σ x)) -
      (1 : Matrix (Fin N) (Fin N) R) (a x) (a (σ y)) * E (a y) (a (σ x)) := by
    have t1 : E (a x) (a (σ y)) * (1 : Matrix (Fin N) (Fin N) R) (a y) (a (σ x)) =
        if a (σ x) = a y then E (a x) (a (σ y)) else 0 := by
      by_cases c : a (σ x) = a y
      · rw [if_pos c, c, Matrix.one_apply_eq, mul_one]
      · rw [if_neg c, Matrix.one_apply_ne (Ne.symm c), mul_zero]
    have t2 : (1 : Matrix (Fin N) (Fin N) R) (a x) (a (σ y)) * E (a y) (a (σ x)) =
        if a (σ y) = a x then E (a y) (a (σ x)) else 0 := by
      by_cases c : a (σ y) = a x
      · rw [if_pos c, c, Matrix.one_apply_eq, one_mul]
      · rw [if_neg c, Matrix.one_apply_ne (Ne.symm c), zero_mul]
    rw [t1, t2]; rw [sub_eq_iff_eq_add] at key; rw [key]; abel
  exact mul_swap_of_commutator_eq _ _ _ _ _ _ _ _ k2
theorem word_swap_of_exponent_zero (E : Matrix (Fin N) (Fin N) R) {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (x y : Fin k)
    (l1 l2 : List (Fin k)) (h0 : n x = 0 ∨ n y = 0) :
    W E σ n (l1 ++ x :: y :: l2) = W E σ n (l1 ++ y :: x :: l2) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : ∀ (i j : Fin N) (r : R), (1 : Matrix (Fin N) (Fin N) R) i j * r = r * (1 : Matrix (Fin N) (Fin N) R) i j :=
    fun i j r => by by_cases c : i = j <;> simp [c, Matrix.one_apply]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  congr 1
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rcases h0 with h | h
  · rw [h, pow_zero, hc]
  · rw [h, pow_zero, hc]
theorem newton (E : Matrix (Fin N) (Fin N) R) {k : ℕ} (hk : N < k) :
    ∑ σ : Perm (Fin k), ((Perm.sign σ : ℤˣ) : ℤ) • W E σ (fun _ => 1) (List.finRange k) = 0 := by
  simp only [W, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨p, q, hpq, ha⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simpa using hk)
  have hτ : ∀ y, a (swap p q y) = a y := fun y => by
    rw [swap_apply_def]; split_ifs with c1 c2
    · rw [c1, ha]
    · rw [c2, ha]
    · rfl
  refine Finset.sum_involution (fun σ _ => swap p q * σ) (fun σ _ => ?_) (fun σ _ _ e => ?_) (fun _ _ => Finset.mem_univ _)
    (fun σ _ => swap_mul_self_mul p q σ)
  · simp only [Perm.mul_apply, hτ, Perm.sign_mul, Perm.sign_swap hpq]
    simp
  · have h1 : swap p q = 1 := mul_right_cancel (b := σ) (by rw [e, one_mul])
    have h2 := congrArg (fun f : Perm (Fin k) => f p) h1
    simp only [swap_apply_left, Perm.one_apply] at h2
    exact hpq h2.symm
end TwistedTraceFormula.S.GelfandWords
end
end
section
open Equiv Matrix MvPolynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.GelfandWords
variable {N : ℕ}
def Eig {V : Type} [AddCommGroup V] [Module ℂ V] (E : Matrix (Fin N) (Fin N) (Module.End ℂ V)) (v : V)
    (g : Fin (N + 1) → ℂ) : Prop := ∀ k : Fin (N + 1), trace (E ^ (k : ℕ)) v = g k • v
def Pol (N : ℕ) (F : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], Matrix (Fin N) (Fin N) (Module.End ℂ V) →
    Module.End ℂ V) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (E : Matrix (Fin N) (Fin N) (Module.End ℂ V)) (v : V) (g : Fin (N + 1) → ℂ), Rel E → Eig E v g →
    F V E v = eval g P • v
abbrev Fam (N : ℕ) := ∀ (V : Type) [AddCommGroup V] [Module ℂ V], Matrix (Fin N) (Fin N) (Module.End ℂ V) →
    Module.End ℂ V
theorem Pol.congr {F G : Fam N} (h : Pol N F)
    (e : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E : Matrix (Fin N) (Fin N) (Module.End ℂ V)), Rel E →
      G V E = F V E) : Pol N G := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, fun V _ _ E v g hE hv => by rw [e V E hE]; exact hP V E v g hE hv⟩
theorem Pol.pol_smul_one (c : ℂ) : Pol N (fun V _ _ E => c • 1) :=
  ⟨C c, fun V _ _ E v g _ _ => by simp⟩
theorem Pol.add {F G : Fam N} (h : Pol N F) (h' : Pol N G) : Pol N (fun V _ _ E => F V E + G V E) := by
  obtain ⟨P, hP⟩ := h; obtain ⟨Q, hQ⟩ := h'
  exact ⟨P + Q, fun V _ _ E v g hE hv => by
    rw [LinearMap.add_apply, hP V E v g hE hv, hQ V E v g hE hv, map_add, add_smul]⟩
theorem Pol.sub {F G : Fam N} (h : Pol N F) (h' : Pol N G) : Pol N (fun V _ _ E => F V E - G V E) := by
  obtain ⟨P, hP⟩ := h; obtain ⟨Q, hQ⟩ := h'
  exact ⟨P - Q, fun V _ _ E v g hE hv => by
    rw [LinearMap.sub_apply, hP V E v g hE hv, hQ V E v g hE hv, map_sub, sub_smul]⟩
theorem Pol.mul {F G : Fam N} (h : Pol N F) (h' : Pol N G) : Pol N (fun V _ _ E => F V E * G V E) := by
  obtain ⟨P, hP⟩ := h; obtain ⟨Q, hQ⟩ := h'
  exact ⟨Q * P, fun V _ _ E v g hE hv => by
    rw [Module.End.mul_apply, hQ V E v g hE hv, map_smul, hP V E v g hE hv, smul_smul, map_mul]⟩
theorem Pol.smul (c : ℂ) {F : Fam N} (h : Pol N F) : Pol N (fun V _ _ E => c • F V E) := by
  obtain ⟨P, hP⟩ := h
  exact ⟨C c * P, fun V _ _ E v g hE hv => by
    rw [LinearMap.smul_apply, hP V E v g hE hv, smul_smul, map_mul, eval_C]⟩
theorem Pol.zsmul (z : ℤ) {F : Fam N} (h : Pol N F) : Pol N (fun V _ _ E => z • F V E) :=
  (Pol.smul (z : ℂ) h).congr fun V _ _ E _ => (Int.cast_smul_eq_zsmul ℂ z _).symm
theorem Pol.of_nsmul (m : ℕ) (hm : m ≠ 0) {F : Fam N} (h : Pol N (fun V _ _ E => m • F V E)) : Pol N F := by
  have hc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  refine (Pol.smul ((m : ℂ)⁻¹) h).congr fun V _ _ E _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ m, smul_smul, inv_mul_cancel₀ hc, one_smul]
theorem Pol.of_zsmul (z : ℤ) (hz : z ≠ 0) {F : Fam N} (h : Pol N (fun V _ _ E => z • F V E)) : Pol N F := by
  have hc : (z : ℂ) ≠ 0 := Int.cast_ne_zero.2 hz
  refine (Pol.smul ((z : ℂ)⁻¹) h).congr fun V _ _ E _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℂ z, smul_smul, inv_mul_cancel₀ hc, one_smul]
theorem Pol.zero : Pol N (fun V _ _ E => 0) := (Pol.pol_smul_one 0).congr fun V _ _ E _ => by simp
theorem Pol.sum {ι : Type} (s : Finset ι) (F : ι → Fam N) (h : ∀ i ∈ s, Pol N (F i)) :
    Pol N (fun V _ _ E => ∑ i ∈ s, F i V E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pol.zero
  | insert a s ha ih =>
    refine ((h a (by simp)).add (ih fun i hi => h i (by simp [hi]))).congr fun V _ _ E _ => ?_
    rw [Finset.sum_insert ha]
structure Ok {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (l : List (Fin k)) : Prop where
  nd : l.Nodup
  cl : ∀ x, x ∈ l ↔ σ x ∈ l
  le : ∀ x ∈ l, n x ≤ 1
theorem Ok.perm {k : ℕ} {σ : Perm (Fin k)} {n : Fin k → ℕ} {l l' : List (Fin k)} (h : Ok σ n l) (e : l.Perm l') :
    Ok σ n l' :=
  ⟨e.nodup_iff.1 h.nd, fun x => by rw [← e.mem_iff, ← e.mem_iff]; exact h.cl x, fun x hx => h.le x (e.mem_iff.2 hx)⟩
theorem deg_lt {k : ℕ} (n : Fin k → ℕ) (y : Fin k) : ∀ l : List (Fin k), l.Nodup → y ∈ l → 1 ≤ n y →
    (l.map (Function.update n y 0)).sum < (l.map n).sum := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn hy h1
    obtain ⟨hx, ht⟩ := List.nodup_cons.1 hn
    simp only [List.map_cons, List.sum_cons]
    by_cases e : x = y
    · subst e
      have : t.map (Function.update n x 0) = t.map n := List.map_congr_left fun z hz =>
        Function.update_of_ne (fun c : z = x => hx (c ▸ hz)) _ _
      rw [this, Function.update_self]; omega
    · have hyt : y ∈ t := by simpa [Ne.symm e] using hy
      have := ih ht hyt h1
      rw [Function.update_of_ne e]; omega
theorem Ok_mul_swap_update {k : ℕ} {σ : Perm (Fin k)} {n : Fin k → ℕ} {l : List (Fin k)} (h : Ok σ n l) {x y w : Fin k}
    (hx : x ∈ l) (hy : y ∈ l) : Ok (σ * swap x y) (Function.update n w 0) l := by
  refine ⟨h.nd, fun z => ?_, fun z hz => ?_⟩
  · rw [Perm.mul_apply, ← h.cl]
    by_cases c1 : z = x
    · subst c1; simp [hx, hy]
    by_cases c2 : z = y
    · subst c2; simp [hx, hy]
    rw [swap_apply_of_ne_of_ne c1 c2]
  · by_cases c : z = w
    · subst c; simp
    · rw [Function.update_of_ne c]; exact h.le z hz
def Cl (N d : ℕ) : Prop := ∀ (k : ℕ) (σ : Perm (Fin k)) (n : Fin k → ℕ) (l : List (Fin k)), Ok σ n l →
  (l.map n).sum = d → Pol N (fun V _ _ E => W E σ n l)
def Tr (N d : ℕ) : Prop := Pol N (fun V _ _ E => trace (E ^ d))
theorem reorder {d : ℕ} (hlow : ∀ d' < d, Cl N d') {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) {l l' : List (Fin k)}
    (e : l.Perm l') : ∀ p : List (Fin k), Ok σ n (p ++ l) → ((p ++ l).map n).sum = d →
    Pol N (fun V _ _ E => W E σ n (p ++ l) - W E σ n (p ++ l')) := by
  induction e with
  | nil => intro p _ _; exact Pol.zero.congr fun V _ _ E _ => by simp
  | cons x _ ih =>
    intro p h1 h2
    have := ih (p ++ [x]) (by simpa using h1) (by simpa using h2)
    simpa using this
  | swap x y t =>
    intro p h1 h2
    have hmem : ∀ z ∈ p ++ y :: x :: t, True := fun _ _ => trivial
    have hx : x ∈ p ++ y :: x :: t := by simp
    have hy : y ∈ p ++ y :: x :: t := by simp
    by_cases h0 : n y = 0 ∨ n x = 0
    · exact Pol.zero.congr fun V _ _ E _ => by rw [word_swap_of_exponent_zero E σ n y x p t h0, sub_self]
    have ny : n y = 1 := by have := h1.le y hy; omega
    have nx : n x = 1 := by have := h1.le x hx; omega
    have hd := h1.nd
    have hd' : (y :: x :: t).Nodup := (List.nodup_append.1 hd).2.1
    have hxy : y ≠ x := fun c => by simp [c] at hd'
    have hp : ∀ z ∈ p, z ≠ y ∧ z ≠ x := fun z hz => by
      have := (List.nodup_append.1 hd).2.2
      exact ⟨this z hz y (by simp), this z hz x (by simp)⟩
    have ht : ∀ z ∈ t, z ≠ y ∧ z ≠ x := fun z hz => by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hd'
      exact ⟨fun c => hd'.1.2 (c ▸ hz), fun c => hd'.2.1 (c ▸ hz)⟩
    have lo : ∀ w, w ∈ p ++ y :: x :: t → 1 ≤ n w →
        ((p ++ y :: x :: t).map (Function.update n w 0)).sum < d := fun w hw h3 =>
      h2 ▸ deg_lt n w _ hd hw h3
    have c1 := hlow _ (lo x hx (by omega)) k _ _ _ (Ok_mul_swap_update h1 hy hx) rfl
    have c2 := hlow _ (lo y hy (by omega)) k _ _ _ (Ok_mul_swap_update h1 hy hx) rfl
    refine (c1.sub c2).congr fun V _ _ E hE => ?_
    rw [swap11 hE σ n y x p t hxy ny nx hp ht]; abel
  | trans e1 e2 ih1 ih2 =>
    intro p h1 h2
    have q := e1.append_left p
    refine ((ih1 p h1 h2).add (ih2 p (h1.perm q) ((q.map n).sum_eq ▸ h2))).congr fun V _ _ E _ => ?_
    abel
theorem orbit {k : ℕ} (σ : Perm (Fin k)) (h : Fin k) : ∃ zs, Ch σ h zs h ∧ (h :: zs).Nodup ∧
    ∀ y, y ∈ h :: zs ↔ σ.SameCycle h y := by
  have hper : h ∈ Function.periodicPts σ := ⟨orderOf σ, orderOf_pos σ, by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl⟩
  have hr := Function.minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨s, hs⟩ : ∃ s, Function.minimalPeriod σ h = s + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  have hit : List.iterate σ h (s + 1) = h :: List.iterate σ (σ h) s := rfl
  have hch : ∀ (s : ℕ) (x : Fin k), Ch σ x (List.iterate σ (σ x) s) (σ^[s + 1] x) := by
    intro s
    induction s with
    | zero => intro x; rfl
    | succ s ih => intro x; exact ⟨rfl, by simpa [Function.iterate_succ_apply] using ih (σ x)⟩
  refine ⟨List.iterate σ (σ h) s, ?_, ?_, fun y => ?_⟩
  · have := hch s h
    rwa [← hs, Function.iterate_minimalPeriod] at this
  · rw [← hit, ← hs, ← List.range_map_iterate]
    exact (List.nodup_range).map_on fun a ha b hb e =>
      Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) e
  · rw [← hit, ← hs, List.mem_iterate]
    constructor
    · rintro ⟨m, _, rfl⟩
      exact ⟨m, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
    · intro hc
      obtain ⟨i, hi⟩ := hc.exists_nat_pow_eq
      refine ⟨i % Function.minimalPeriod σ h, Nat.mod_lt _ hr, ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]
end TwistedTraceFormula.S.GelfandWords
end
end
section
open Equiv Matrix MvPolynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.GelfandWords
variable {N : ℕ}
open Classical in
theorem split {k : ℕ} {σ : Perm (Fin k)} {n : Fin k → ℕ} {l : List (Fin k)} (h : Ok σ n l) {x : Fin k} (hx : x ∈ l) :
    ∃ zs rest, Ch σ x zs x ∧ (x :: (zs ++ rest)).Nodup ∧ l.Perm (x :: (zs ++ rest)) ∧ Ok σ n rest ∧
      (∀ y, y ∈ rest ↔ y ∈ l ∧ ¬ σ.SameCycle x y) := by
  obtain ⟨zs, hc, hn, hm⟩ := orbit σ x
  have hsub : ∀ y, σ.SameCycle x y → y ∈ l := fun y hy => by
    obtain ⟨i, rfl⟩ := hy.exists_nat_pow_eq
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (h.cl _).1 (ih ⟨i, by simp⟩)
  have hr : ∀ y, y ∈ l.filter (fun y => ¬ σ.SameCycle x y) ↔ y ∈ l ∧ ¬ σ.SameCycle x y := fun y => by simp
  have hnd : (x :: (zs ++ l.filter (fun y => ¬ σ.SameCycle x y))).Nodup := by
    rw [← List.cons_append]
    refine List.nodup_append.2 ⟨hn, h.nd.filter _, fun a ha b hb e => ?_⟩
    exact ((hr b).1 hb).2 (e ▸ (hm a).1 ha)
  refine ⟨zs, l.filter (fun y => ¬ σ.SameCycle x y), hc, hnd, ?_, ⟨h.nd.filter _, fun y => ?_,
    fun y hy => h.le y ((hr y).1 hy).1⟩, hr⟩
  · refine (List.perm_ext_iff_of_nodup h.nd hnd).2 fun y => ?_
    rw [← List.cons_append, List.mem_append, hm, hr]
    by_cases c : σ.SameCycle x y
    · simp [c, hsub y c]
    · simp [c]
  · rw [hr, hr, ← h.cl, Perm.sameCycle_apply_right]
theorem W_nil {V : Type} [AddCommGroup V] [Module ℂ V] (E : Matrix (Fin N) (Fin N) (Module.End ℂ V)) {k : ℕ}
    (σ : Perm (Fin k)) (n : Fin k → ℕ) : W E σ n [] = (N ^ k) • (1 : Module.End ℂ V) := by
  simp [W]
theorem Pol.W_nil' {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) : Pol N (fun V _ _ E => W E σ n []) :=
  (Pol.pol_smul_one ((N ^ k : ℕ) : ℂ)).congr fun V _ _ E _ => by
    rw [W_nil, Nat.cast_smul_eq_nsmul]
theorem cl_step {d : ℕ} (hN : N ≠ 0) (hlow : ∀ d' < d, Cl N d') (hT : ∀ r ≤ d, Tr N r) : Cl N d := by
  intro k σ n l
  induction hm : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
  intro hok hd
  rcases l with _ | ⟨x, t⟩
  · exact Pol.W_nil' σ n
  obtain ⟨zs, rest, hc, hnd, hp, hr, -⟩ := split hok (x := x) (by simp)
  have hs := (hp.map n).sum_eq
  have hl := hp.length_eq
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.length_cons,
    List.length_append] at hs hl
  have hd2 := hd
  have hm2 := hm
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hd2 hm2
  have hrest : Pol N (fun V _ _ E => W E σ n rest) := by
    by_cases c : n x + (zs.map n).sum = 0
    · exact ih rest.length (by omega) rest rfl hr (by omega)
    · exact hlow (rest.map n).sum (by omega) k σ n rest hr rfl
  have hb := (hT (n x + (zs.map n).sum) (by omega)).mul hrest
  have hw : Pol N (fun V _ _ E => W E σ n (x :: (zs ++ rest))) :=
    Pol.of_nsmul (N ^ (zs.length + 1)) (pow_ne_zero _ hN) (hb.congr fun V _ _ E _ => (block E rest zs σ n x hc hnd).symm)
  have hd' := reorder hlow σ n hp [] hok hd
  exact (hd'.add hw).congr fun V _ _ E _ => by simp
theorem tr_step {m : ℕ} (hN : N ≠ 0) (hd : N < m + 2) (hlow : ∀ d' < m + 2, Cl N d') (hT : ∀ r < m + 2, Tr N r) :
    Tr N (m + 2) := by
  classical
  set n1 : Fin (m + 2) → ℕ := fun _ => 1 with hn1
  have hok : ∀ σ : Perm (Fin (m + 2)), Ok σ n1 (List.finRange (m + 2)) := fun σ =>
    ⟨List.nodup_finRange _, fun x => by simp, fun x _ => le_rfl⟩
  have hone : ∀ l : List (Fin (m + 2)), (l.map n1).sum = l.length := fun l => by simp [hn1]
  let Full : Perm (Fin (m + 2)) → Prop := fun σ => ∀ y, σ.SameCycle 0 y
  have hD : ∀ σ : Perm (Fin (m + 2)), Pol N (fun V _ _ E => W E σ n1 (List.finRange (m + 2)) -
      (if Full σ then trace (E ^ (m + 2)) else 0)) := fun σ => by
    obtain ⟨zs, rest, hc, hnd, hp, hr, hmem⟩ := split (hok σ) (x := 0) (by simp)
    have hl := hp.length_eq
    simp only [List.length_finRange, List.length_cons, List.length_append] at hl
    have hre := reorder hlow σ n1 hp [] (hok σ) (by simp [hone])
    simp only [List.nil_append] at hre
    have hb := fun (V : Type) [AddCommGroup V] [Module ℂ V] (E : Matrix (Fin N) (Fin N) (Module.End ℂ V)) =>
      block E rest zs σ n1 0 hc hnd
    have hsum : n1 0 + (zs.map n1).sum = zs.length + 1 := by rw [hone]; simp [hn1]; omega
    by_cases hF : Full σ
    · have hnil : rest = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => ((hmem y).1 hy).2 (hF y)
      subst hnil
      have hz : Pol N (fun V _ _ E => W E σ n1 (0 :: (zs ++ [])) - trace (E ^ (m + 2))) := by
        refine Pol.of_nsmul (N ^ (m + 2)) (pow_ne_zero _ hN) (Pol.zero.congr fun V _ _ E _ => ?_)
        have h1 := hb V E
        have e : zs.length + 1 = m + 2 := by simpa using hl.symm
        rw [hsum, W_nil, e, mul_smul_comm, mul_one] at h1
        rw [smul_sub, h1, sub_self]
      refine (hre.add hz).congr fun V _ _ E _ => ?_
      rw [if_pos hF]; abel
    · obtain ⟨y, hy⟩ : ∃ y, ¬ σ.SameCycle 0 y := not_forall.1 hF
      have hyr : y ∈ rest := (hmem y).2 ⟨by simp, hy⟩
      have hpos : 0 < rest.length := List.length_pos_of_mem hyr
      have hw : Pol N (fun V _ _ E => W E σ n1 (0 :: (zs ++ rest))) := by
        have t1 := hT (zs.length + 1) (by omega)
        have t2 := hlow rest.length (by omega) _ σ n1 rest hr (hone rest)
        refine Pol.of_nsmul (N ^ (zs.length + 1)) (pow_ne_zero _ hN) ((t1.mul t2).congr fun V _ _ E _ => ?_)
        rw [← hb V E, hsum]
      refine (hre.add hw).congr fun V _ _ E _ => ?_
      rw [if_neg hF]; abel
  set s0 : ℤˣ := -(-1) ^ (m + 2) with hs0
  have hsign : ∀ σ : Perm (Fin (m + 2)), Full σ → Perm.sign σ = s0 := fun σ hF => by
    have h0 : σ 0 ≠ 0 := fun e => by
      have := (hF 1).eq_of_left e
      simp at this
    have hcyc : σ.IsCycle := ⟨0, h0, fun y _ => hF y⟩
    have hsupp : σ.support = Finset.univ := Finset.eq_univ_iff_forall.2 fun y =>
      Perm.mem_support.2 fun e => h0 ((hF y).apply_eq_self_iff.2 e)
    rw [hcyc.sign, hsupp]; simp [hs0]
  have hfull : Full (finRotate (m + 2)) := fun y => by
    have hs : ∀ x, finRotate (m + 2) x ≠ x := fun x => by
      have : x ∈ (finRotate (m + 2)).support := by rw [support_finRotate]; simp
      exact Perm.mem_support.1 this
    exact isCycle_finRotate.sameCycle (hs 0) (hs y)
  set z : ℤ := ∑ σ : Perm (Fin (m + 2)), if Full σ then ((Perm.sign σ : ℤˣ) : ℤ) else 0 with hz
  have hz0 : z ≠ 0 := by
    have e : z = ((Finset.univ.filter Full).card : ℤ) * (s0 : ℤ) := by
      rw [hz, ← Finset.sum_filter, Finset.sum_congr rfl fun σ hσ => by
        rw [hsign σ (Finset.mem_filter.1 hσ).2], Finset.sum_const, nsmul_eq_mul]
    rw [e]
    refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (a := finRotate (m + 2)) (by simp [hfull]))) (Units.ne_zero s0)
  have hS := Pol.sum (N := N) Finset.univ (fun σ : Perm (Fin (m + 2)) => fun V _ _ E =>
    ((Perm.sign σ : ℤˣ) : ℤ) • (W E σ n1 (List.finRange (m + 2)) - (if Full σ then trace (E ^ (m + 2)) else 0)))
    fun σ _ => Pol.zsmul _ (hD σ)
  refine Pol.of_zsmul (-z) (neg_ne_zero.2 hz0) (hS.congr fun V _ _ E _ => ?_)
  simp only [smul_sub, Finset.sum_sub_distrib]
  have hnw := newton E hd
  rw [hnw, zero_sub, hz, neg_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp
theorem main (hN : N ≠ 0) : ∀ d, Tr N d ∧ Cl N d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  have hT : Tr N d := by
    by_cases hd : d ≤ N
    · exact ⟨X ⟨d, by omega⟩, fun V _ _ E v g _ hv => by
        rw [eval_X]; exact hv ⟨d, by omega⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by have := Nat.pos_of_ne_zero hN; omega⟩
      exact tr_step hN (by omega) (fun d' h => (ih d' h).2) fun r h => (ih r h).1
  exact ⟨hT, cl_step hN (fun d' h => (ih d' h).2) fun r h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih r h).1
    · exact hT⟩
end TwistedTraceFormula.S.GelfandWords
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointSpectrumDistanceBound
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}

theorem psi_zero {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H} (hF : IsJointFunctionalCalculus N Ψ) : Ψ 0 = 0 := by
  have := hF.smul 0 1 continuous_const
  simpa using this

theorem cont_sum {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℂ) (hf : ∀ i, Continuous (f i)) :
    Continuous (∑ i ∈ s, f i) := by
  simpa only [Finset.sum_fn] using continuous_finsetSum s fun i _ => hf i

theorem psi_sum {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H} (hF : IsJointFunctionalCalculus N Ψ) {ι : Type}
    (s : Finset ι) (f : ι → (Fin m → ℂ) → ℂ) (hf : ∀ i, Continuous (f i)) :
    Ψ (∑ i ∈ s, f i) = ∑ i ∈ s, Ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psi_zero hF
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hF.add _ _ (hf a) (cont_sum s f hf), ih]

theorem sq_le_sum (x y : Fin m → ℂ) : ‖y - x‖ ^ 2 ≤ ∑ i, ‖y i - x i‖ ^ 2 := by
  have hf : 0 ≤ ∑ i, ‖y i - x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hs : ‖y - x‖ ≤ Real.sqrt (∑ i, ‖y i - x i‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      have h1 : ‖y i - x i‖ ^ 2 ≤ ∑ i, ‖y i - x i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖y i - x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
      exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  calc ‖y - x‖ ^ 2 ≤ Real.sqrt (∑ i, ‖y i - x i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    _ = _ := Real.sq_sqrt hf

theorem core {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H} (hF : IsJointFunctionalCalculus N Ψ) (x : Fin m → ℂ)
    (c : ℝ) (hc : 0 < c) (hJS : ∀ y ∈ JointApproxPointSpectrum₂ N, c ≤ ‖y - x‖) (u : H) (hu : ‖u‖ = 1) :
    c ≤ ∑ i, ‖N i u - x i • u‖ := by
  classical
  let a : Fin m → (Fin m → ℂ) → ℂ := fun i y => y i - x i
  have hac : ∀ i, Continuous (a i) := fun i => (continuous_apply i).sub continuous_const
  have h1c : Continuous (1 : (Fin m → ℂ) → ℂ) := continuous_const
  have hΨa : ∀ i, Ψ (a i) = N i - x i • 1 := by
    intro i
    have h1 : a i = (fun y : Fin m → ℂ => y i) + (-x i) • (1 : (Fin m → ℂ) → ℂ) := by
      ext y; simp [a, sub_eq_add_neg]
    rw [h1, hF.add _ _ (continuous_apply i) (h1c.const_smul (-x i)), hF.smul _ _ h1c, hF.coord, hF.one]
    simp [sub_eq_add_neg]
  let D : (Fin m → ℂ) → ℝ := fun y => max (∑ i, ‖y i - x i‖ ^ 2) (c ^ 2)
  have hDc : Continuous D :=
    (continuous_finsetSum _ fun i _ => ((hac i).norm.pow 2)).max continuous_const
  have hDpos : ∀ y, 0 < D y := fun y => lt_max_of_lt_right (by positivity)
  let h : Fin m → (Fin m → ℂ) → ℂ := fun i y => star (y i - x i) / (D y : ℂ)
  have hhc : ∀ i, Continuous (h i) := fun i =>
    (continuous_star.comp (hac i)).div (Complex.continuous_ofReal.comp hDc)
      fun y => Complex.ofReal_ne_zero.2 (hDpos y).ne'
  have hhb : ∀ i y, ‖h i y‖ ≤ 1 / c := by
    intro i y
    have h1 : ‖y i - x i‖ ^ 2 ≤ D y := le_max_of_le_left
      (Finset.single_le_sum (f := fun i => ‖y i - x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
    have h2 : c ^ 2 ≤ D y := le_max_right _ _
    have h3 : ‖h i y‖ = ‖y i - x i‖ / D y := by
      simp only [h, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hDpos y)]
    rw [h3, div_le_div_iff₀ (hDpos y) hc]
    nlinarith [sq_nonneg (‖y i - x i‖ - c)]
  let G : (Fin m → ℂ) → ℂ := ∑ i, h i * a i
  have hGc : Continuous G := cont_sum _ _ fun i => (hhc i).mul (hac i)
  have hG1 : ∀ y ∈ JointApproxPointSpectrum₂ N, G y = 1 := by
    intro y hy
    have hf : c ^ 2 ≤ ∑ i, ‖y i - x i‖ ^ 2 :=
      (pow_le_pow_left₀ hc.le (hJS y hy) 2).trans (sq_le_sum x y)
    have hD : D y = ∑ i, ‖y i - x i‖ ^ 2 := max_eq_left hf
    have hne : (D y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hDpos y).ne'
    have h2 : ∀ i, h i y * a i y = ((‖y i - x i‖ ^ 2 : ℝ) : ℂ) / (D y : ℂ) := by
      intro i
      simp only [h, a, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have h3 : G y = ∑ i, h i y * a i y := by simp [G, Finset.sum_apply]
    rw [h3, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_div, ← Complex.ofReal_sum, ← hD]
    exact div_self hne
  have h0 : ‖Ψ (G + (-1 : ℂ) • 1)‖ ≤ 0 :=
    hF.norm _ (hGc.add (h1c.const_smul (-1 : ℂ))) 0 le_rfl fun y hy => by simp [hG1 y hy]
  have hPG : Ψ G = 1 := by
    have h2 := norm_le_zero_iff.1 h0
    rw [hF.add _ _ hGc (h1c.const_smul (-1 : ℂ)), hF.smul _ _ h1c, hF.one] at h2
    simpa [add_neg_eq_zero] using h2
  have hPS : Ψ G = ∑ i, Ψ (h i) * (N i - x i • 1) := by
    simp only [G]
    rw [psi_sum hF _ _ fun i => (hhc i).mul (hac i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hF.mul _ _ (hhc i) (hac i), hΨa]
  have hue : u = ∑ i, Ψ (h i) (N i u - x i • u) := by
    have h2 : (Ψ G) u = u := by rw [hPG]; rfl
    rw [hPS] at h2
    simpa [sum_apply] using h2.symm
  have hb : ∀ i, ‖Ψ (h i) (N i u - x i • u)‖ ≤ 1 / c * ‖N i u - x i • u‖ := fun i =>
    ((Ψ (h i)).le_opNorm _).trans (by
      gcongr
      exact hF.norm _ (hhc i) _ (by positivity) fun y _ => hhb i y)
  have h1 : 1 ≤ 1 / c * ∑ i, ‖N i u - x i • u‖ := by
    rw [Finset.mul_sum, ← hu]
    nth_rewrite 1 [hue]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by simpa [hu] using hb i)
  rw [one_div, ← div_eq_inv_mul, one_le_div hc] at h1
  exact h1

end JointSpectrumDistanceBound
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def LocLim : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∃ 𝒮 : Set (AutomorphicTensorProduct.Isob E), 𝒮.Finite ∧ (∀ B ∈ 𝒮, TwistedTraceFormula.Adm J l.a B) ∧
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∀ (u : ℕ → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) (r : ℕ → (A0 E n).I → ℝ) (t : ℕ → V × Fin (n + 1) → ℂ)
    (t₀ : V × Fin (n + 1) → ℂ),
    (∀ k, u k ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ u k ∈ LevelInvariantGlobalCochains d _ J ∧ u k ∈ (cuspidalCochains d _)ᗮ ∧ ‖u k‖ = 1) →
    (∀ (k : ℕ) i, 1 - 1 / ((k : ℝ) + 1) ≤ r k i) →
    (∀ k : ℕ, ∑ i, ‖R i (u k) - (r k i : ℂ) • u k‖ +
      ∑ p, ‖opFin d _ (hkP d J V (MvPolynomial.X p)) (u k) - t k p • u k‖ ≤ 1 / ((k : ℝ) + 1)) →
    Tendsto t atTop (𝓝 t₀) →
    ∃ B ∈ 𝒮,
      ∀ p : V × Fin (n + 1), t₀ p = ev p.1.1 (n + 1) (p.2 + 1) (AutomorphicTensorProduct.satI B p.1.1)
end S

namespace S.LocalisationOutline
theorem skel {H I ι β : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [Fintype I] [Fintype ι]
    (C : H → Prop) (R : I → H →L[ℂ] H) (T : ι → H →L[ℂ] H) (sat : β → ι → ℂ) (𝒟 : Finset β)
    (hL : ∀ (u : ℕ → H) (r : ℕ → I → ℝ) (t : ℕ → ι → ℂ) (t₀ : ι → ℂ), (∀ k, C (u k) ∧ ‖u k‖ = 1) →
      (∀ (k : ℕ) i, 1 - 1 / ((k : ℝ) + 1) ≤ r k i) →
      (∀ k : ℕ, ∑ i, ‖R i (u k) - (r k i : ℂ) • u k‖ + ∑ p, ‖T p (u k) - t k p • u k‖ ≤ 1 / ((k : ℝ) + 1)) →
      Tendsto t atTop (𝓝 t₀) → ∃ B ∈ 𝒟, ∀ p, t₀ p = sat B p)
    (ε : ℝ) (hε : 0 < ε) : ∃ r₁ δ₀ : ℝ, r₁ < 1 ∧ 0 < δ₀ ∧ ∀ (u : H) (r : I → ℝ) (t : ι → ℂ), C u → ‖u‖ = 1 →
      (∀ i, r₁ ≤ r i) → ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖T p u - t p • u‖ ≤ δ₀ →
      ∃ B ∈ 𝒟, ∀ p, ‖t p - sat B p‖ ≤ ε := by
  by_contra hne
  have key : ∀ k : ℕ, ∃ (u : H) (r : I → ℝ) (t : ι → ℂ), (C u ∧ ‖u‖ = 1) ∧
      (∀ i, 1 - 1 / ((k : ℝ) + 1) ≤ r i) ∧
      (∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖T p u - t p • u‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∀ B ∈ 𝒟, ∃ p, ε < ‖t p - sat B p‖ := by
    intro k
    by_contra hk
    apply hne
    refine ⟨1 - 1 / ((k : ℝ) + 1), 1 / ((k : ℝ) + 1), by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith, by positivity, ?_⟩
    intro u r t h1 h2 h5 h6
    refine by_contra fun hB => hk ⟨u, r, t, ⟨h1, h2⟩, h5, h6, fun B hB' => ?_⟩
    by_contra hp
    exact hB ⟨B, hB', fun p => not_lt.1 fun h => hp ⟨p, h⟩⟩
  choose u r t hu hr hres hfar using key
  set M : ℝ := ∑ p, ‖T p‖ + 1 with hM
  have hb : ∀ k, ‖t k‖ ≤ M := by
    intro k
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    have h1 : ‖T p (u k) - t k p • u k‖ ≤ 1 := by
      have hs := Finset.single_le_sum (f := fun p => ‖T p (u k) - t k p • u k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
      have h0 : (0 : ℝ) ≤ ∑ i, ‖R i (u k) - (r k i : ℂ) • u k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith [hres k]
    have h2 : ‖T p (u k)‖ ≤ ‖T p‖ := by
      simpa [(hu k).2] using (T p).le_opNorm (u k)
    have h3 : ‖t k p‖ = ‖t k p • u k‖ := by rw [norm_smul, (hu k).2, mul_one]
    have h4 := norm_sub_norm_le (t k p • u k) (T p (u k))
    rw [norm_sub_rev] at h4
    have h5 : ‖T p‖ + 1 ≤ M := by
      rw [hM]
      have := Finset.single_le_sum (f := fun p => ‖T p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
      linarith
    linarith
  obtain ⟨t₀, -, φ, hφ, htend⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := M))
    (fun k => mem_closedBall_zero_iff.2 (hb k))
  have hle : ∀ k, 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := fun k =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1)
  obtain ⟨B, hB, heq⟩ := hL (u ∘ φ) (r ∘ φ) (t ∘ φ) t₀ (fun k => hu (φ k))
    (fun k i => le_trans (by linarith [hle k]) (hr (φ k) i)) (fun k => le_trans (hres (φ k)) (hle k)) htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend ε hε
  obtain ⟨p, hp⟩ := hfar (φ N) B hB
  have h2 : dist (t (φ N) p) (t₀ p) < ε := lt_of_le_of_lt (dist_le_pi_dist _ _ p) (hN N le_rfl)
  rw [dist_eq_norm, heq p] at h2
  linarith
end S.LocalisationOutline

set_option maxHeartbeats 1000000 in
theorem spectralLocalisation_of_locLim (hL : S.LocLim) : SpecLoc := by
  intro E _ _ n d l μ hμ hU J hJ
  obtain ⟨𝒮, hfin, hA, hL⟩ := hL E n d l μ hμ hU J hJ
  refine ⟨hfin.toFinset, fun B hB => hA B ((Set.Finite.mem_toFinset _).1 hB), ?_⟩
  intro V hV hVJ R hR ε hε
  obtain ⟨r₁, δ₀, h1, h2, h3⟩ := S.LocalisationOutline.skel
    (fun u => u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ u ∈ LevelInvariantGlobalCochains d _ J ∧ u ∈ (cuspidalCochains d _)ᗮ) R
    (fun p => opFin d _ (hkP d J V (MvPolynomial.X p))) (fun B p => ev p.1.1 (n + 1) (p.2 + 1) (AutomorphicTensorProduct.satI B p.1.1))
    hfin.toFinset (fun u r t t₀ hu hr hres ht => by
      obtain ⟨B, hB, h⟩ := hL V hV hVJ R hR u r t t₀
        (fun k => ⟨(hu k).1.1, (hu k).1.2.1, (hu k).1.2.2, (hu k).2⟩) hr hres ht
      exact ⟨B, (Set.Finite.mem_toFinset _).2 hB, h⟩) ε hε
  exact ⟨r₁, δ₀, h1, h2, fun u r t a b c e f g => h3 u r t ⟨a, b, c⟩ e f g⟩
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def NearAdm {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ} (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w))
    (a : (E →+* ℂ) → Fin (n + 1) → ℤ) (e : Pl E → ℕ) (dg : ℕ) (η : ℝ) (B : AutomorphicTensorProduct.Isob E) : Prop :=
  2 ≤ Multiset.card B ∧ AutomorphicTensorProduct.rank B = n + 1 ∧ (∀ w, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) → AutomorphicTensorProduct.SphI B w) ∧
  (∀ π ∈ B, HasLevelAndKTypeDegree e dg π.f) ∧ ∀ τ : E →+* ℂ, ∃ x : Fin (n + 1) → ℂ,
    (B.bind fun π => π.f.inf τ) = Finset.univ.val.map x ∧ ∀ i, ‖x i + ((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)‖ ≤ η
def LocStep : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∃ (e : Pl E → ℕ) (dg : ℕ), Set.Finite {v | e v ≠ 0} ∧ (∀ v, LocalPrincipalCongruenceSet v (n + 1) (e v) ⊆ J v) ∧
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∀ η : ℝ, 0 < η → ∃ (r₁ δ₀ : ℝ), r₁ < 1 ∧ 0 < δ₀ ∧
  ∀ (u : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) (r : (A0 E n).I → ℝ) (t : V × Fin (n + 1) → ℂ),
    u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) → u ∈ LevelInvariantGlobalCochains d _ J → u ∈ (cuspidalCochains d _)ᗮ → ‖u‖ = 1 →
    (∀ i, r₁ ≤ r i) →
    ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖opFin d _ (hkP d J V (MvPolynomial.X p)) u - t p • u‖ ≤ δ₀ →
    ∃ B, NearAdm J l.a e dg η B ∧
      ∀ p : V × Fin (n + 1), ‖t p - ev p.1.1 (n + 1) (p.2 + 1) (AutomorphicTensorProduct.satI B p.1.1)‖ ≤ η
def LimData : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (a : (E →+* ℂ) → Fin (n + 1) → ℤ) (e : Pl E → ℕ) (dg : ℕ),
  TwistedTraceFormula.IsLevel J → Set.Finite {v | e v ≠ 0} →
  ∀ B : ℕ → AutomorphicTensorProduct.Isob E, (∀ k : ℕ, NearAdm J a e dg (1 / ((k : ℝ) + 1)) (B k)) →
  ∃ (φ : ℕ → ℕ) (B₀ : AutomorphicTensorProduct.Isob E), StrictMono φ ∧ TwistedTraceFormula.Adm J a B₀ ∧ (∀ π ∈ B₀, HasLevelAndKTypeDegree e dg π.f) ∧
    ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)) → ∀ m : ℕ,
      Tendsto (fun k => ev v (n + 1) m (AutomorphicTensorProduct.satI (B (φ k)) v)) atTop (𝓝 (ev v (n + 1) m (AutomorphicTensorProduct.satI B₀ v)))
def AdmFin : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (a : (E →+* ℂ) → Fin (n + 1) → ℤ) (e : Pl E → ℕ) (dg : ℕ),
  Set.Finite {v | e v ≠ 0} → Set.Finite {B : AutomorphicTensorProduct.Isob E | TwistedTraceFormula.Adm J a B ∧ ∀ π ∈ B, HasLevelAndKTypeDegree e dg π.f}
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder

namespace S.L2
theorem asm {H I ι β : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [Fintype I] [Fintype ι]
    (C : H → Prop) (R : I → H →L[ℂ] H) (T : ι → H →L[ℂ] H) (sat : β → ι → ℂ) (N : ℝ → β → Prop) (G : β → Prop)
    (hstep : ∀ η : ℝ, 0 < η → ∃ r₁ δ₀ : ℝ, r₁ < 1 ∧ 0 < δ₀ ∧ ∀ (u : H) (r : I → ℝ) (t : ι → ℂ), C u → ‖u‖ = 1 →
      (∀ i, r₁ ≤ r i) → ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖T p u - t p • u‖ ≤ δ₀ →
      ∃ B, N η B ∧ ∀ p, ‖t p - sat B p‖ ≤ η)
    (hlim : ∀ B : ℕ → β, (∀ k : ℕ, N (1 / ((k : ℝ) + 1)) (B k)) → ∃ (φ : ℕ → ℕ) (B₀ : β), StrictMono φ ∧ G B₀ ∧
      ∀ p, Tendsto (fun k => sat (B (φ k)) p) atTop (𝓝 (sat B₀ p)))
    (u : ℕ → H) (r : ℕ → I → ℝ) (t : ℕ → ι → ℂ) (t₀ : ι → ℂ) (hu : ∀ k, C (u k) ∧ ‖u k‖ = 1)
    (hr : ∀ (k : ℕ) i, 1 - 1 / ((k : ℝ) + 1) ≤ r k i)
    (hres : ∀ k : ℕ, ∑ i, ‖R i (u k) - (r k i : ℂ) • u k‖ + ∑ p, ‖T p (u k) - t k p • u k‖ ≤ 1 / ((k : ℝ) + 1))
    (ht : Tendsto t atTop (𝓝 t₀)) : ∃ B₀, G B₀ ∧ ∀ p, t₀ p = sat B₀ p := by
  choose r₁ δ₀ hr₁ hδ₀ hS using fun j : ℕ => hstep (1 / ((j : ℝ) + 1)) (by positivity)
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hk : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ r₁ j ≤ 1 - 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ δ₀ j := by
    intro j
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (h0.eventually (gt_mem_nhds (lt_min (sub_pos.2 (hr₁ j)) (hδ₀ j))))
    refine ⟨max K j, le_max_right _ _, ?_, ?_⟩
    · have := hK (max K j) (le_max_left _ _)
      have := min_le_left (1 - r₁ j) (δ₀ j)
      linarith
    · have := hK (max K j) (le_max_left _ _)
      have := min_le_right (1 - r₁ j) (δ₀ j)
      linarith
  choose κ hκj hκr hκd using hk
  have hB : ∀ j : ℕ, ∃ B, N (1 / ((j : ℝ) + 1)) B ∧ ∀ p, ‖t (κ j) p - sat B p‖ ≤ 1 / ((j : ℝ) + 1) := fun j =>
    hS j (u (κ j)) (r (κ j)) (t (κ j)) (hu _).1 (hu _).2 (fun i => le_trans (hκr j) (hr _ i))
      (le_trans (hres _) (hκd j))
  choose B hBN hBt using hB
  obtain ⟨φ, B₀, hφ, hG, hconv⟩ := hlim B hBN
  refine ⟨B₀, hG, fun p => ?_⟩
  have hκφ : Tendsto (fun k => κ (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hφ.id_le k).trans (hκj _)) tendsto_id
  have h1 : Tendsto (fun k => t (κ (φ k)) p) atTop (𝓝 (t₀ p)) :=
    ((continuous_apply p).tendsto t₀).comp (ht.comp hκφ)
  have h2 : Tendsto (fun k => t (κ (φ k)) p - sat (B (φ k)) p) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h0
    refine (hBt (φ k) p).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1)
  have h3 : Tendsto (fun k => sat (B (φ k)) p) atTop (𝓝 (t₀ p)) := by
    simpa using h1.sub h2
  exact tendsto_nhds_unique h3 (hconv p)
end S.L2

set_option maxHeartbeats 1000000 in
theorem S.locLim_of (hStep : S.LocStep) (hLim : S.LimData) (hFin : S.AdmFin) : S.LocLim := by
  intro E _ _ n d l μ hμ hU J hJ
  obtain ⟨e, dg, he, hPC, hS⟩ := hStep E n d l μ hμ hU J hJ
  refine ⟨{B | TwistedTraceFormula.Adm J l.a B ∧ ∀ π ∈ B, HasLevelAndKTypeDegree e dg π.f}, hFin E n J l.a e dg he, fun B hB => hB.1, ?_⟩
  intro V hV hVJ R hR u r t t₀ hu hr hres ht
  obtain ⟨B₀, hG, h⟩ := S.L2.asm
    (fun u => u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ u ∈ LevelInvariantGlobalCochains d _ J ∧ u ∈ (cuspidalCochains d _)ᗮ) R
    (fun p => opFin d _ (hkP d J V (MvPolynomial.X p))) (fun B p => ev p.1.1 (n + 1) (p.2 + 1) (AutomorphicTensorProduct.satI B p.1.1))
    (NearAdm J l.a e dg) (fun B => TwistedTraceFormula.Adm J l.a B ∧ ∀ π ∈ B, HasLevelAndKTypeDegree e dg π.f)
    (fun η hη => by
      obtain ⟨r₁, δ₀, h1, h2, h3⟩ := hS V hV hVJ R hR η hη
      exact ⟨r₁, δ₀, h1, h2, fun u r t hC hn hr hres => h3 u r t hC.1 hC.2.1 hC.2.2 hn hr hres⟩)
    (fun B hB => by
      obtain ⟨φ, B₀, hφ, hA, hL, hc⟩ := hLim E n J l.a e dg hJ he B hB
      exact ⟨φ, B₀, hφ, ⟨hA, hL⟩, fun p => hc p.1.1 (hVJ _ p.1.2) _⟩)
    u r t t₀ (fun k => ⟨⟨(hu k).1, (hu k).2.1, (hu k).2.2.1⟩, (hu k).2.2.2⟩) hr hres ht
  exact ⟨B₀, hG, h⟩

theorem spectralLocalisation_of_locStep (hStep : S.LocStep) (hLim : S.LimData) (hFin : S.AdmFin) : SpecLoc :=
  spectralLocalisation_of_locLim (S.locLim_of hStep hLim hFin)
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def LevelE : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (n : ℕ) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)),
  Lvl J → ∃ e : Pl E → ℕ, Set.Finite {v | e v ≠ 0} ∧ ∀ v, LocalPrincipalCongruenceSet v (n + 1) (e v) ⊆ J v
def EigStep : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J → ∃ dg : ℕ,
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∀ η : ℝ, 0 < η → ∃ (r₁ δ₀ : ℝ), r₁ < 1 ∧ 0 < δ₀ ∧
  ∀ (u : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) (r : (A0 E n).I → ℝ) (t : V × Fin (n + 1) → ℂ),
    u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) → u ∈ LevelInvariantGlobalCochains d _ J → u ∈ (cuspidalCochains d _)ᗮ → ‖u‖ = 1 →
    (∀ i, r₁ ≤ r i) →
    ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖opFin d _ (hkP d J V (MvPolynomial.X p)) u - t p • u‖ ≤ δ₀ →
    ∃ (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (lam : (E →+* ℂ) → Multiset ℂ) (c : Pl E → ℕ → ℂ),
      Hyp J F ∧ HUm F ∧ KTd dg F ∧ (∀ τ, HasGelfandEigenvalues F τ (lam τ)) ∧
      (∀ τ, ∃ x : Fin (n + 1) → ℂ, lam τ = Finset.univ.val.map x ∧
        ∀ i, ‖x i + ((l.a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)‖ ≤ η) ∧
      (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)),
        hR v k (fun x => F (a.1, x)) a.2 = c v k * F a) ∧
      ∀ p : V × Fin (n + 1), ‖t p - c p.1.1 (p.2 + 1)‖ ≤ η
end S

set_option maxHeartbeats 1000000 in
theorem S.locStep_of (hE : S.EigStep) (hL : S.LevelE) (hT : S.EigToDat') : S.LocStep := by
  intro E _ _ n d l μ hμ hU J hJ
  obtain ⟨e, he, hPC⟩ := hL E n J hJ
  obtain ⟨dg, hS⟩ := hE E n d l μ hμ hU J hJ
  refine ⟨e, dg, he, hPC, fun V hV hVJ R hR η hη => ?_⟩
  obtain ⟨r₁, δ₀, h1, h2, h3⟩ := hS V hV hVJ R hR η hη
  refine ⟨r₁, δ₀, h1, h2, fun u r t a b c' f g h => ?_⟩
  obtain ⟨F, lam, c, hH, hU', hK, hA, hlam, hc, ht⟩ := h3 u r t a b c' f g h
  obtain ⟨B, hcard, hrk, hinf, hV', hsph, hlv⟩ := hT E (n + 1) J V F lam c dg (by omega) hJ hVJ hH hU' hK hA hc
  refine ⟨B, ⟨hcard, hrk, hsph, hlv e hPC, fun τ => ?_⟩, fun p => ?_⟩
  · obtain ⟨x, hx, hxc⟩ := hlam τ
    exact ⟨x, (hinf τ).trans hx, hxc⟩
  · have hp : ((p.2 : ℕ) + 1) ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.2 ⟨by omega, by have := p.2.isLt; omega⟩
    rw [← (hV' p.1.1 p.1.2).2 _ hp]
    exact ht p

theorem spectralLocalisation_of_eigStep (hE : S.EigStep) (hL : S.LevelE) (hT : S.EigToDat') (hLim : S.LimData) (hFin : S.AdmFin) :
    SpecLoc :=
  spectralLocalisation_of_locLim (S.locLim_of (S.locStep_of hE hL hT) hLim hFin)
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def JointSpectrumPseudoEigenvector : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι : Type) [Fintype ι] (𝒞 : Submodule ℂ H) (K : ι → H →L[ℂ] H), IsClosed (𝒞 : Set H) →
  (∀ i j, K i * K j = K j * K i ∧ K i * star (K j) = star (K j) * K i) →
  (∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) → (∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) →
  ∀ u ∈ 𝒞, ‖u‖ = 1 → ∀ x : ι → ℂ, ∃ y : ι → ℂ,
    (∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ i, ‖K i v - y i • v‖ < ε) ∧ ∀ i, ‖y i - x i‖ ≤ ∑ j, ‖K j u - x j • u‖
def Fam {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
    (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) :
    (A0 E n).I ⊕ (V × Fin (n + 1)) → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) :=
  Sum.elim R fun p => opFin d _ (hkP d J V (MvPolynomial.X p))
def InvSub : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∃ 𝒞 : Submodule ℂ (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ u, u ∈ 𝒞 ↔ u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ u ∈ LevelInvariantGlobalCochains d _ J ∧ u ∈ (cuspidalCochains d _)ᗮ) ∧
    IsClosed (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))) ∧
    (∀ i j, Fam d l J V R i * Fam d l J V R j = Fam d l J V R j * Fam d l J V R i ∧
      Fam d l J V R i * star (Fam d l J V R j) = star (Fam d l J V R j) * Fam d l J V R i) ∧
    (∀ i, ∀ c ∈ 𝒞, Fam d l J V R i c ∈ 𝒞) ∧ (∀ i, ∀ c ∈ 𝒞, star (Fam d l J V R i) c ∈ 𝒞)
def EigAt : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J → ∃ dg : ℕ,
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
  ∀ y : (A0 E n).I ⊕ (V × Fin (n + 1)) → ℂ,
    (∀ ε > 0, ∃ v, (v ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ v ∈ LevelInvariantGlobalCochains d _ J ∧ v ∈ (cuspidalCochains d _)ᗮ) ∧ ‖v‖ = 1 ∧
      ∑ i, ‖Fam d l J V R i v - y i • v‖ < ε) →
    (∀ i, 1 - ρ ≤ (y (Sum.inl i)).re) →
    ∃ (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (lam : (E →+* ℂ) → Multiset ℂ) (c : Pl E → ℕ → ℂ),
      Hyp J F ∧ HUm F ∧ KTd dg F ∧ (∀ τ, HasGelfandEigenvalues F τ (lam τ)) ∧
      (∀ τ, ∃ x : Fin (n + 1) → ℂ, lam τ = Finset.univ.val.map x ∧
        ∀ i, ‖x i + ((l.a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)‖ ≤ η) ∧
      (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)),
        hR v k (fun x => F (a.1, x)) a.2 = c v k * F a) ∧
      ∀ p : V × Fin (n + 1), ‖y (Sum.inr p) - c p.1.1 (p.2 + 1)‖ ≤ η
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder

namespace S.LocalisationGeneral
theorem gen {H I P β : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I]
    [Fintype P] (hP : JointSpectrumPseudoEigenvector) (C : H → Prop) (𝒞 : Submodule ℂ H) (hmem : ∀ u, u ∈ 𝒞 ↔ C u)
    (R : I → H →L[ℂ] H) (T : P → H →L[ℂ] H) (hcl : IsClosed (𝒞 : Set H))
    (hcn : ∀ i j, Sum.elim R T i * Sum.elim R T j = Sum.elim R T j * Sum.elim R T i ∧
      Sum.elim R T i * star (Sum.elim R T j) = star (Sum.elim R T j) * Sum.elim R T i)
    (hinv : ∀ i, ∀ c ∈ 𝒞, Sum.elim R T i c ∈ 𝒞) (hinv' : ∀ i, ∀ c ∈ 𝒞, star (Sum.elim R T i) c ∈ 𝒞)
    (G : ℝ → β → Prop) (hG : ∀ η η' w, η ≤ η' → G η w → G η' w) (val : β → P → ℂ)
    (hA : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : I ⊕ P → ℂ,
      (∀ ε > 0, ∃ v, C v ∧ ‖v‖ = 1 ∧ ∑ i, ‖Sum.elim R T i v - y i • v‖ < ε) →
      (∀ i, 1 - ρ ≤ (y (Sum.inl i)).re) → ∃ w, G η w ∧ ∀ p, ‖y (Sum.inr p) - val w p‖ ≤ η)
    (η : ℝ) (hη : 0 < η) : ∃ r₁ δ₀ : ℝ, r₁ < 1 ∧ 0 < δ₀ ∧ ∀ (u : H) (r : I → ℝ) (t : P → ℂ), C u → ‖u‖ = 1 →
      (∀ i, r₁ ≤ r i) → ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖T p u - t p • u‖ ≤ δ₀ →
      ∃ w, G η w ∧ ∀ p, ‖t p - val w p‖ ≤ η := by
  obtain ⟨ρ, hρ, hA'⟩ := hA (η / 2) (by positivity)
  refine ⟨1 - ρ / 2, min (ρ / 2) (η / 2), by linarith, by positivity, fun u r t hu hn hr hres => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hP H (I ⊕ P) 𝒞 (Sum.elim R T) hcl hcn hinv hinv' u ((hmem u).2 hu) hn
    (Sum.elim (fun i => (r i : ℂ)) t)
  have hsum : ∑ j, ‖Sum.elim R T j u - Sum.elim (fun i => (r i : ℂ)) t j • u‖ =
      ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ p, ‖T p u - t p • u‖ := by
    rw [Fintype.sum_sum_type]; rfl
  have hd : ∀ j, ‖y j - Sum.elim (fun i => (r i : ℂ)) t j‖ ≤ min (ρ / 2) (η / 2) := fun j =>
    (hyx j).trans (hsum ▸ hres)
  have hre : ∀ i, 1 - ρ ≤ (y (Sum.inl i)).re := by
    intro i
    have h1 := hd (Sum.inl i)
    have h2 := min_le_left (ρ / 2) (η / 2)
    have h3 := Complex.abs_re_le_norm (y (Sum.inl i) - (r i : ℂ))
    have h4 := hr i
    simp only [Sum.elim_inl, Complex.sub_re, Complex.ofReal_re] at h1 h3
    have h5 := neg_abs_le ((y (Sum.inl i)).re - r i)
    linarith
  obtain ⟨w, hw, hv⟩ := hA' y (fun ε hε => by
      obtain ⟨v, hv, hv1, hv2⟩ := hy ε hε
      exact ⟨v, (hmem v).1 hv, hv1, hv2⟩) hre
  refine ⟨w, hG _ _ _ (by linarith) hw, fun p => ?_⟩
  have e1 := hd (Sum.inr p)
  have e2 := min_le_right (ρ / 2) (η / 2)
  simp only [Sum.elim_inr] at e1
  have e3 := norm_sub_le_norm_sub_add_norm_sub (t p) (y (Sum.inr p)) (val w p)
  rw [norm_sub_rev (t p) (y (Sum.inr p))] at e3
  linarith [hv p]
end S.LocalisationGeneral

set_option maxHeartbeats 1000000 in
theorem S.eigStep_of (hI : S.InvSub) (hP : S.JointSpectrumPseudoEigenvector) (hAt : S.EigAt) : S.EigStep := by
  intro E _ _ n d l μ hμ hU J hJ
  obtain ⟨dg, hA⟩ := hAt E n d l μ hμ hU J hJ
  refine ⟨dg, fun V hV hVJ R hRR η hη => ?_⟩
  obtain ⟨𝒞, hmem, hcl, hcn, hinv, hinv'⟩ := hI E n d l μ hμ hU J hJ V hV hVJ R hRR
  obtain ⟨r₁, δ₀, h1, h2, h3⟩ := S.LocalisationGeneral.gen
    (β := (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) × ((E →+* ℂ) → Multiset ℂ) × (Pl E → ℕ → ℂ)) hP _ 𝒞 hmem R
    (fun p => opFin d _ (hkP d J V (MvPolynomial.X p))) hcl hcn hinv hinv'
    (fun η w => Hyp J w.1 ∧ HUm w.1 ∧ KTd dg w.1 ∧ (∀ τ, HasGelfandEigenvalues w.1 τ (w.2.1 τ)) ∧
      (∀ τ, ∃ x : Fin (n + 1) → ℂ, w.2.1 τ = Finset.univ.val.map x ∧
        ∀ i, ‖x i + ((l.a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)‖ ≤ η) ∧
      (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)),
        hR v k (fun x => w.1 (a.1, x)) a.2 = w.2.2 v k * w.1 a))
    (fun η η' w hle hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun τ => by
      obtain ⟨x, hx, hxc⟩ := hw.2.2.2.2.1 τ
      exact ⟨x, hx, fun i => (hxc i).trans hle⟩, hw.2.2.2.2.2⟩)
    (fun w p => w.2.2 p.1.1 (p.2 + 1))
    (fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := hA V hV hVJ R hRR η hη
      refine ⟨ρ, hρ, fun y hy hre => ?_⟩
      obtain ⟨F, lam, c, h1, h2, h3, h4, h5, h6, h7⟩ := h y hy hre
      exact ⟨(F, lam, c), ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩) η hη
  refine ⟨r₁, δ₀, h1, h2, fun u r t a b c' e f g => ?_⟩
  obtain ⟨w, ⟨k1, k2, k3, k4, k5, k6⟩, k7⟩ := h3 u r t ⟨a, b, c'⟩ e f g
  exact ⟨w.1, w.2.1, w.2.2, k1, k2, k3, k4, k5, k6, k7⟩

theorem spectralLocalisation_of_pseudoEigenvector (hI : S.InvSub) (hP : S.JointSpectrumPseudoEigenvector) (hAt : S.EigAt) (hL : S.LevelE) (hT : S.EigToDat')
    (hLim : S.LimData) (hFin : S.AdmFin) : SpecLoc :=
  spectralLocalisation_of_eigStep (S.eigStep_of hI hP hAt) hL hT hLim hFin
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
def JointSpectrumExtends : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι κ : Type) [Fintype ι] [Fintype κ] (𝒞 : Submodule ℂ H) (K : ι ⊕ κ → H →L[ℂ] H), IsClosed (𝒞 : Set H) →
  (∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c)) →
  (∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) → (∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) →
  ∀ y : ι → ℂ, (∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ i, ‖K (Sum.inl i) v - y i • v‖ < ε) →
  ∃ z : κ → ℂ, ∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖K j v - Sum.elim y z j • v‖ < ε
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def JointApproxPointSpectrum {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {ι : Type} [Fintype ι] (C : H → Prop)
    (K : ι → H →L[ℂ] H) : Set (ι → ℂ) :=
  {x | ∀ ε > 0, ∃ v, C v ∧ ‖v‖ = 1 ∧ ∑ j, ‖K j v - x j • v‖ < ε}
def IsNoncuspidalInvariantCochain {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
    (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (u : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) : Prop :=
  u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ u ∈ LevelInvariantGlobalCochains d _ J ∧ u ∈ (cuspidalCochains d _)ᗮ
def PlaceKernelOperatorBounded : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type)
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  ∀ (i : (A0 E n).I) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)), (∀ P Q, Integrable (fun x => B x P Q) μ) →
  ∃ K : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, ∀ c, K c = placeKernelOperator d μ i B c
def SpectralGelfandKernelExists : Prop := ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)),
  μ.IsHaarMeasure →
  ∃ (Q : GC N → CochainMatrix N δ) (zQ : Bool → ℕ → GC N → CochainMatrix N δ), Ker w Q ∧ (∀ x, Q x⁻¹ = (Q x)ᴴ) ∧
    (∀ h k, Ker w (zQ h k)) ∧
    (∀ (π : UnitaryContinuousRep (GC N)) (x : CH π δ), x ∈ CoK w π → ∀ h k, opF μ π (zQ h k) x = zC π h false k (opF μ π Q x)) ∧
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ), IsCentralResolvent w μ π R →
      ∀ (a b : ℂ) (z : Bool → Fin (N + 1) → ℂ),
      (∀ ε > 0, ∃ c ∈ CoK w π, ‖c‖ = 1 ∧ ‖R c - a • c‖ + ‖opF μ π Q c - b • c‖ +
        ∑ h, ∑ k : Fin (N + 1), ‖opF μ π (zQ h k) c - z h k • c‖ < ε) →
      1 - ρ ≤ a.re → 1 / 2 ≤ ‖b‖ ∧ ∀ h (k : Fin (N + 1)), ‖z h k - cW w h false k * b‖ ≤ η
def CoefficientKernelHypotheses {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (GC (n + 1)))
    (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) : Prop :=
  (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Q i)) ∧ (∀ i x, Q i x⁻¹ = (Q i x)ᴴ) ∧
  (∀ i h k, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (zQ i h k)) ∧
  ∀ i (π : UnitaryContinuousRep (GC (n + 1))) (x : CH π (Fin (l.d i) × Fin (l.d i))), x ∈ CoK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) π →
    ∀ h k, opF μ π (zQ i h k) x = zC π h false k (opF μ π (Q i) x)
def IsGelfandKernelOperatorPair {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (GC (n + 1)))
    (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (Kq : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (Kz : (A0 E n).I × Bool × Fin (n + 2) →
      GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) : Prop :=
  (∀ i c, Kq i c = placeKernelOperator d μ i (Q i) c) ∧ ∀ i h (k : Fin (n + 2)) c, Kz (i, h, k) c = placeKernelOperator d μ i (zQ i h k) c
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def HeckeKernelFamily (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (Kq : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (Kz : (A0 E n).I × Bool × Fin (n + 2) →
      GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) :
    (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) →
      GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) :=
  Sum.elim (fun p => opFin d _ (hkP d J V (MvPolynomial.X p))) (Sum.elim Kq Kz)
def ResolventHeckeKernelFamily (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (Kq : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (Kz : (A0 E n).I × Bool × Fin (n + 2) →
      GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) :
    ((A0 E n).I ⊕ (V × Fin (n + 1))) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) →
      GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) :=
  Sum.elim (Fam d l J V R) (Sum.elim Kq Kz)
end S
def S.InvSub2 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ → ∀ Kq Kz, S.IsGelfandKernelOperatorPair d l μ Q zQ Kq Kz →
  ∃ 𝒞 : Submodule ℂ (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))), (∀ u, u ∈ 𝒞 ↔ S.IsNoncuspidalInvariantCochain d l J u) ∧
    IsClosed (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))) ∧
    (∀ i j, ∀ c ∈ 𝒞, S.ResolventHeckeKernelFamily d l J V R Kq Kz i (S.ResolventHeckeKernelFamily d l J V R Kq Kz j c) =
        S.ResolventHeckeKernelFamily d l J V R Kq Kz j (S.ResolventHeckeKernelFamily d l J V R Kq Kz i c) ∧
      S.ResolventHeckeKernelFamily d l J V R Kq Kz i (star (S.ResolventHeckeKernelFamily d l J V R Kq Kz j) c) =
        star (S.ResolventHeckeKernelFamily d l J V R Kq Kz j) (S.ResolventHeckeKernelFamily d l J V R Kq Kz i c)) ∧
    (∀ i, ∀ c ∈ 𝒞, S.ResolventHeckeKernelFamily d l J V R Kq Kz i c ∈ 𝒞) ∧ (∀ i, ∀ c ∈ 𝒞, star (S.ResolventHeckeKernelFamily d l J V R Kq Kz i) c ∈ 𝒞)
def S.EigFn : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ → ∃ dg : ℕ,
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ Kq Kz, S.IsGelfandKernelOperatorPair d l μ Q zQ Kq Kz →
  ∀ x ∈ S.JointApproxPointSpectrum (S.IsNoncuspidalInvariantCochain d l J) (S.HeckeKernelFamily d l J V Kq Kz), (∀ i, x (Sum.inr (Sum.inl i)) ≠ 0) →
  ∀ ε : ℝ, 0 < ε → ∃ x' ∈ S.JointApproxPointSpectrum (S.IsNoncuspidalInvariantCochain d l J) (S.HeckeKernelFamily d l J V Kq Kz), (∀ j, ‖x' j - x j‖ < ε) ∧
    ∃ (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (c : Pl E → ℕ → ℂ), Hyp J F ∧ HUm F ∧ KTd dg F ∧
      (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)),
        hR v k (fun y => F (a.1, y)) a.2 = c v k * F a) ∧
      (∀ p : V × Fin (n + 1), c p.1.1 (p.2 + 1) = x' (Sum.inl p)) ∧
      ∀ i h (k : Fin (n + 2)), k ≠ 0 → gelfandInvariantTrace (eH (if h then -Complex.I else Complex.I) (jP d i)) k F =
        (x' (Sum.inr (Sum.inr (i, h, k))) / x' (Sum.inr (Sum.inl i))) • F
def S.InfNear : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (dg : ℕ), TwistedTraceFormula.IsLevel J →
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ, Hyp J F → HUm F → KTd dg F →
    (∀ i h (k : Fin (n + 2)), k ≠ 0 → ∃ g : ℂ, gelfandInvariantTrace (eH (if h then -Complex.I else Complex.I) (jP d i)) k F = g • F ∧
      ‖g - cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) h false k‖ ≤ ρ) →
    ∃ lam : (E →+* ℂ) → Multiset ℂ, (∀ τ, HasGelfandEigenvalues F τ (lam τ)) ∧
      ∀ τ, ∃ x : Fin (n + 1) → ℂ, lam τ = Finset.univ.val.map x ∧
        ∀ j, ‖x j + ((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j)‖ ≤ η
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.PositiveMinimumRatio
theorem ratio (b z b' z' cw : ℂ) (ε η : ℝ) (hb : 1 / 2 ≤ ‖b‖) (hz : ‖z - cw * b‖ ≤ η) (hb' : ‖b' - b‖ < ε)
    (hz' : ‖z' - z‖ < ε) (hε : ε ≤ 1 / 4) : ‖z' / b' - cw‖ ≤ 4 * (η + ε + ‖cw‖ * ε) := by
  have h1 : 1 / 4 ≤ ‖b'‖ := by
    have := norm_sub_norm_le b b'
    rw [norm_sub_rev] at this
    linarith
  have hb0 : b' ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
  have h2 : ‖z' - cw * b'‖ ≤ η + ε + ‖cw‖ * ε := by
    have e : z' - cw * b' = (z' - z) + (z - cw * b) - cw * (b' - b) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := norm_add_le (z' - z) (z - cw * b)
    have := mul_le_mul_of_nonneg_left hb'.le (norm_nonneg cw)
    linarith
  have e2 : z' / b' - cw = (z' - cw * b') / b' := by field_simp
  rw [e2, norm_div, div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ η + ε + ‖cw‖ * ε := le_trans (norm_nonneg _) h2
  nlinarith
theorem pos_min {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ f i := by
  classical
  have hne : (insert (1 : ℝ) (Finset.univ.image f)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert (1 : ℝ) (Finset.univ.image f)).min' hne, ?_, fun i => Finset.min'_le _ _ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]; norm_num
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hf i
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
end S.PositiveMinimumRatio

namespace S.PositiveMinimumRatio
theorem sub_le {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) :
    ∑ i ∈ s, f i ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

theorem core {H I P β : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I]
    [Fintype P] [DecidableEq I] (m : ℕ) (hJ : JointSpectrumExtends) (C : H → Prop) (R : I → H →L[ℂ] H) (T : P → H →L[ℂ] H)
    (Kq : I → H →L[ℂ] H) (Kz : I × Bool × Fin m → H →L[ℂ] H) (𝒞 : Submodule ℂ H) (hmem : ∀ u, u ∈ 𝒞 ↔ C u)
    (hcl : IsClosed (𝒞 : Set H))
    (hcm : ∀ i j, ∀ c ∈ 𝒞, Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) i (Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) j c) =
        Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) j (Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) i c) ∧
      Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) i (star (Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) j) c) =
        star (Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) j) (Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) i c))
    (hinv : ∀ i, ∀ c ∈ 𝒞, Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) i c ∈ 𝒞)
    (hinv' : ∀ i, ∀ c ∈ 𝒞, star (Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) i) c ∈ 𝒞)
    (cw : I → Bool → Fin m → ℂ) (ρ η' : ℝ)
    (hpl : ∀ i (a b : ℂ) (z : Bool → Fin m → ℂ), (∀ ε > 0, ∃ v, C v ∧ ‖v‖ = 1 ∧ ‖R i v - a • v‖ +
      ‖Kq i v - b • v‖ + ∑ h, ∑ k, ‖Kz (i, h, k) v - z h k • v‖ < ε) → 1 - ρ ≤ a.re →
      1 / 2 ≤ ‖b‖ ∧ ∀ h k, ‖z h k - cw i h k * b‖ ≤ η')
    (G : β → (P ⊕ (I ⊕ I × Bool × Fin m) → ℂ) → Prop)
    (hEF : ∀ x ∈ JointApproxPointSpectrum C (Sum.elim T (Sum.elim Kq Kz)), (∀ i, x (Sum.inr (Sum.inl i)) ≠ 0) → ∀ ε : ℝ, 0 < ε →
      ∃ x' ∈ JointApproxPointSpectrum C (Sum.elim T (Sum.elim Kq Kz)), (∀ j, ‖x' j - x j‖ < ε) ∧ ∃ w, G w x')
    (y : I ⊕ P → ℂ) (hy : y ∈ JointApproxPointSpectrum C (Sum.elim R T)) (hre : ∀ i, 1 - ρ ≤ (y (Sum.inl i)).re) (ε : ℝ) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∃ x' w, G w x' ∧ (∀ p, ‖x' (Sum.inl p) - y (Sum.inr p)‖ < ε) ∧
      ∀ i h k, ‖x' (Sum.inr (Sum.inr (i, h, k))) / x' (Sum.inr (Sum.inl i)) - cw i h k‖ ≤ 4 * (η' + ε + ‖cw i h k‖ * ε) := by
  set K := Sum.elim (Sum.elim R T) (Sum.elim Kq Kz) with hK
  obtain ⟨z, hz⟩ := hJ H (I ⊕ P) (I ⊕ I × Bool × Fin m) 𝒞 K hcl hcm hinv hinv' y (fun ε hε => by
    obtain ⟨v, hv, hv1, hv2⟩ := hy ε hε
    exact ⟨v, (hmem v).2 hv, hv1, hv2⟩)
  have nn : ∀ (v : H) j, 0 ≤ ‖K j v - Sum.elim y z j • v‖ := fun _ _ => norm_nonneg _
  have split : ∀ v : H, ∑ j, ‖K j v - Sum.elim y z j • v‖ =
      (∑ i, ‖R i v - y (Sum.inl i) • v‖ + ∑ p, ‖T p v - y (Sum.inr p) • v‖) +
      (∑ i, ‖Kq i v - z (Sum.inl i) • v‖ + ∑ q, ‖Kz q v - z (Sum.inr q) • v‖) := by
    intro v
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hpl' : ∀ i, 1 / 2 ≤ ‖z (Sum.inl i)‖ ∧
      ∀ h k, ‖z (Sum.inr (i, h, k)) - cw i h k * z (Sum.inl i)‖ ≤ η' := by
    intro i
    refine hpl i (y (Sum.inl i)) (z (Sum.inl i)) (fun h k => z (Sum.inr (i, h, k))) (fun ε hε => ?_) (hre i)
    obtain ⟨v, hv, hv1, hv2⟩ := hz ε hε
    refine ⟨v, (hmem v).1 hv, hv1, lt_of_le_of_lt ?_ hv2⟩
    rw [split v]
    have a1 := Finset.single_le_sum (f := fun i => ‖R i v - y (Sum.inl i) • v‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    have a2 := Finset.single_le_sum (f := fun i => ‖Kq i v - z (Sum.inl i) • v‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    have a3 : ∑ h, ∑ k : Fin m, ‖Kz (i, h, k) v - z (Sum.inr (i, h, k)) • v‖ ≤
        ∑ q, ‖Kz q v - z (Sum.inr q) • v‖ := by
      rw [Fintype.sum_prod_type]
      have := Finset.single_le_sum (f := fun i' => ∑ hk : Bool × Fin m, ‖Kz (i', hk) v - z (Sum.inr (i', hk)) • v‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      simpa [Fintype.sum_prod_type] using this
    have a4 : 0 ≤ ∑ p, ‖T p v - y (Sum.inr p) • v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set x3 : P ⊕ (I ⊕ I × Bool × Fin m) → ℂ := Sum.elim (fun p => y (Sum.inr p)) z with hx3
  have hx3m : x3 ∈ JointApproxPointSpectrum C (Sum.elim T (Sum.elim Kq Kz)) := by
    intro ε hε
    obtain ⟨v, hv, hv1, hv2⟩ := hz ε hε
    refine ⟨v, (hmem v).1 hv, hv1, lt_of_le_of_lt ?_ hv2⟩
    rw [split v, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have a4 : 0 ≤ ∑ i, ‖R i v - y (Sum.inl i) • v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    simp only [Sum.elim_inl, Sum.elim_inr, hx3]
    linarith
  obtain ⟨x', hx', hxx, w, hw⟩ := hEF x3 hx3m (fun i h0 => by
    have := (hpl' i).1
    simp only [hx3, Sum.elim_inr] at h0
    rw [h0, norm_zero] at this
    linarith) ε hε
  refine ⟨x', w, hw, fun p => by simpa [hx3] using hxx (Sum.inl p), fun i h k => ?_⟩
  exact ratio (z (Sum.inl i)) (z (Sum.inr (i, h, k))) _ _ (cw i h k) ε η' (hpl' i).1 ((hpl' i).2 h k)
    (by simpa [hx3] using hxx (Sum.inr (Sum.inl i))) (by simpa [hx3] using hxx (Sum.inr (Sum.inr (i, h, k)))) hε4
end S.PositiveMinimumRatio
end TwistedTraceFormula
end
end
section
open scoped NumberField
open NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
open Complex (I)
def S.GelfandTracePolynomial : Prop := ∀ (N m : ℕ), ∃ P : MvPolynomial (Fin (N + 1)) ℂ,
  ∀ (H : Type) [Group H] (j : GL (Fin N) ℂ →* H) (s : ℂ), (s = I ∨ s = -I) →
  ∀ (f : H → ℂ) (g : Fin (N + 1) → ℂ), S.SmJ j f → (∀ k : Fin (N + 1), gelfandInvariantTrace (eH s j) k f = g k • f) →
    gelfandInvariantTrace (eH s j) m f = MvPolynomial.eval g P • f
def S.DualWeightGelfandInvariants : Prop := ∀ (N d : ℕ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (a : Fin N → ℤ) (hw : DefiniteUnitaryGroup.IsHighestWeightRep a ξ),
  S.PerelomovPopovGeneratingIdentity (fun k => cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem hw) true false k)
    (Finset.univ.val.map fun j => -((a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + ((N : ℂ) - 1) / 2) ∧
  S.PerelomovPopovGeneratingIdentity (fun k => cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem hw) false false k)
    (Finset.univ.val.map fun j => ((a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + ((N : ℂ) - 1) / 2)
def S.PrincipalSeriesNonzero : Prop := ∀ (N : ℕ) (p : Fin N → ℤ × ℂ), ∃ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2), f ≠ 0
open Classical in
def S.EmbeddingMatchesPlaceIndex : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (τ : E →+* ℂ),
  ∃ (i : (A0 E n).I) (hc : (InfinitePlace.mk τ).IsComplex),
    ((A0 E n).φ i = τ ∨ (A0 E n).φ i = ComplexEmbedding.conjugate τ) ∧
    ∀ F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ, HUm F → S.SmJ (jP d i) F ∧ ∀ k : ℕ,
      gelfandInvariantTrace (eH (if τ = (InfinitePlace.mk τ).embedding then -I else I) (AutomorphicRepresentationsGL.jC ⟨_, hc⟩)) k F =
        gelfandInvariantTrace (eH (if (A0 E n).φ i = τ then -I else I) (jP d i)) k F
end TwistedTraceFormula
end
end
section
open Finset NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PerelomovPopovSeries
open Complex (I)
theorem gelfandInvariantTrace_zero {N : ℕ} {H : Type} (E : Fin N → Fin N → (H → ℂ) → (H → ℂ)) (f : H → ℂ) :
    gelfandInvariantTrace E 0 f = (N : ℂ) • f := by
  funext y
  simp [gelfandInvariantTrace, pw]
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ}
open Classical in
theorem archEigen_of_gelfandTrace (ho : RealComplexGeneralLinearLieAction) (hP : GelfandTracePolynomial) (hN : PrincipalSeriesNonzero) (F : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) (τ : K →+* ℂ)
    (hc : (InfinitePlace.mk τ).IsComplex) (j : GL (Fin N) ℂ →* AutomorphicRepresentationsGL.GA K (Fin N)) (s : ℂ) (hs : s = I ∨ s = -I)
    (hsm : SmJ j F)
    (hgt : ∀ k : ℕ, gelfandInvariantTrace (eH (if τ = (InfinitePlace.mk τ).embedding then -I else I) (AutomorphicRepresentationsGL.jC ⟨_, hc⟩)) k F =
      gelfandInvariantTrace (eH s j) k F)
    (x : Fin N → ℂ) (heig : ∀ k : Fin (N + 1), gelfandInvariantTrace (eH s j) k F = PerelomovPopovSequence₂ (univ.val.map x) k • F) :
    HasGelfandEigenvalues F τ (univ.val.map fun a => x a - ((N : ℂ) - 1) / 2) := by
  unfold HasGelfandEigenvalues
  rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hc)]
  intro m
  have hsτ : (if τ = (InfinitePlace.mk τ).embedding then -I else I) = I ∨
      (if τ = (InfinitePlace.mk τ).embedding then -I else I) = -I := by
    split_ifs <;> simp
  obtain ⟨P, hPm⟩ := hP N m
  obtain ⟨f, hf, hne⟩ := hN N fun a => (0, x a - ((N : ℂ) - 1) / 2)
  have pe : ∀ t, gelfandInvariantTrace (eH (if τ = (InfinitePlace.mk τ).embedding then -I else I) (MonoidHom.id _)) t f =
      PerelomovPopovSequence₂ (univ.val.map x) t • f := fun t => by
    refine gelfandTrace_principalSeries_complex ho _ _ hsτ f hf _ ?_ t
    convert generatingIdentity_generatingSeries (univ.val.map x) using 2
    simp
  refine ⟨fun a => (0, x a - ((N : ℂ) - 1) / 2), ?_, f, hf, hne, PerelomovPopovSequence₂ (univ.val.map x) m, pe m, ?_⟩
  · split_ifs <;> simp [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Function.comp_def]
  · rw [hgt]
    have h1 := hPm _ j s hs F (fun k => PerelomovPopovSequence₂ (univ.val.map x) k) hsm heig
    have h2 := hPm _ (MonoidHom.id _) _ hsτ f (fun k => PerelomovPopovSequence₂ (univ.val.map x) k) (smJ_id_of_smoothG hf.1) (fun k => pe k)
    rw [pe m] at h2
    have h3 : PerelomovPopovSequence₂ (univ.val.map x) m = MvPolynomial.eval (fun k : Fin (N + 1) => PerelomovPopovSequence₂ (univ.val.map x) k) P := by
      obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
      have := congrFun h2 y
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hy this
    rw [h1, h3]
end TwistedTraceFormula.S.PerelomovPopovSeries
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
namespace GelfandWords
variable {n : ℕ} {H : Type} {Op : Fin n → Fin n → (H → ℂ) → (H → ℂ)} {S : (H → ℂ) → Prop}
def SmoothFunctionSpace (h : IsGeneralLinearLieAction Op S) : Submodule ℂ (H → ℂ) where
  carrier := {f | S f}
  add_mem' := fun {a b} ha hb => h.add a b ha hb
  zero_mem' := h.zero
  smul_mem' := fun c f hf => h.smul c f hf
def SmoothFunctionOperator (h : IsGeneralLinearLieAction Op S) (a b : Fin n) : Module.End ℂ (SmoothFunctionSpace h) where
  toFun f := ⟨Op a b f.1, h.cl a b f.1 f.2⟩
  map_add' f g := Subtype.ext (h.op_add₂ a b f.1 g.1 f.2 g.2)
  map_smul' c f := Subtype.ext (h.lsmul a b c f.1 f.2)
def SmoothOperatorMatrix (h : IsGeneralLinearLieAction Op S) : Matrix (Fin n) (Fin n) (Module.End ℂ (SmoothFunctionSpace h)) := Matrix.of (SmoothFunctionOperator h)
theorem rel_Ms (h : IsGeneralLinearLieAction Op S) : Rel (SmoothOperatorMatrix h) := fun a b c d => by
  ext1 f
  refine Subtype.ext ?_
  have := h.comm a b c d f.1 f.2
  simp only [SmoothOperatorMatrix, Matrix.of_apply, LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub]
  refine this.trans ?_
  split_ifs <;> simp [SmoothFunctionOperator]
theorem Ms_pow_apply_eq_pw (h : IsGeneralLinearLieAction Op S) (m : ℕ) (a b : Fin n) (f : SmoothFunctionSpace h) :
    (((SmoothOperatorMatrix h ^ m) a b f : SmoothFunctionSpace h) : H → ℂ) = pw Op m a b f.1 := by
  induction m generalizing a b with
  | zero =>
    by_cases c : a = b
    · simp [pw, c]
    · simp [pw, c]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, LinearMap.sum_apply]
    simp only [Submodule.coe_sum, pw, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ih c b]; rfl
theorem trace_Ms_pow_eq_gtr (h : IsGeneralLinearLieAction Op S) (m : ℕ) (f : SmoothFunctionSpace h) :
    ((trace (SmoothOperatorMatrix h ^ m) f : SmoothFunctionSpace h) : H → ℂ) = gelfandInvariantTrace Op m f.1 := by
  simp only [trace, Matrix.diag, LinearMap.sum_apply, Submodule.coe_sum, Ms_pow_apply_eq_pw, gelfandInvariantTrace]
end GelfandWords
theorem gtrPoly : GelfandTracePolynomial := by
  intro N m
  by_cases hN : N = 0
  · subst hN
    exact ⟨0, fun H _ j s _ f g _ _ => by
      rw [map_zero, zero_smul]; simp [gelfandInvariantTrace]⟩
  obtain ⟨P, hP⟩ := (GelfandWords.main hN m).1
  refine ⟨P, fun H _ j s hs f g hf he => ?_⟩
  have h := (opsRC N H).2 s j hs
  have h1 := hP (GelfandWords.SmoothFunctionSpace h) (GelfandWords.SmoothOperatorMatrix h) ⟨f, hf⟩ g (GelfandWords.rel_Ms h) fun k =>
    Subtype.ext ((GelfandWords.trace_Ms_pow_eq_gtr h k ⟨f, hf⟩).trans (he k))
  have h2 := congrArg Subtype.val h1
  rw [GelfandWords.trace_Ms_pow_eq_gtr] at h2
  exact h2
end TwistedTraceFormula.S
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointSpectrumDistanceBound

theorem gen (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : Type) [Fintype ι] (𝒞 : Submodule ℂ H) (K : ι → H →L[ℂ] H) (hC : IsClosed (𝒞 : Set H))
    (hcn : ∀ i j, K i * K j = K j * K i ∧ K i * star (K j) = star (K j) * K i)
    (h1 : ∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) (h2 : ∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞)
    (u : H) (hu𝒞 : u ∈ 𝒞) (hu : ‖u‖ = 1) (x : ι → ℂ) : ∃ y : ι → ℂ,
    (∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ i, ‖K i v - y i • v‖ < ε) ∧ ∀ i, ‖y i - x i‖ ≤ ∑ j, ‖K j u - x j • u‖ := by
  classical
  haveI : CompleteSpace 𝒞 := hC.completeSpace_coe
  let e := Fintype.equivFin ι
  let Kr : ι → 𝒞 →L[ℂ] 𝒞 := fun i => ((K i).comp 𝒞.subtypeL).codRestrict 𝒞 fun c => h1 i c c.2
  let Sr : ι → 𝒞 →L[ℂ] 𝒞 := fun i => ((star (K i)).comp 𝒞.subtypeL).codRestrict 𝒞 fun c => h2 i c c.2
  have hK : ∀ i (c : 𝒞), ((Kr i c : 𝒞) : H) = K i c := fun _ _ => rfl
  have hSc : ∀ i (c : 𝒞), ((Sr i c : 𝒞) : H) = star (K i) c := fun _ _ => rfl
  have hS : ∀ i, star (Kr i) = Sr i := by
    intro i
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro a b
    rw [Submodule.coe_inner, Submodule.coe_inner, hSc, hK, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  let N : Fin (Fintype.card ι) → 𝒞 →L[ℂ] 𝒞 := fun k => Kr (e.symm k)
  have hN : IsCommutingNormalFamily N := by
    intro i j
    constructor
    · ext c
      exact congrArg (fun T : H →L[ℂ] H => T (c : H)) (hcn (e.symm i) (e.symm j)).1
    · simp only [N, hS]
      ext c
      exact congrArg (fun T : H →L[ℂ] H => T (c : H)) (hcn (e.symm i) (e.symm j)).2
  obtain ⟨hcomp, -, hne, Ψ, hF⟩ := jointFunctionalCalculusExists_holds 𝒞 _ N hN
  let u' : 𝒞 := ⟨u, hu𝒞⟩
  have hu' : ‖u'‖ = 1 := hu
  haveI : Nontrivial 𝒞 := ⟨u', 0, fun h => by simp [h] at hu'⟩
  let x' : Fin (Fintype.card ι) → ℂ := fun k => x (e.symm k)
  obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn (hne inferInstance)
    (f := fun y => ‖y - x'‖) (continuous_id.sub continuous_const).norm.continuousOn
  have hsum : ∑ k, ‖N k u' - x' k • u'‖ = ∑ j, ‖K j u - x j • u‖ :=
    e.symm.sum_comp fun j => ‖K j u - x j • u‖
  have hr : 0 ≤ ∑ j, ‖K j u - x j • u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : ‖y₀ - x'‖ ≤ ∑ j, ‖K j u - x j • u‖ := by
    rcases (norm_nonneg (y₀ - x')).eq_or_lt with h0 | h0
    · rw [← h0]; exact hr
    · rw [← hsum]
      exact core hF x' _ h0 (fun y hy => hmin hy) u' hu'
  refine ⟨fun i => y₀ (e i), fun ε hε => ?_, fun i => ?_⟩
  · obtain ⟨v, hv, hres⟩ := hy₀ ε hε
    refine ⟨v, v.2, hv, ?_⟩
    have h3 : ∑ k, ‖N k v - y₀ k • v‖ = ∑ i, ‖K i v - y₀ (e i) • (v : H)‖ := by
      rw [← e.sum_comp]
      simp only [N, Equiv.symm_apply_apply]
      rfl
    rwa [← h3]
  · have h3 := norm_le_pi_norm (y₀ - x') (e i)
    have h4 : (y₀ - x') (e i) = y₀ (e i) - x i := by simp [x']
    rw [h4] at h3
    exact h3.trans hd

end JointSpectrumDistanceBound

theorem jointSpectrumPseudoEigenvector_holds : JointSpectrumPseudoEigenvector := by
  intro H _ _ _ ι _ 𝒞 K hC hcn h1 h2 u hu𝒞 hu x
  exact JointSpectrumDistanceBound.gen H ι 𝒞 K hC hcn h1 h2 u hu𝒞 hu x

end S
end TwistedTraceFormula
end
end
section
open WeakDual
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointSpectrumExtension
open JointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}

def dg (N : Fin m → H →L[ℂ] H) (k : Fin m) (c : ℂ) : Alg N := gen N k - algebraMap ℂ _ c

theorem shiftedOperator_apply₂ (N : Fin m → H →L[ℂ] H) (k : Fin m) (c : ℂ) (u : H) :
    (dg N k c : H →L[ℂ] H) u = N k u - c • u := by
  simp [dg, gen, Algebra.algebraMap_eq_smul_one]

theorem zero_spec (N : Fin m → H →L[ℂ] H) {ι : Type} [Fintype ι] (a : ι → Fin m) (y : ι → ℂ)
    (hx : ∀ ε > 0, ∃ u : H, ‖u‖ = 1 ∧ ∑ i, ‖N (a i) u - y i • u‖ < ε) :
    (0 : ℂ) ∈ spectrum ℂ (∑ i, star (dg N (a i) (y i)) * dg N (a i) (y i)) := by
  rw [spectrum.zero_mem_iff]
  intro h
  set t : Alg N := ∑ i, star (dg N (a i) (y i)) * dg N (a i) (y i) with ht
  obtain ⟨b, hb⟩ : ∃ b : Alg N, b * t = 1 := ⟨_, h.val_inv_mul⟩
  set C : ℝ := ∑ i, ‖(dg N (a i) (y i) : H →L[ℂ] H)‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  set B : ℝ := ‖(b : H →L[ℂ] H)‖ + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨u, hu, hs⟩ := hx (1 / (B * C)) (by positivity)
  have hbt : (b : H →L[ℂ] H) ((t : H →L[ℂ] H) u) = u := by
    have h1 : ((b * t : Alg N) : H →L[ℂ] H) = 1 := by rw [hb]; rfl
    exact congrArg (fun T : H →L[ℂ] H => T u) h1
  have htu : (t : H →L[ℂ] H) u =
      ∑ i, star (dg N (a i) (y i) : H →L[ℂ] H) ((dg N (a i) (y i) : H →L[ℂ] H) u) := by
    have h1 : (t : H →L[ℂ] H) =
        ∑ i, star (dg N (a i) (y i) : H →L[ℂ] H) * (dg N (a i) (y i) : H →L[ℂ] H) := by
      simp [ht]
    rw [h1]; simp
  have hnorm : ‖(t : H →L[ℂ] H) u‖ ≤ C * ∑ i, ‖N (a i) u - y i • u‖ := by
    rw [htu, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := (star (dg N (a i) (y i) : H →L[ℂ] H)).le_opNorm ((dg N (a i) (y i) : H →L[ℂ] H) u)
    rw [norm_star, shiftedOperator_apply₂] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2 := Finset.single_le_sum (f := fun i => ‖(dg N (a i) (y i) : H →L[ℂ] H)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have h3 : (1 : ℝ) ≤ B * (C * ∑ i, ‖N (a i) u - y i • u‖) := by
    have h4 := (b : H →L[ℂ] H).le_opNorm ((t : H →L[ℂ] H) u)
    rw [hbt, hu] at h4
    refine h4.trans (mul_le_mul (by linarith) hnorm (norm_nonneg _) hB0.le)
  have h5 : B * (C * ∑ i, ‖N (a i) u - y i • u‖) < B * (C * (1 / (B * C))) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs hC0) hB0
  have h6 : B * (C * (1 / (B * C))) = 1 := by field_simp
  linarith

theorem ext_core (N : Fin m → H →L[ℂ] H) [Fact (IsCommutingNormalFamily N)] {ι : Type} [Fintype ι] (a : ι → Fin m) (y : ι → ℂ)
    (hx : ∀ ε > 0, ∃ u : H, ‖u‖ = 1 ∧ ∑ i, ‖N (a i) u - y i • u‖ < ε) :
    ∃ w ∈ JointApproxPointSpectrum₂ N, ∀ i, w (a i) = y i := by
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 (zero_spec N a y hx)
  refine ⟨chiMap N χ, chi_mem N χ, fun i => ?_⟩
  have hc : ∀ c : ℂ, χ (algebraMap ℂ (Alg N) c) = c := fun c => AlgHomClass.commutes χ c
  have hd : ∀ i, χ (star (dg N (a i) (y i)) * dg N (a i) (y i)) =
      ((‖chiMap N χ (a i) - y i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have h1 : χ (dg N (a i) (y i)) = chiMap N χ (a i) - y i := by simp [dg, chiMap, hc]
    rw [map_mul, map_star, h1, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [map_sum] at hχ
  simp only [hd] at hχ
  have h2 : ∑ i, ‖chiMap N χ (a i) - y i‖ ^ 2 = 0 := by exact_mod_cast hχ
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h2 i (Finset.mem_univ i)
  have h4 : ‖chiMap N χ (a i) - y i‖ = 0 := by simpa using h3
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)
end JointSpectrumExtension

theorem jointSpectrumExtends₂ : JointSpectrumExtends := by
  intro H _ _ _ ι κ _ _ 𝒞 K hcl hcomm hinv hinv' y hy
  have : CompleteSpace 𝒞 := hcl.completeSpace_coe
  let e := Fintype.equivFin (ι ⊕ κ)
  let G : Fin (Fintype.card (ι ⊕ κ)) → H →L[ℂ] H := fun k => K (e.symm k)
  have hG : ∀ j, ∀ x ∈ 𝒞, G j x ∈ 𝒞 := fun j => hinv _
  have hG' : ∀ j, ∀ x ∈ 𝒞, star (G j) x ∈ 𝒞 := fun j => hinv' _
  let N := fun j => OperatorRestriction.res 𝒞 (G j) (hG j)
  have : Fact (IsCommutingNormalFamily N) := ⟨OperatorRestriction.commutingNormal_restrict_of_commute G hG hG' fun j j' => hcomm _ _⟩
  obtain ⟨w, hw, hwy⟩ := JointSpectrumExtension.ext_core N (fun i : ι => e (Sum.inl i)) y (by
    intro ε hε
    obtain ⟨v, hv, hv1, hs⟩ := hy ε hε
    refine ⟨⟨v, hv⟩, by simpa using hv1, lt_of_le_of_lt (le_of_eq ?_) hs⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Submodule.norm_coe]
    simp [N, G, OperatorRestriction.res_apply])
  refine ⟨fun j => w (e (Sum.inr j)), fun ε hε => ?_⟩
  obtain ⟨u, hu, hs⟩ := hw ε hε
  refine ⟨u, u.2, by simpa using hu, lt_of_le_of_lt (le_of_eq ?_) hs⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : Sum.elim y (fun j => w (e (Sum.inr j))) j = w (e j) := by
    rcases j with i | j
    · exact (hwy i).symm
    · rfl
  rw [hj, ← Submodule.norm_coe]
  simp [N, G, OperatorRestriction.res_apply]

end S
end TwistedTraceFormula
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
namespace PrincipalCongruenceNhdsBasis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IntegralGLSubgroup qv)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
theorem principalCongruenceSet_subset_subgroup {v : Pl K} {r e : ℕ} : LocalPrincipalCongruenceSet v r e ⊆ (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin r) e : Set (GLv (Fin r) v)) := by
  intro g hg
  have hc : SymplecticTransfer.Cong v e g.val := fun i j => by
    rw [Matrix.sub_apply, inv_pow]
    exact hg.2 i j
  have hK := SymplecticTransfer.mem_integralGLSubgroup.1 hg.1
  exact SymplecticTransfer.mem_principalCongruenceSubgroupGL.2 ⟨hc, hc.inv hK.2 (by simp)⟩
theorem exists_principalCongruenceSet_subset_nhds {v : Pl K} {r : ℕ} {U : Set (GLv (Fin r) v)} (hU : U ∈ 𝓝 1) : ∃ e, LocalPrincipalCongruenceSet v r e ⊆ U :=
  let ⟨m, h⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hU
  ⟨m, fun _ hg => h _ (principalCongruenceSet_subset_subgroup hg)⟩
end PrincipalCongruenceNhdsBasis
theorem levelE : LevelE := by
  intro E _ n J hJ
  classical
  have h : ∀ v, ∃ e, LocalPrincipalCongruenceSet v (n + 1) e ⊆ J v := fun v =>
    PrincipalCongruenceNhdsBasis.exists_principalCongruenceSet_subset_nhds ((hJ.1 v).1.mem_nhds (one_mem (J v)))
  choose f hf using h
  refine ⟨fun v => if J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)) then 0 else f v, hJ.2.subset fun v hv => ?_, fun v => ?_⟩
  · intro hc
    exact hv (if_pos hc)
  · by_cases hc : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))
    · simp only [if_pos hc]
      rw [hc]
      exact fun g hg => hg.1
    · simp only [if_neg hc]
      exact hf v
end TwistedTraceFormula.S
end
end
