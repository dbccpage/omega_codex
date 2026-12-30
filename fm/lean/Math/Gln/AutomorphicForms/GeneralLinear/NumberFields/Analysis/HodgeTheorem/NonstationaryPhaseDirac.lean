import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.AlgebraicOperators

open Filter Set Arakelov.Hodge Arakelov.Hodge.Ext Topology ComplexConjugate
open Complex (I)
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Pack
open Loc Ops
variable {n : ℕ} {X : Type} [TopologicalSpace X] {M : Kahler n X}

theorem split {V : Type} [AddCommGroup V] [Module ℂ V] (S : V → Prop) (A B : Module.End ℂ V) (c : Commute A B) (add : ∀ a b, S a → S b → S (a + b)) (z : S 0)
    (hA : ∀ a, S a → S (A a)) (h : ∀ a, S a → ∃ b b', S b ∧ S b' ∧ a = A b + B b') (r : ℕ) (a) (ha : S a) : ∃ b b', S b ∧ S b' ∧ a = (A ^ r) b + B b' := by
  have p (r : ℕ) (a) (ha : S a) : S ((A ^ r) a) := by
    induction r with
    | zero => exact ha
    | succ r ih => rw [pow_succ']; exact hA _ ih
  induction r with
  | zero => exact ⟨a, 0, ha, z, by simp⟩
  | succ r ih =>
    obtain ⟨b, b', h1, h2, rfl⟩ := ih
    obtain ⟨u, u', h3, h4, rfl⟩ := h b h1
    refine ⟨u, (A ^ r) u' + b', h3, add _ _ (p r _ h4) h2, ?_⟩
    have := congr($((c.pow_left r).eq) u')
    simp only [Module.End.mul_apply] at this
    simp [pow_succ, this, add_assoc]

def cl : Cov n →ₗ[ℂ] Module.End ℂ (Ext (E n)) where
  toFun w := LinearMap.mulLeft ℂ (ι w) - con w
  map_add' w w' := by ext a; simp [con, add_mul, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c w := by ext a; simp [con, smul_sub, Finset.smul_sum, smul_smul]

theorem cl_apply (w : Cov n) (a) : cl w a = ι w * a - con w a := rfl

theorem cl_cl (J : ExteriorInnerProductProperties n) (w : Cov n) (a) : cl w (cl w a) = -dot w w • a := by
  have : con w (con w a) = 0 := by
    have := congr($(J.anti w w) a)
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left two_ne_zero
  simp [cl_apply, mul_sub, ← mul_assoc, J.car, this]
  abel

theorem dirac {Q} (h : M.Dirac Q) {f} (hf : M.Fn f) (a : M.Ω) (x) : (Q (⟨_, hf⟩ * a)).1 x = f x • (Q a).1 x + cl (M.df f x) (a.1 x) := by
  rw [h, cl_apply, add_sub_assoc]

theorem smul_mem' {f} (hf : M.Fn f) {a} (ha : a ∈ M.Ω) : (fun x => f x • a x) ∈ M.Ω := congr_mem (mul_mem hf ha) fun x => by simp

theorem dirac' {Q} (h : M.Dirac Q) {f} (hf : M.Fn f) {a} (ha : a ∈ M.Ω) (k) (x) : (Q ⟨fun x => f x • a x, k⟩).1 x = f x • (Q ⟨a, ha⟩).1 x + cl (M.df f x) (a x) := by
  rw [← dirac h hf ⟨a, ha⟩, show (⟨_, k⟩ : M.Ω) = ⟨_, hf⟩ * ⟨a, ha⟩ by ext x; simp]

theorem lin {κ : Type} [Fintype κ] (c : κ → ℂ) {g : κ → X → ℂ} (hg : ∀ k, M.Fn (g k)) :
    M.Fn (fun x => ∑ k, c k * g k x) ∧ ∀ x, M.df (fun x => ∑ k, c k * g k x) x = ∑ k, c k • M.df (g k) x := by
  have e : (fun x => (∑ k, c k * g k x) • (1 : Ext (E n))) = (∑ k, c k • (⟨_, hg k⟩ : M.Ω)).1 := by
    ext x; simp [Finset.sum_smul, smul_smul]
  have h : M.Fn (fun x => ∑ k, c k * g k x) := by rw [Kahler.Fn, e]; exact Subtype.prop _
  refine ⟨h, fun x => ι_inj ?_⟩
  rw [← Loc.d_fn h, show (⟨_, h⟩ : M.Ω) = _ from Subtype.ext e]
  simp [Loc.d_fn]

variable {A : Type}

variable (M) in
inductive Fam (θ : X → ℝ) (ε p : A → X → ℂ) : (A → X → Ext (E n)) → Prop
  | base (b : M.Ω) : (∀ x, θ x ≠ 0 → b.1 x = 0) → Fam θ ε p fun m x => ε m x • b.1 x
  | add {u v} : Fam θ ε p u → Fam θ ε p v → Fam θ ε p fun m x => u m x + v m x
  | scal (c : A → ℂ) (C : ℝ) {u} : (∀ m, ‖c m‖ ≤ C) → Fam θ ε p u → Fam θ ε p fun m x => c m • u m x
  | inv {u} : Fam θ ε p u → Fam θ ε p fun m x => p m x • u m x

namespace Fam
variable {θ : X → ℝ} {ε p : A → X → ℂ} {u v : A → X → Ext (E n)}

theorem congr (h : Fam M θ ε p u) (e : ∀ m x, v m x = u m x) : Fam M θ ε p v := (funext₂ e : v = u) ▸ h

theorem zero : Fam M θ ε p fun _ _ => 0 := (base 0 fun _ _ => rfl).congr (by simp)

theorem neg (h : Fam M θ ε p u) : Fam M θ ε p fun m x => -u m x := (h.scal (fun _ => -1) 1 (by simp)).congr (by simp)

theorem vanish (h : Fam M θ ε p u) (m x) (hx : θ x ≠ 0) : u m x = 0 := by
  induction h <;> simp_all

theorem mem (hε : ∀ m, M.Fn (ε m)) (hp : ∀ m, M.Fn (p m)) (h : Fam M θ ε p u) (m) : u m ∈ M.Ω := by
  induction h with
  | base b => exact smul_mem' (hε m) b.2
  | add _ _ a b => exact add_mem a b
  | scal c _ _ _ a => exact SMulMemClass.smul_mem (c m) a
  | inv _ a => exact smul_mem' (hp m) a

theorem op (L : X → Module.End ℂ (Ext (E n))) (hL : ∀ b : M.Ω, (fun x => L x (b.1 x)) ∈ M.Ω) (h : Fam M θ ε p u) : Fam M θ ε p fun m x => L x (u m x) := by
  induction h with
  | base b h => exact (base ⟨_, hL b⟩ fun x hx => by simp [h x hx]).congr (by simp)
  | add _ _ a b => exact (a.add b).congr (by simp)
  | scal c C h _ a => exact (a.scal c C h).congr (by simp)
  | inv _ a => exact a.inv.congr (by simp)

theorem family_clifford_mul (L : M.Local) (O : M.Ops) {κ : Type} [Fintype κ] (c : κ → A → ℂ) (C : ℝ) (hc : ∀ k m, ‖c k m‖ ≤ C) {g : κ → X → ℂ} (hg : ∀ k, M.Fn (g k))
    (h : Fam M θ ε p u) : Fam M θ ε p fun m x => cl (∑ k, c k m • M.df (g k) x) (u m x) := by
  have i k : (fun x => ι (M.df (g k) x)) ∈ M.Ω := congr_mem (M.D ⟨_, hg k⟩).2 fun x => (L.d_fn _ x).symm
  have := Finset.sum_induction (s := Finset.univ) (fun k m x => c k m • cl (M.df (g k) x) (u m x)) (Fam M θ ε p) (fun _ _ => add) zero fun k _ =>
    (h.op (fun x => cl (M.df (g k) x)) fun b => sub_mem (mul_mem (i k) b.2) (O.con_mem _ b (i k))).scal (c k) C (hc k)
  exact this.congr (by simp [LinearMap.sum_apply])

theorem deriv {Q} (hQ : M.Dirac Q) (hθ : M.Fn (θ ·)) (hε : ∀ m, M.Fn (ε m)) (hp : ∀ m, M.Fn (p m)) (ξ : A → X → Cov n) (hξ : ∀ m x, M.df (ε m) x = ε m x • ξ m x)
    (dp : ∀ u, Fam M θ ε p u → Fam M θ ε p fun m x => cl (M.df (p m) x) (u m x)) (h : Fam M θ ε p u) :
    ∀ k : ∀ m, u m ∈ M.Ω, Fam M θ ε p fun m x => (Q ⟨u m, k m⟩).1 x - cl (ξ m x) (u m x) := by
  induction h with
  | base b h =>
    refine fun k => (base (Q b) fun x hx => ?_).congr fun m x => by simp [dirac' hQ (hε m) b.2, hξ]
    have e : (⟨_, hθ⟩ * b : M.Ω) = 0 := by
      ext z; by_cases q : θ z = 0
      · simp [q]
      · simp [h z q]
    have := dirac hQ hθ b x
    rw [e, h x hx] at this
    simpa [hx] using this.symm
  | @add u v a b a' b' =>
    refine fun k => ((a' (a.mem hε hp)).add (b' (b.mem hε hp))).congr fun m x => ?_
    rw [show (⟨_, k m⟩ : M.Ω) = ⟨u m, a.mem hε hp m⟩ + ⟨v m, b.mem hε hp m⟩ from rfl, map_add, map_add]
    exact add_sub_add_comm ..
  | @scal c C u h a a' =>
    refine fun k => ((a' (a.mem hε hp)).scal c C h).congr fun m x => ?_
    rw [show (⟨_, k m⟩ : M.Ω) = c m • ⟨u m, a.mem hε hp m⟩ from rfl, map_smul, map_smul, smul_sub]
    rfl
  | inv a a' =>
    refine fun k => ((a' (a.mem hε hp)).inv.add (dp _ a)).congr fun m x => ?_
    rw [dirac' hQ (hp m) (a.mem hε hp m), map_smul, smul_sub]
    abel

theorem bound [CompactSpace X] (L : M.Local) (O : M.Ops) (hε : ∀ m x, ‖ε m x‖ ≤ 1) {P : ℝ} (hp : ∀ m x, ‖p m x‖ ≤ P) (h : Fam M θ ε p u) (h' : Fam M θ ε p v) :
    ∃ C, ∀ m x, ‖ip (u m x) (v m x)‖ ≤ C := by
  have mul {z w : ℂ} {P C : ℝ} (a : ‖z‖ ≤ P) (b : ‖w‖ ≤ C) : ‖z * w‖ ≤ P * C := norm_mul_le_of_le a b
  have r (z : ℂ) (a b : Ext (E n)) : ip a (z • b) = z * ip a b := (ipL a).map_smul z b
  have s (a b c : Ext (E n)) : ip a (b + c) = ip a b + ip a c := (ipL a).map_add b c
  induction h with
  | base b =>
    suffices ∃ C, ∀ m x, ‖ip (b.1 x) (v m x)‖ ≤ C from
      this.elim fun C h => ⟨1 * C, fun m x => by rw [formInner_smul_left_conj]; exact mul (by simpa using hε m x) (h m x)⟩
    induction h' with
    | base b' =>
      obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn (L.cont (O.innerProductMem b b')).continuousOn
      exact ⟨1 * C, fun m x => by rw [r]; exact mul (hε m x) (h x trivial)⟩
    | add _ _ a b => exact a.elim fun C a => b.elim fun C' b => ⟨C + C', fun m x => by rw [s]; exact norm_add_le_of_le (a m x) (b m x)⟩
    | scal c C h _ a => exact a.elim fun C' a => ⟨C * C', fun m x => by rw [r]; exact mul (h m) (a m x)⟩
    | inv _ a => exact a.elim fun C' a => ⟨P * C', fun m x => by rw [r]; exact mul (hp m x) (a m x)⟩
  | add _ _ a b => exact a.elim fun C a => b.elim fun C' b => ⟨C + C', fun m x => by rw [formInner_add_left]; exact norm_add_le_of_le (a m x) (b m x)⟩
  | scal c C h _ a => exact a.elim fun C' a => ⟨C * C', fun m x => by rw [formInner_smul_left_conj]; exact mul (by simpa using h m) (a m x)⟩
  | inv _ a => exact a.elim fun C' a => ⟨P * C', fun m x => by rw [formInner_smul_left_conj]; exact mul (by simpa using hp m x) (a m x)⟩

theorem main (J : ExteriorInnerProductProperties n) {Q} (hQ : M.Dirac Q) (hθ : M.Fn (θ ·)) (hε : ∀ m, M.Fn (ε m)) (hp : ∀ m, M.Fn (p m)) (ξ : A → X → Cov n) (hξ : ∀ m x, M.df (ε m) x = ε m x • ξ m x)
    (dp : ∀ u, Fam M θ ε p u → Fam M θ ε p fun m x => cl (M.df (p m) x) (u m x)) (h : A → ℂ) (hh : ∀ m, ‖h m‖ ≤ 1)
    (dξ : ∀ u, Fam M θ ε p u → Fam M θ ε p fun m x => cl (h m • ξ m x) (u m x))
    (inv : ∀ m x, θ x = 0 → p m x * (h m ^ 2 - dot (h m • ξ m x) (h m • ξ m x)) = 1) (r : ℕ) (a : A → M.Ω) (ha : Fam M θ ε p fun m => (a m).1) :
    ∃ b b' : A → M.Ω, (Fam M θ ε p fun m => (b m).1) ∧ (Fam M θ ε p fun m => (b' m).1) ∧ ∀ m, a m = h m ^ r • ((Q ^ r) (b m) + b' m) := by
  let S (a : A → M.Ω) := Fam M θ ε p fun m => (a m).1
  let H : Module.End ℂ (A → M.Ω) := .pi fun m => h m • .proj m
  let R : Module.End ℂ (A → M.Ω) := .pi fun m => h m • Q ∘ₗ .proj m
  have eH a m : H a m = h m • a m := rfl
  have eR a m : R a m = h m • Q (a m) := rfl
  have pH (r : ℕ) a m : (H ^ r) a m = h m ^ r • a m := by induction r <;> simp_all [pow_succ', mul_smul]
  have pR (r : ℕ) a m : (R ^ r) a m = h m ^ r • (Q ^ r) (a m) := by induction r <;> simp_all [pow_succ', mul_smul]
  have c : Commute R H := LinearMap.ext fun a => funext fun m => by simp [eH, eR]
  have D a (s : S a) := deriv hQ hθ hε hp ξ hξ dp s fun m => (a m).2
  have add a b : S a → S b → S (a + b) := Fam.add
  have s1 := split S R H c add zero (fun a s => (((D a s).scal h 1 hh).add (dξ _ s)).congr fun m x => by simp [eR, smul_sub]) (fun a s => ?_) r
  · obtain ⟨b', b, h1, h2, e⟩ := split S H (R ^ r) (c.pow_left r).symm add zero (fun a s => s.scal h 1 hh)
      (fun a s => let ⟨b, b', p, q, e⟩ := s1 a s; ⟨b', b, q, p, e.trans (add_comm ..)⟩) r a ha
    exact ⟨b, b', h2, h1, fun m => by rw [e, Pi.add_apply, pH, pR, smul_add, add_comm]⟩
  have f1 := (dξ _ s).inv
  have f2 := (s.inv.scal h 1 hh).add (D (fun m => ⟨_, f1.mem hε hp m⟩) f1).neg
  refine ⟨fun m => ⟨_, f1.mem hε hp m⟩, fun m => ⟨_, f2.mem hε hp m⟩, f1, f2, ?_⟩
  ext m x
  change _ = h m • _ + h m • (_ + -(_ - cl (ξ m x) (p m x • cl (h m • ξ m x) ((a m).1 x))))
  have e : h m • cl (ξ m x) (p m x • cl (h m • ξ m x) ((a m).1 x)) = p m x • -dot (h m • ξ m x) (h m • ξ m x) • (a m).1 x := by
    rw [← cl_cl J, ← LinearMap.smul_apply, ← map_smul, map_smul]
  rw [smul_add, neg_sub, smul_sub, e]
  by_cases q : θ x = 0
  · have := inv m x q
    have k : (a m).1 x = (p m x * (h m ^ 2 - dot (h m • ξ m x) (h m • ξ m x))) • (a m).1 x := by rw [this, one_smul]
    refine k.trans ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    module
  · simp [s.vanish m x q]

end Fam
end GeneralLinearForms.KahlerHodge.Pack
