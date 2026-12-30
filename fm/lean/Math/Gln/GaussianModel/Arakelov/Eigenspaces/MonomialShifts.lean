import Gln.GaussianModel.Arakelov.Eigenspaces.RationalSubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Ruler)
open Fintype (card)
open scoped Nat
variable [Ground] [Plain] {J Λ ν γ α : Type} [Fintype J] [Fintype Λ] [DecidableEq Λ] [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype α]
  {S S' : Set Site} {ε : ℝ} {U : Ruler} {𝔖 : Scene J Λ U} (𝒟 : 𝔖.Descent ν S) (s : γ ↪ Site)

omit [Ground] [Plain] in
theorem neBot_bind {β : Type} (ℱ : ℕ → Filter β) [∀ n, (ℱ n).NeBot] : (atTop.bind ℱ).NeBot :=
  ⟨fun h => (eventually_bind.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ => eventually_const.1⟩

theorem IsSub.bind {κ : J → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] {ℱ : ℕ → Filter (∀ j, F →+* Matrix (κ j) (κ j) Ops)} {Y} (h : ∀ n, IsSub (ℱ n) Y) : IsSub (atTop.bind ℱ) Y :=
  fun ε p => eventually_bind.2 (.of_forall (h · ε p))

theorem exists_stride : ∃ n : τ → ℕ, ∀ q > 0, ∀ᶠ i in τ.𝒰, q ∣ n i ∧ n i * q ∣ τ.N i :=
  ⟨fun i => (Nat.findGreatest (fun m => m ! * m ! ∣ τ.N i) (τ.N i))!, fun q p => ((dvd ⟨q ! * q !, by positivity⟩).and (τ.tendsto_N.eventually_ge_atTop q)).mono fun i h =>
    have d := Nat.dvd_factorial p (Nat.le_findGreatest (P := fun m => m ! * m ! ∣ τ.N i) h.2 h.1)
    ⟨d, (mul_dvd_mul_left _ d).trans (Nat.findGreatest_spec (P := fun m => m ! * m ! ∣ τ.N i) h.2 h.1)⟩⟩

def stride : τ → ℕ := exists_stride.choose

open Fin.NatCast in
def rotation : Multiplicative (τ → γ → ℕ) →* ∀ i, Matrix (γ → Fin (τ.N i)) (γ → Fin (τ.N i)) Qbar where
  toFun m i := of fun p q => if (fun a => p a + (m.toAdd i a : ℕ)) = q then 1 else 0
  map_one' := by ext; simp [one_apply]
  map_mul' m n := by ext i p q; rw [Pi.mul_apply, mul_apply, Fintype.sum_eq_single fun a => p a + (m.toAdd i a : ℕ)] <;> simp [add_assoc]; grind

def shift (m : τ → γ → ℕ) : Arakelov.Legs τ Qbar := .ofMatrix s (rotation (.ofAdd m))

theorem size_of_boole {V : τ → Type} {f : ∀ i, Matrix (V i) (V i) Qbar} (h : ∀ i p q, f i p q = 0 ∨ f i p q = 1) : Entries (matrices.Size 0) f := .const (.const 1) h
theorem size_rotation (m : Multiplicative (τ → γ → ℕ)) : Entries (matrices.Size 0) (rotation m) := size_of_boole fun _ _ _ => (ite_eq_or_eq ..).symm

theorem lies_shift (m) : Lies (.range s) (admissibleSiteAction.op (shift s m)) := lies_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s ((size_rotation _).imp (·.adm)))
theorem mor_shift (m) : (toMap (admissibleSiteAction.op (shift s m))).Mor 0 fun _ => 0 := mor_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s (size_rotation _))

theorem exists_tower {Q : ℕ} (pos : 0 < Q) (H : ℕ) : ∃ p : (γ → Fin (H + 1)) → Ops, CompleteOrthogonalIdempotents p ∧ (∀ k, Lies (.range s) (p k) ∧ (toMap (p k)).Mor 0 fun _ => 0) ∧
    ∀ a, letI t := admissibleSiteAction.op (shift s fun i => Pi.single a (stride i / Q)); (∀ k, p (k + Pi.single a 1) * t = t * p k) ∧ ‖∑ k with k a = 0, p k‖ ≤ 1 / (H + 1) := by
  open Fin.NatCast in
  let level (i) (p : γ → Fin (τ.N i)) : γ → Fin (H + 1) := fun a => -(p a / (stride i / Q) : ℕ)
  let P (k i) := diagonal fun p => if level i p = k then (1 : Qbar) else 0
  have size (k) : Entries (matrices.Size 0) (P k) := size_of_boole fun _ _ _ => by simp only [P, diagonal_apply]; split_ifs <;> simp
  have mem {f} (h : Entries (matrices.Size 0) f) := Arakelov.Legs.ofMatrix_mem (S := .univ) s (h.imp (·.adm))
  let p (k) := admissibleSiteAction.op (.ofMatrix s (P k))
  have mul {f g} (a b) := (admissibleSiteAction.op_mul (@mem f a) (@mem g b)).symm.trans (congrArg _ (map_mul (Arakelov.Legs.ofMatrix s) ..).symm)
  have all : CompleteOrthogonalIdempotents p := ⟨OrthogonalIdempotents.iff_mul_eq.2 fun k l => (mul (size k) (size l)).trans (by
      rw [show P k * P l = if k = l then P k else 0 by split_ifs <;> ext <;> simp [P, diagonal_apply] <;> grind]; split_ifs <;> simp [p]),
    by rw [← admissibleSiteAction.op_sum fun k _ => mem (size k), ← map_sum, show ∑ k, P k = 1 by ext; simp [P, Matrix.sum_apply, diagonal_apply, one_apply]]; simp⟩
  refine ⟨p, all, fun k => ⟨lies_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s ((size k).imp (·.adm))), mor_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s (size k))⟩, fun a => ?_⟩
  set t := admissibleSiteAction.op (shift s fun i => Pi.single a (stride i / Q))
  have step (k) : p (k + Pi.single a 1) * t = t * p k := by
    refine (mul (size _) (size_rotation _)).trans (.trans (congrArg _ ((Arakelov.Legs.ofMatrix_eq s).2 ?_)) (mul (size_rotation _) (size k)).symm)
    filter_upwards [exists_stride.choose_spec Q pos, exists_stride.choose_spec _ H.succ_pos] with i x y
    have d : stride i / Q * (H + 1) ∣ τ.N i := (mul_dvd_mul_right (Nat.div_dvd_of_dvd x.1) _).trans y.2
    ext u v; simp only [Pi.mul_apply, P, diagonal_mul, mul_diagonal]; change _ * ite .. = ite .. * _
    rw [mul_ite, ite_mul _ 1 0 (ite ..)]; refine ite_congr rfl (fun e => ?_) (by simp)
    suffices level i u = level i v + Pi.single a 1 by simp [this]
    subst e; funext b
    obtain rfl | ne := eq_or_ne b a; swap; simp [level, ne]
    suffices k : ((u b + Fin.ofNat _ (stride i / Q)).1 / (stride i / Q)) % (H + 1) = (u b / (stride i / Q) + 1) % (H + 1) by
      replace k : Fin.ofNat (H + 1) _ = Fin.ofNat _ _ := Fin.ext k
      simp only [Fin.ofNat_eq_cast] at k; simp [level, k]
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d, Nat.mod_mul_right_div_self,
      Nat.add_div_right _ (Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd d) (τ.N_pos i))]
  have unit : t * admissibleSiteAction.op (shift s fun i => (τ.N i - 1) • Pi.single a (stride i / Q)) = 1 := (mul (size_rotation _) (size_rotation _)).trans <| by
    rw [← map_mul, show rotation _ = 1 from .trans (funext fun i => Matrix.ext fun _ _ => if_congr (iff_of_eq (congrArg (· = _) (funext fun b => congrArg _ (Fin.ext ?_)))) rfl rfl) rotation.map_one]
    · simp
    · change (_ + (τ.N i - 1) * _) % τ.N i = 0; rw [toAdd_ofAdd, ← one_add_mul, Nat.add_sub_cancel' (m := 1) (τ.N_pos i)]; simp
  let q (c) := ∑ k with k a = c, p k
  have le (c) : ‖q (c + 1)‖ ≤ ‖q c‖ := by
    rw [← mul_one (q _), ← unit, ← mul_assoc, show q (c + 1) * t = t * q c by
      simp only [q, Finset.sum_mul, Finset.mul_sum]; exact .symm (Finset.sum_equiv (.addRight (Pi.single a 1)) (by simp) (by simp [step]))]
    exact (Neumann.mul_le_left ..).trans (Neumann.mul_le_right ..)
  have sum (A : Finset _) : ‖∑ k ∈ A, p k‖ = ∑ k ∈ A, ‖p k‖ := by
    induction A using Finset.cons_induction with
    | empty => simp
    | cons k A m ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih, Neumann.add (all.idem k) all.isIdempotentElem_sum (all.mul_sum_of_notMem m) (by simp [Finset.sum_mul, all.mul_eq, m])]
  refine ⟨step, (le_div_iff₀' (by positivity)).2 ?_⟩
  have := Finset.card_nsmul_le_sum .univ (‖q ·‖) ‖q 0‖ fun c _ => le_trans (by simpa using le (.last H)) (Fin.antitone_iff_succ_le (f := (‖q ·‖)).2 (by simpa using le ·.castSucc) c.le_last)
  rw [Finset.sum_congr rfl fun _ _ => sum _, Finset.sum_fiberwise, ← sum, all.complete] at this; simpa using this

variable (𝔖 ν) in
def Scene.scalar : Ops →+* 𝔖.M ν := .pi fun _ => Matrix.scalar _

theorem Scene.scalar_apply (c j) : 𝔖.scalar ν c j = diagonal fun _ => c := rfl
theorem commute_scalar {x : 𝔖.M ν} {c : Ops} (h : ∀ j p q, Lies S (x j p q)) (k : Lies Sᶜ c) : Commute (𝔖.scalar ν c) x :=
  funext fun j => Matrix.ext fun p q => by simpa [Scene.scalar] using (commute (h j p q) k).eq.symm

namespace Scene.Light
variable {x : (𝔖.M ν)ˣ}

protected theorem commute (h : 𝔖.Light S ε x) {c : Ops} (k : Lies Sᶜ c) : Commute (𝔖.scalar ν c) x := by
  induction h with
  | of _ h => exact commute_scalar (h · · · |>.1) k
  | inv _ h => exact h.units_inv_right
  | mul _ _ a b => exact a.mul_right b
  | le _ _ h => exact h

theorem mono (h : 𝔖.Light S ε x) (l : S ⊆ S') : 𝔖.Light S' ε x := h.rec (fun p h => .of p (h · · · |>.imp_left (·.mono l))) (fun _ => inv) (fun _ _ => mul) fun _ l h => h.le l

theorem mor_one (j p q) : Lies S ((1 : 𝔖.M ν) j p q) ∧ (toMap ((1 : 𝔖.M ν) j p q)).Mor 0 fun _ => 0 := by
  rw [Pi.one_apply, one_apply]; split_ifs
  exacts [⟨.of_fixed smul_one, Lin.Map.mor_zero_iff.2 (by simpa using! Class.HasMap.one)⟩, ⟨.of_fixed smul_zero, Lin.Map.mor_zero_iff.2 (by simpa using! Class.HasMap.zero)⟩]

theorem exists_levels {p : α → Ops} (all : OrthogonalIdempotents p) (on : ∀ k, Lies Sᶜ (p k) ∧ Lies S' (p k) ∧ (toMap (p k)).Mor 0 fun _ => 0) (sub : S ⊆ S') {d : α → (𝔖.M ν)ˣ}
    (h : ∀ k, 𝔖.Light S ε (d k)) : ∃ v : (𝔖.M ν)ˣ, 𝔖.Light S' (card α * ε) v ∧ ∀ k, 𝔖.scalar ν (p k) * v = 𝔖.scalar ν (p k) * d k := by
  classical
  have one (k) {ε} {x : (𝔖.M ν)ˣ} (h : 𝔖.Light S ε x) : ∃ v : (𝔖.M ν)ˣ, 𝔖.Light S' ε v ∧ ∀ l, SemiconjBy (𝔖.scalar ν (p l)) v (if l = k then x else 1).1 := by
    induction h with
    | inv _ h => exact h.elim fun v h => ⟨_, h.1.inv, fun l => by convert (h.2 l).units_inv_right; split_ifs <;> simp⟩
    | mul _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro a b; exact ⟨_, a.mul b, fun l => by convert! (x l).mul_right (y l) using 1; split_ifs <;> simp⟩
    | le _ l h => exact h.imp fun _ => .imp_left (·.le l)
    | @of x D pos h =>
      have c (k) := commute_scalar (h · · · |>.1) (on k).1
      have e (l) := ((all.map (𝔖.scalar ν)).mul_eq l k : 𝔖.scalar ν (p l) * 𝔖.scalar ν (p k) = _)
      have inv (y : (𝔖.M ν)ˣ) (c : Commute (𝔖.scalar ν (p k)) y) : (1 + 𝔖.scalar ν (p k) * (y - 1)) * (1 + 𝔖.scalar ν (p k) * (y⁻¹.1 - 1)) = 1 := by
        rw [add_mul, mul_add (_ * _), (c.sub_right (.one_right _)).symm.mul_mul_mul_comm, ← map_mul, all.idem k]; simp [mul_sub, sub_mul]; abel
      refine ⟨⟨_, _, inv x (c k), inv x⁻¹ (c k).units_inv_right⟩, .of pos fun j a b => ?_, fun l => ?_⟩
      · have o := mor_one (𝔖 := 𝔖) (S := S') j a b
        have m := o.2.mono (fun _ => le_rfl) fun _ => pos
        convert_to Lies S' ((1 : 𝔖.M ν) j a b + p k * (x.1 j a b - (1 : 𝔖.M ν) j a b)) ∧ (toMap ((1 : 𝔖.M ν) j a b + p k * (x.1 j a b - (1 : 𝔖.M ν) j a b))).Mor 0 fun _ => D using 0
        · simp [Scene.scalar]
        exact ⟨(lying Ops S').add_mem o.1 (mul_mem (on k).2.1 (sub_mem ((h j a b).1.mono sub) o.1)), by simpa using! m.add (((h j a b).2.sub m).comp (on k).2.2)⟩
      · simp only [Function.comp] at e; simp only [SemiconjBy, mul_add, ← mul_assoc, e]; split_ifs <;> simp [mul_sub, (c l).eq]
  suffices ∀ A : Finset α, ∃ v : (𝔖.M ν)ˣ, 𝔖.Light S' (A.card * ε) v ∧ ∀ l, SemiconjBy (𝔖.scalar ν (p l)) v (if l ∈ A then d l else 1).1 from
    (this .univ).imp fun _ => .imp_right fun e k => (e k).eq.trans (by simpa using ((h k).commute (on k).1).eq.symm)
  intro A
  induction A using Finset.cons_induction with
  | empty => exact ⟨1, .le (.of le_rfl mor_one) (by simp), by simp⟩
  | cons k A m ih =>
    obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro ih (one k (h k))
    exact ⟨_, (a.mul b).le (by simp [m, add_mul]), fun l => by convert! (x l).mul_right (y l) using 1; by_cases l = k <;> simp [*]⟩
end Scene.Light

theorem Scene.IsLight.apply_eq {r} (h : 𝔖.IsLight (ν := ν) S ε r) {y : F} (k : Lies Sᶜ y) (j) : r j y = Matrix.scalar _ (toOps (actOp (𝔖.z j) y)) := by
  obtain ⟨x, l, h⟩ := h
  obtain ⟨u, on, -, e⟩ := h j
  replace k : Lies Sᶜ (toOps (actOp (𝔖.z j) y)) := by simpa
  exact (Pi.isUnit_iff.1 x.isUnit j).mul_right_cancel (by rw [e, (commute on k).eq, Units.mul_inv_cancel_right]; exact (congrFun (l.commute k) j).symm)

theorem Scene.IsLight.turn {r δ η} (h : 𝔖.IsLight (ν := ν) S δ r) {v : (𝔖.M ν)ˣ} (k : 𝔖.Light S' η v) (sub : S ⊆ S') (l : δ ≤ ε) (l' : η + δ ≤ ε) : 𝔖.IsLight S' ε (turn v r) := by
  obtain ⟨x, a, h⟩ := h
  refine ⟨v⁻¹ * x, (k.inv.mul (a.mono sub)).le l', fun j => ?_⟩
  obtain ⟨u, a, b, c⟩ := h j
  exact ⟨u, a.mono sub, b.mono le_rfl l, fun y => turn_mul (c y)⟩

theorem exists_fixed {c : Ops} (h : (toMap c).Mor 0 fun _ => 0) : ∃ y : F, toOps y = c ∧ ∀ z, actOp z y = y :=
  (exists_const (Lin.Map.mor_zero_iff.1 h)).elim fun _ h => ⟨_, h, (actOp_const · _)⟩

theorem Scene.Descent.scalar_mem {c : Ops} (k : Lies Sᶜ c) (h : (toMap c).Mor 0 fun _ => 0) : 𝔖.scalar ν c ∈ ops 𝒟.ℱ := fun ε p => by
  obtain ⟨y, e, fixed⟩ := exists_fixed h
  filter_upwards [𝒟.light ε p] with r h
  refine ⟨y, fun j => ?_⟩
  rw [h.apply_eq (y := y) (by simpa [← e] using k), fixed, e, Scene.scalar_apply, Matrix.scalar_apply, sub_self, mrank_zero]; exact p.le

theorem Scene.Descent.exists_shifts (on : .range 𝔖.legs ⊆ S) (off : .range s ⊆ Sᶜ) {Q : ℕ} (pos : 0 < Q) {T : γ → 𝔖.M ν} {A : (γ → ℕ) → (𝔖.M ν)ˣ} (lies : ∀ a j p q, Lies S (T a j p q))
    (next : ∀ a m, T a * A m = A (m + Pi.single a 1)) (lattice : ∀ m, ∀ ε > 0, ∃ d, 𝔖.Light (.range 𝔖.legs) ε d ∧ (d * A m).1 ∈ ops 𝒟.ℱ) :
    ∃ ℱ, Filter.NeBot ℱ ∧ (∀ ε > 0, ∀ᶠ r in ℱ, 𝔖.IsLight (S ∪ .range s) ε r) ∧ (∀ a, T a * 𝔖.scalar ν (admissibleSiteAction.op (shift s fun i => Pi.single a (stride i / Q))) ∈ ops ℱ) ∧
      ∀ Y : ∀ j, Submodule Ops _, (∀ c j, Lies (.range s) c → (Y j).map (𝔖.scalar ν c j).vecMulLinear ≤ Y j) → (∀ m, IsSub 𝒟.ℱ fun j => (Y j).map ((A m).1 j).vecMulLinear) → IsSub ℱ Y := by
  choose p all plain tower using exists_tower s pos
  choose d light mem using fun (H : ℕ) (k : γ → Fin (H + 1)) => lattice (k ·) (1 / (H + 1) / card (γ → Fin (H + 1))) (by positivity)
  replace light (H k) := (light H k).mono on
  have away (H k) := (plain H k).1.mono off
  choose v cheap hv using fun H => Light.exists_levels (all H).1 (S' := S ∪ .range s) (fun k => ⟨away H k, (plain H k).imp_left (·.mono (by simp))⟩) (by simp) (light H)
  have semi (H k) : SemiconjBy (𝔖.scalar ν (p H k)) (v H) (d H k) := (hv H k).trans ((light H k).commute (away H k))
  have sum (H) := ((all H).map (𝔖.scalar ν)).complete
  simp only [Function.comp_apply] at sum
  have level (H k) := 𝒟.scalar_mem (away H k) (plain H k).2
  have small {ε : ℝ} (p : 0 < ε) (C : ℝ) := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).eventually_le_const (u := ε) (by simpa))
  have := 𝒟.neBot
  refine ⟨atTop.bind fun H => 𝒟.ℱ.map (turn (v H)), neBot_bind _,
    fun ε pos => eventually_bind.2 ?_, fun a ε pos => eventually_bind.2 ?_, fun Y stable h => IsSub.bind fun H => by
      exact isSub_turn (sum H) (semi H) (level H) (mem H) (fun k j => stable _ j (plain H k).1) fun _ => h _⟩
  · filter_upwards [small (half_pos pos) 1] with H l
    rw [eventually_map]
    filter_upwards [𝒟.light _ (half_pos pos)] with r h
    refine h.turn (cheap H) (by simp) (by linarith) ?_
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]; linarith
  refine (eventually_all.2 fun j => small (half_pos pos) (card (𝔖.κ ν j))).mono fun H l => ?_
  have lt := (lies_shift s fun i => Pi.single a (stride i / Q)).mono off
  obtain ⟨step, thin⟩ := tower H a
  refine (eventually_turn (sum H) (semi H) (level H) (mem H) (𝒟.scalar_mem lt (mor_shift ..)) (fun k => ⟨commute_scalar (lies a) (away H k), (light H k).commute lt⟩)
    (s := {k | k a = 0}) ((add_right_surjective (Pi.single a 1)).forall.2 fun k ne => ⟨k, by rw [← map_mul, step, map_mul], ?_⟩) (half_pos pos)).mono fun r => .imp fun y h j => ?_
  · rw [next]; congr 2; funext b
    obtain rfl | n := eq_or_ne b a; swap; simp [n]
    simpa using (Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 fun h : k b = _ => by simp [h] at ne)).symm
  grw [h j, ← map_sum, Scene.scalar_apply, mrank_diagonal, thin, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, l j, add_halves]

end Arakelov.Eigen
