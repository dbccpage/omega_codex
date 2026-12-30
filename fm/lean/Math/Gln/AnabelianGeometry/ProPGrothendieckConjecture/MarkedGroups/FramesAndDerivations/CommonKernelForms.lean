import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
theorem exists_mul_eq_sum_of_vanish_common_kernel {A V ι : Type} [CommRing A] [IsDomain A] [AddCommGroup V] [Module A V] (ψ : ι → V →ₗ[A] A) (φ : V →ₗ[A] A) (S : Finset ι) (W : Submodule A V)
    (h : ∀ v ∈ W, (∀ i ∈ S, ψ i v = 0) → φ v = 0) : ∃ s ≠ 0, ∃ z : ι → A, ∀ v ∈ W, s * φ v = ∑ i ∈ S, z i * ψ i v := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨1, one_ne_zero, 0, fun v m => by simp [h v m]⟩
  | insert j S e ih =>
    obtain ⟨s, s0, z, q⟩ := ih (W ⊓ (ψ j).ker) fun v m a => h v m.1 (Finset.forall_mem_insert .. |>.2 ⟨m.2, a⟩)
    have u (t r : A) (v) : ∑ i ∈ insert j S, Function.update (t • z) j r i * ψ i v = r * ψ j v + t * ∑ i ∈ S, z i * ψ i v := by
      rw [Finset.sum_insert e, Function.update_self, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m e), ← mul_assoc]; rfl)
    by_cases c : ∃ w ∈ W, ψ j w ≠ 0
    · obtain ⟨w, m, c⟩ := c
      refine ⟨ψ j w * s, mul_ne_zero c s0, Function.update (ψ j w • z) j (s * φ w - ∑ i ∈ S, z i * ψ i w), fun v m' => ?_⟩
      have := q (ψ j w • v - ψ j v • w) ⟨sub_mem (W.smul_mem _ m') (W.smul_mem _ m), by simp [mul_comm]⟩
      simp only [map_sub, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (z _), ← Finset.mul_sum] at this
      rw [u]; linear_combination this
    · refine ⟨s, s0, Function.update ((1 : A) • z) j 0, fun v m => ?_⟩
      rw [u, q v ⟨m, by_contra fun a => c ⟨v, m, a⟩⟩]; simp
theorem map_list_prod_eq_sum_of_pairwise {G A : Type} [Group G] [AddCommGroup A] (H K : Subgroup G) (β : G → A) (h : ∀ s t, s ∈ H ∨ t ∈ K → β (s * t) = β s + β t) (l : List G)
    (a : l.Pairwise fun s t => s ∈ H ∨ t ∈ K) : β l.prod = (l.map β).sum := by
  induction l with
  | nil => simpa using h 1 1 (.inl H.one_mem)
  | cons s l ih =>
    rw [List.pairwise_cons] at a
    rw [List.prod_cons, h s _ (or_iff_not_imp_left.2 fun e => K.list_prod_mem fun t m => (a.1 t m).resolve_left e), ih a.2, List.map_cons, List.sum_cons]
variable {G A n : Type} [Group G] [CommRing A] [Fintype n] [DecidableEq n] {ρ : G →* Matrix n n A} {D T : G → Matrix n n A} {b : G → A}
variable (ρ D T b)
abbrev duD : Prop := ∀ s t, D (s * t) = D s * ρ t + ρ s * D t
abbrev isCupTracePrimitive : Prop := ∀ s t, b (s * t) = b s + b t + (ρ s⁻¹ * D s * T t * ρ t⁻¹).trace
variable {ρ D T b}
theorem derivation_map_one₂ (d : duD ρ D) : D 1 = 0 := by simpa using d 1 1
theorem derivation_map_inv (d : duD ρ D) (q) : D q⁻¹ = -(ρ q⁻¹ * D q * ρ q⁻¹) := by
  have := congrArg (· * ρ q⁻¹) (d q⁻¹ q)
  simp only [inv_mul_cancel, derivation_map_one₂ d, zero_mul, add_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this
  rw [mul_assoc]; exact eq_neg_of_add_eq_zero_left this.symm
def derivationKernel (d : duD ρ D) : Subgroup G where
  carrier := {s | D s = 0}
  one_mem' := derivation_map_one₂ d
  mul_mem' := fun {s t} (a : _ = _) (c : _ = _) => show _ = _ by simp [d s t, a, c]
  inv_mem' := fun {s} (a : _ = _) => show _ = _ by simp [derivation_map_inv d, a]
theorem eq_zero_of_forall_trace_mul_eq_zero₂ {Y : Matrix n n A} (s t r : G) (h : ∀ U, (ρ s * U * ρ t * Y * ρ r).trace = 0) : Y = 0 := ext_iff_trace_mul_left.2 fun V => by
  have := h (ρ s⁻¹ * ρ r⁻¹ * V * ρ t⁻¹)
  rw [trace_mul_comm] at this
  simpa [← mul_assoc, ← map_mul, mul_assoc V] using this
theorem isCupTracePrimitive_map_mul (c : isCupTracePrimitive ρ D T b) (s t) (h : D s = 0 ∨ T t = 0) : b (s * t) = b s + b t := by
  rcases h with h | h <;> simp [c s t, h]
theorem cupTracePrimitive_inv (d : duD ρ D) (c : isCupTracePrimitive ρ D T b) {s} (h : D s = 0) : b s⁻¹ = -b s := by
  have := isCupTracePrimitive_map_mul c s s⁻¹ (.inl h)
  have e := isCupTracePrimitive_map_mul c 1 1 (.inl (derivation_map_one₂ d))
  rw [mul_inv_cancel] at this
  rw [one_mul] at e
  linear_combination -e - this
theorem isCupTracePrimitive_add_conj_inv (d : duD ρ D) (c : isCupTracePrimitive ρ D T b) (s) {t} (h : D t = 0) :
    b t + b (s * t * s⁻¹)⁻¹ = (ρ 1 * D s * ρ s⁻¹ * T (s * t * s⁻¹)⁻¹ * ρ (s * t * s⁻¹)).trace := by
  have e := c s⁻¹ (s * t * s⁻¹)⁻¹
  rw [show s⁻¹ * (s * t * s⁻¹)⁻¹ = t⁻¹ * s⁻¹ by group, isCupTracePrimitive_map_mul c _ _ (.inl ((derivationKernel d).inv_mem h)), cupTracePrimitive_inv d c h, derivation_map_inv d s, inv_inv, inv_inv] at e
  simp only [mul_neg, neg_mul, ← mul_assoc (ρ s), ← map_mul, mul_inv_cancel, trace_neg] at e
  linear_combination -e
theorem cupTracePrimitive_commutator_of_right (d : duD ρ D) (c : isCupTracePrimitive ρ D T b) (s) {t} (h : D t = 0) :
    b (s * t * s⁻¹ * t⁻¹)⁻¹ = (ρ 1 * D s * ρ s⁻¹ * T (s * t * s⁻¹)⁻¹ * ρ (s * t * s⁻¹)).trace := by
  rw [← isCupTracePrimitive_add_conj_inv d c s h, _root_.mul_inv_rev, inv_inv, isCupTracePrimitive_map_mul c _ _ (.inl h)]
theorem cupTracePrimitive_commutator_of_left (d : duD ρ D) (c : isCupTracePrimitive ρ D T b) {s t} (h : D s = 0) (h' : T (s * t * s⁻¹)⁻¹ = 0) :
    b (s * t * s⁻¹ * t⁻¹)⁻¹ = -(ρ t⁻¹ * D t * ρ 1 * T (s * t)⁻¹ * ρ (s * t)).trace := by
  have e := c t (s * t)⁻¹
  rw [show t * (s * t)⁻¹ = s⁻¹ by group, cupTracePrimitive_inv d c h, inv_inv] at e
  rw [_root_.mul_inv_rev, inv_inv, isCupTracePrimitive_map_mul c _ _ (.inr h'), _root_.mul_inv_rev, inv_inv, isCupTracePrimitive_map_mul c _ _ (.inl h), map_one, mul_one]
  linear_combination -e
variable {g k : ℕ} {α β : Fin g → G} {x : Fin (k + 1) → G} {ζ y : Fin k → G}
theorem sum_cupTracePrimitive_eq (w : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel α β (Fin.cons (x 0) y : Fin (k + 1) → G) = 1) (hy : ∀ i, y i = ζ i * x i.succ * (ζ i)⁻¹) (d : duD ρ D) (d' : duD ρ T) (c : isCupTracePrimitive ρ D T b) (h : ∀ i : Fin k, D (x i.succ) = 0)
    (κ : Fin g → G) (hκ : κ = fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) (h1 : ∀ ⦃i j⦄, i < j → T (y i) = 0 ∨ D (y j) = 0) (h2 : ∀ ⦃i j⦄, i < j → T (κ i) = 0 ∨ D (κ j) = 0) (h3 : ∀ i j, T (y i) = 0 ∨ D (κ j) = 0) :
    ∑ i, b (x i) = ∑ i, (ρ 1 * D (ζ i) * ρ (ζ i)⁻¹ * T (y i)⁻¹ * ρ (y i)).trace + ∑ i, b (κ i)⁻¹ := by
  have e := map_list_prod_eq_sum_of_pairwise (derivationKernel d') (derivationKernel d) (fun s => b s⁻¹) (fun s t a => by
    rw [_root_.mul_inv_rev, add_comm, isCupTracePrimitive_map_mul c _ _ (a.symm.imp (derivationKernel d).inv_mem (derivationKernel d').inv_mem)]) (List.ofFn y ++ List.ofFn κ)
    (List.pairwise_append.2 ⟨List.pairwise_ofFn.2 h1, List.pairwise_ofFn.2 h2, by simp only [List.forall_mem_ofFn_iff]; exact h3⟩)
  have e' : (List.ofFn y ++ List.ofFn κ).prod⁻¹ = x 0 := by
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, ← hκ, List.ofFn_succ, List.prod_cons, ← mul_assoc, mul_eq_one_comm, ← mul_assoc] at w
    rw [List.prod_append]
    exact inv_eq_of_mul_eq_one_right w
  simp only [e', List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp] at e
  simp only [Fin.sum_univ_succ, e, hy, ← isCupTracePrimitive_add_conj_inv d c _ (h _), Finset.sum_add_distrib]
  ring
theorem vanish_on_generators_of_pairToZero_key (w : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel α β (Fin.cons (x 0) y : Fin (k + 1) → G) = 1) (hy : ∀ i, y i = ζ i * x i.succ * (ζ i)⁻¹) (d' : duD ρ T)
    (h : ∀ (u v : Fin g → _) (U : Fin k → _), ∃ D, duD ρ D ∧ (∀ i, D (α i) = u i ∧ D (β i) = v i) ∧ (∀ i, D (ζ i) = U i ∧ D (x i.succ) = 0) ∧ PairToZeroRelLoops x ρ D T) : (∀ i, T (y i) = 0) ∧ ∀ i, T (α i) = 0 ∧ T (β i) = 0 := by
  have cm {E} (d : duD ρ E) {s t} (a : E s = 0) (c : E t = 0) : E (s * t * s⁻¹ * t⁻¹) = 0 := (derivationKernel d).mul_mem ((derivationKernel d).mul_mem ((derivationKernel d).mul_mem a c) ((derivationKernel d).inv_mem a)) ((derivationKernel d).inv_mem c)
  have k1 (i) : T (y i) = 0 := by
    induction i using WellFoundedLT.induction with | _ i ih => ?_
    refine (derivationKernel d').inv_mem_iff.1 (eq_zero_of_forall_trace_mul_eq_zero₂ (ρ := ρ) 1 (ζ i)⁻¹ (y i) fun U => ?_)
    obtain ⟨D, d, a, z, b, c, e⟩ := h 0 0 (Pi.single i U)
    rw [sum_cupTracePrimitive_eq w hy d d' c (fun j => (z j).2) _ rfl (fun j l r => (lt_or_ge j i).imp (ih j) fun r' => ?_) (fun _ j _ => .inr (cm d (a j).1 (a j).2)) fun _ j => .inr (cm d (a j).1 (a j).2),
      Finset.sum_eq_single i (fun j _ r => by simp [(z j).1, r]) (by simp), Finset.sum_eq_zero fun j _ => by simp only [cupTracePrimitive_commutator_of_right d c _ (a j).2, (a j).1]; simp] at e
    · simpa only [(z i).1, Pi.single_eq_same, add_zero] using e
    have : D (ζ l) = 0 := by rw [(z l).1, Pi.single_eq_of_ne (r'.trans_lt r).ne']
    rw [hy]
    exact (derivationKernel d).mul_mem ((derivationKernel d).mul_mem this (z l).2) ((derivationKernel d).inv_mem this)
  refine ⟨k1, fun i => ?_⟩
  induction i using WellFoundedLT.induction with | _ i ih => ?_
  have k2 (u v) : ∃ D b, duD ρ D ∧ isCupTracePrimitive ρ D T b ∧ D (α i) = u ∧ D (β i) = v ∧ b (α i * β i * (α i)⁻¹ * (β i)⁻¹)⁻¹ = 0 := by
    obtain ⟨D, d, a, z, b, c, e⟩ := h (Pi.single i u) (Pi.single i v) 0
    have a' (j) (r : j ≠ i) : D (α j) = 0 ∧ D (β j) = 0 := by simp [a j, r]
    rw [sum_cupTracePrimitive_eq w hy d d' c (fun j => (z j).2) _ rfl (fun j _ _ => .inl (k1 j)) (fun j l r => (lt_or_ge j i).imp (fun r' => cm d' (ih j r').1 (ih j r').2) fun r' =>
      cm d (a' l (r'.trans_lt r).ne').1 (a' l (r'.trans_lt r).ne').2) fun j _ => .inl (k1 j), Finset.sum_eq_zero fun j _ => by simp [(z j).1],
      Finset.sum_eq_single i (fun j _ r => by simp only [cupTracePrimitive_commutator_of_right d c _ (a' j r).2, (a' j r).1]; simp) (by simp), zero_add] at e
    exact ⟨D, b, d, c, by simp [a i], by simp [a i], e⟩
  have k3 : T (α i * β i * (α i)⁻¹)⁻¹ = 0 := eq_zero_of_forall_trace_mul_eq_zero₂ (ρ := ρ) 1 (α i)⁻¹ (α i * β i * (α i)⁻¹) fun U => by
    obtain ⟨D, b, d, c, rfl, a, e⟩ := k2 U 0
    rw [← cupTracePrimitive_commutator_of_right d c _ a, e]
  have k4 : T (α i * β i)⁻¹ = 0 := eq_zero_of_forall_trace_mul_eq_zero₂ (ρ := ρ) (β i)⁻¹ 1 (α i * β i) fun U => by
    obtain ⟨D, b, d, c, a, rfl, e⟩ := k2 0 U
    rw [← neg_eq_zero, ← cupTracePrimitive_commutator_of_left d c a k3, e]
  have k5 : α i ∈ derivationKernel d' := by simpa [mul_assoc] using (derivationKernel d').mul_mem k3 ((derivationKernel d').inv_mem k4)
  exact ⟨k5, show β i ∈ derivationKernel d' by simpa using (derivationKernel d').mul_mem ((derivationKernel d').inv_mem k5) ((derivationKernel d').inv_mem k4)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
