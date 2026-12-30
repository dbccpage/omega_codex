import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.PlanarTensorNetwork
import Gln.ForMathlib.Circuit.Basic

open Finset
open Fintype (card)

namespace PlaneNet

open Circuit (propIndicator)

variable {D : Type} [Fintype D] {n q i j k : ℕ} {F G : List D → ℤ}

abbrev IsPlanarCount := IsPlanarContraction (D := D) (Set.range (propIndicator : Prop → ℤ))

namespace IsPlanarCount

theorem sum_append {p : ℕ} (h : IsPlanarCount n (q + p) F) :
    IsPlanarCount (n + p) q fun x => ∑ s : Fin p → D, F (x ++ .ofFn s) := by
  induction p generalizing n F with
  | zero => simpa using h
  | succ p ih =>
    have last : IsPlanarCount (n + 1) (q + p) fun y => ∑ a, F (y ++ [a]) :=
      h.step (j := 1) (j' := 0) (k := 0) (T := fun _ _ => propIndicator True) (by omega)
        (fun _ _ => Set.mem_range_self _)
        (by simp +contextual [← (Equiv.funUnique (Fin 1) D).symm.sum_comp])
    refine ((ih last).mono (by omega)).congr fun x _ => ?_
    rw [← (Fin.snocEquiv fun _ => D).sum_comp, Fintype.sum_prod_type_right]
    simp [List.ofFn_succ', -List.ofFn_succ]

theorem test (h : IsPlanarCount n (i + j + k) F) (hj : j ≠ 0 ∧ j ≤ 2) (p : D → D → Prop)
    (g : D → D → Fin j → D) (eq : ∀ x a b z, x.length = i →
      G (x ++ a :: b :: z) = propIndicator (p a b) * F (x ++ .ofFn (g a b) ++ z)) :
    IsPlanarCount (n + 1) (i + 2 + k) G := by
  refine h.step (T := fun m l => propIndicator (∃ a b, m = [a, b] ∧ l = .ofFn (g a b) ∧ p a b))
    (by omega) (fun _ _ => ⟨_, rfl⟩) fun x m z hx hm _ => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hm
  simp [eq x a b z hx, Circuit.propIndicator_and, mul_assoc, and_assoc]

variable [Inhabited D]

theorem insert_strand (h : IsPlanarCount n (q + 1) F) (r : ℕ → D → D → Prop) (hi : i ≤ q + 1) :
    IsPlanarCount (n + 1 + i) (q + 2) fun s =>
      propIndicator (∀ v < i, r v s[v]! s[i]!) * F (s.eraseIdx i) := by
  induction i with
  | zero =>
    rw [add_comm q] at h ⊢
    exact h.test (i := 0) (j := 1) (by omega) ⊤ (fun _ b => ![b]) (by simp +contextual)
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k, q = i + k := ⟨q - i, by omega⟩
    rw [add_right_comm i k 2] at ih ⊢
    refine (ih (by omega)).test (by omega) (r i) (fun a b => ![b, a]) ?_
    rintro x a b z rfl
    suffices propIndicator (∀ v < x.length + 1, r v (x ++ a :: b :: z)[v]! b) * F (x ++ a :: z) =
        propIndicator (r x.length a b) *
          (propIndicator (∀ v < x.length, r v (x ++ b :: a :: z)[v]! b) * F (x ++ a :: z)) by
      simpa [List.eraseIdx_append_of_length_le] using this
    have tests : (∀ v < x.length + 1, r v (x ++ a :: b :: z)[v]! b) ↔
        r x.length a b ∧ ∀ v < x.length, r v (x ++ b :: a :: z)[v]! b := by
      simp +contextual
        [Nat.forall_lt_succ_right, and_comm, List.getElem?_append_left, -Order.lt_add_one_iff]
    rw [tests, Circuit.propIndicator_and, mul_assoc]

theorem forall_pairs (r : ℕ → ℕ → D → D → Prop) (hq : 0 < q) :
    IsPlanarCount (q ^ 2) q fun s => propIndicator (∀ u < q, ∀ v < q, r u v s[u]! s[v]!) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 hq
  induction q with
  | zero => exact .single (by omega) fun _ => ⟨_, rfl⟩
  | succ q ih =>
    let last (u a b) := r u (q + 1) a b ∧ r (q + 1) u b a ∧ r (q + 1) (q + 1) b b
    refine (((ih q.succ_pos).insert_strand last le_rfl).mono (by lia)).congr fun s _ => ?_
    have kept : ∀ u < q + 1, (s.eraseIdx (q + 1))[u]! = s[u]! := by grind
    have tests : (∀ u < q + 1 + 1, ∀ v < q + 1 + 1, r u v s[u]! s[v]!) ↔
        (∀ u < q + 1, last u s[u]! s[q + 1]!) ∧ ∀ u < q + 1, ∀ v < q + 1, r u v s[u]! s[v]! :=
      ⟨by grind, fun h => by grind [h.1 0]⟩
    simp +contextual only [tests, Circuit.propIndicator_and, kept]

end IsPlanarCount

theorem exists_isPlanarCount_solutionCount [Inhabited D] {Λ W : Type} [Fintype W] [DecidableEq W]
    (hq : 0 < q) (ε : Fin q ≃ Λ) (r : Λ ⊕ W → Λ ⊕ W → D → D → Prop) :
    ∃ F, IsPlanarCount ((q + card W + 1) ^ 2) q F ∧
      ∀ x, F (.ofFn (x ∘ ε)) = Circuit.solutionCount r x := by
  let number := (Fintype.equivFin W).symm
  let e := finSumFinEquiv.symm.trans (ε.sumCongr number)
  have : NeZero (q + card W) := ⟨by omega⟩
  let r' (i j : ℕ) := r (e (.ofNat _ i)) (e (.ofNat _ j))
  let Passes (z : List D) := ∀ i < q + card W, ∀ j < q + card W, r' i j z[i]! z[j]!
  have passes (z) : Passes (.ofFn (z ∘ e)) ↔ ∀ u v, r u v (z u) (z v) := by
    rw [e.surjective.forall₂]
    simp +contextual [Passes, r', Fin.forall_iff, Fin.ofNat, Nat.mod_eq_of_lt]
  have joined (x s) : .ofFn (x ∘ ε) ++ .ofFn (s ∘ number) =
      List.ofFn (Sum.elim x s ∘ e : _ → D) := by
    rw [← List.ofFn_fin_append]
    exact congrArg _ (funext (Fin.addCases (by simp [e]) (by simp [e])))
  have grid : IsPlanarCount ((q + card W) ^ 2 + card W) q fun x =>
      ∑ s : Fin (card W) → D, propIndicator (Passes (x ++ .ofFn s)) :=
        (IsPlanarCount.forall_pairs r' (by omega)).sum_append
  refine ⟨_, grid.mono (by lia), fun x => ?_⟩
  exact .symm (Fintype.sum_bijective _ number.bijective.comp_right _ _
    fun s => by rw [joined, passes])

end PlaneNet
