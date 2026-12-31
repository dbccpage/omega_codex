import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorAppend

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem foldl_mul (X : Model W p Sg) (κ : ℕ) (u : List Sg) (B : Module.End (PowerQuotientRing W p κ) (X.A κ)) :
    u.foldl (fun B d => X.T d κ * B) B = X.ModelWordOperator κ u * B := by
  induction u generalizing B with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih =>
    show u.foldl (fun B d => X.T d κ * B) (X.T d κ * B) =
      (u.foldl (fun B d => X.T d κ * B) (X.T d κ * 1)) * B
    rw [ih, ih, mul_one, mul_assoc]

theorem tw_append (X : Model W p Sg) (κ : ℕ) (u v : List Sg) :
    X.ModelWordOperator κ (u ++ v) = X.ModelWordOperator κ v * X.ModelWordOperator κ u := by
  show (u ++ v).foldl (fun B d => X.T d κ * B) 1 = _
  rw [List.foldl_append, foldl_mul]
  rfl

theorem tw_nil (X : Model W p Sg) (κ : ℕ) : X.ModelWordOperator κ [] = 1 := rfl

theorem tw_cons (X : Model W p Sg) (κ : ℕ) (d : Sg) (u : List Sg) :
    X.ModelWordOperator κ (d :: u) = X.ModelWordOperator κ u * X.T d κ := by
  have h := tw_append X κ [d] u
  simp only [List.singleton_append] at h
  rw [h]
  congr 1

theorem tw_mem (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ X.L κ, X.ModelWordOperator κ u x ∈ X.L κ := by
  induction u with
  | nil => intro x hx; simpa [tw_nil] using hx
  | cons d u ih =>
    intro x hx
    rw [tw_cons, Module.End.mul_apply]
    exact ih _ (hA.2.1 d κ x hx)

theorem ps_tw (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    ∀ x : X.A (κ + 1), X.ps κ (X.ModelWordOperator (κ + 1) u x) = X.ModelWordOperator κ u (X.ps κ x) := by
  induction u with
  | nil => intro x; simp [tw_nil]
  | cons d u ih =>
    intro x
    rw [tw_cons, tw_cons, Module.End.mul_apply, Module.End.mul_apply, ih, hA.2.2.2.2.1]

theorem ps_smul_mk (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (κ : ℕ) (w : W) (x : X.A (κ + 1)) :
    X.ps κ ((Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) w : PowerQuotientRing W p (κ + 1)) • x) =
      (Ideal.Quotient.mk (Ideal.span {p ^ κ}) w : PowerQuotientRing W p κ) • X.ps κ x := by
  rw [hA.2.2.2.1]
  rfl

def down (X : Model W p Sg) : ∀ n : ℕ, X.A (n + 1) →+ X.A 1
  | 0 => AddMonoidHom.id _
  | n + 1 => (down X n).comp (X.ps (n + 1))

theorem down_succ (X : Model W p Sg) (n : ℕ) (x : X.A (n + 1 + 1)) :
    down X (n + 1) x = down X n (X.ps (n + 1) x) := rfl

theorem down_tw (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (u : List Sg) :
    ∀ n (x : X.A (n + 1)), down X n (X.ModelWordOperator (n + 1) u x) = X.ModelWordOperator 1 u (down X n x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [down_succ, down_succ, ps_tw X hA, ih]

theorem down_smul (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (w : W) :
    ∀ n (x : X.A (n + 1)), down X n ((Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) w : PowerQuotientRing W p (n + 1)) • x) =
      (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) • down X n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [down_succ, down_succ, ps_smul_mk X hA, ih]

theorem tw_rep (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (κ : ℕ) (u : List Sg)
    (hid : ∀ x ∈ X.L κ, X.ModelWordOperator κ u (X.ModelWordOperator κ u x) = X.ModelWordOperator κ u x) :
    ∀ N, 1 ≤ N → ∀ x ∈ X.L κ, X.ModelWordOperator κ (List.replicate N u).flatten x = X.ModelWordOperator κ u x := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ n ih =>
    intro _ x hx
    rw [List.replicate_succ, List.flatten_cons, tw_append, Module.End.mul_apply]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [tw_nil]
    · rw [ih h0 _ (tw_mem X hA κ u x hx), hid x hx]

theorem tw_flatMap (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (κ : ℕ) {ι : Type} (u : ι → List Sg)
    (hid : ∀ j, ∀ x ∈ X.L κ, X.ModelWordOperator κ (u j) (X.ModelWordOperator κ (u j) x) = X.ModelWordOperator κ (u j) x) (N : ℕ) (hN : 1 ≤ N) :
    ∀ js : List ι, ∀ x ∈ X.L κ,
      X.ModelWordOperator κ (js.flatMap (fun j => (List.replicate N (u j)).flatten)) x = X.ModelWordOperator κ (js.flatMap u) x := by
  intro js
  induction js with
  | nil => intro x _; rfl
  | cons j js ih =>
    intro x hx
    rw [List.flatMap_cons, List.flatMap_cons, tw_append, tw_append, Module.End.mul_apply,
      Module.End.mul_apply, tw_rep X hA κ (u j) (hid j) N hN x hx]
    exact ih _ (tw_mem X hA κ _ x hx)

end WordOperatorAppend
end G
end PadicSections
