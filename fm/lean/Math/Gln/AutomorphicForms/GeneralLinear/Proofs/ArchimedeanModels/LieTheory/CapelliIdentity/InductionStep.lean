import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.CapelliIdentity.NormalOrdering

open Equiv

namespace GeneralLinearForms.Proofs₂.CapelliInductionStep
open GeneralLinearForms.ArchimedeanModels
variable {R : Type} [Ring R] {n : ℕ}

theorem sl {ι : Type} [Fintype ι] (a : ι → ℤ) (p : ι → R) (g : ι → Fin n → R) : ∀ l : List (Fin n),
    ∑ σ, a σ • (p σ * (l.map (g σ)).sum) = (l.map fun b => ∑ σ, a σ • (p σ * g σ b)).sum
  | [] => by simp
  | b :: l => by
    simp only [List.map_cons, List.sum_cons, mul_add, smul_add, Finset.sum_add_distrib, sl a p g l]

theorem one (h0 : NormalOrderedProductCommutation) (x d : Fin n → Fin n → R) (hW : Wey x d) (l : List (Fin n)) (c : Fin n)
    (hl : l.Nodup) (σ : Perm (Fin n)) :
    PolarisationOperator x d (σ c) c * nrm d (fun b k => x k (σ b)) l 1 = nrm d (fun b k => x k (σ b)) (c :: l) 1 +
      (l.map fun b => if σ b = c then
        nrm d (Function.update (fun b k => x k (σ b)) b fun k => x k (σ c)) l 1 else 0).sum := by
  obtain ⟨hx, hd, hc⟩ := hW
  have h := h0 R n d (fun b k => x k (σ b)) (fun k => x k (σ c)) σ c hd (fun b k k' => hx _ _ _ _)
    (fun i j b k => by rw [hc]; simp only [eq_comm]) l 1 hl
  simp only [PolarisationOperator, Finset.sum_mul, mul_assoc]
  rw [h]
  rfl

theorem upd (x d : Fin n → Fin n → R) (l : List (Fin n)) (c b : Fin n) (hc : c ∉ l)
    (σ : Perm (Fin n)) (D : R) :
    nrm d (Function.update (fun b k => x k (σ b)) b fun k => x k (σ c)) l D =
      nrm d (fun b' k => x k ((σ * swap c b) b')) l D := by
  refine CapelliNormalOrdering.nrm_congr d _ _ l D fun b' hb' => ?_
  have h1 : b' ≠ c := fun e => hc (e ▸ hb')
  by_cases h : b' = b
  · subst h; simp
  · simp [Function.update_of_ne h, swap_apply_of_ne_of_ne h1 h]

theorem tb (x d : Fin n → Fin n → R) (l : List (Fin n)) (c b : Fin n) (hc : c ∉ l) (hb : b ∈ l)
    (P : Perm (Fin n) → R) (hP : ∀ σ, P (σ * swap c b) = P σ) :
    ∑ σ : Perm (Fin n), (σ.sign : ℤ) • (P σ * if σ b = c then
        nrm d (Function.update (fun b k => x k (σ b)) b fun k => x k (σ c)) l 1 else 0) =
    - ∑ σ : Perm (Fin n), (σ.sign : ℤ) • (P σ * if σ c = c then
        nrm d (fun b k => x k (σ b)) l 1 else 0) := by
  have hne : c ≠ b := fun e => hc (e ▸ hb)
  rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight (swap c b))
    (fun σ : Perm (Fin n) => -((σ.sign : ℤ) • (P σ * if σ c = c then
        nrm d (fun b k => x k (σ b)) l 1 else 0)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, hP, upd x d l c b hc, Perm.sign_mul, Perm.sign_swap hne,
    Perm.mul_apply, swap_apply_left]
  split_ifs <;> simp

theorem main : NormalOrderedProductCommutation → CapelliOneColumnStep := by
  intro h0 R _ n x d hW l c P hn hP
  have hc : c ∉ l := (List.nodup_cons.1 hn).1
  have hl : l.Nodup := (List.nodup_cons.1 hn).2
  set S : R := ∑ σ : Perm (Fin n), (σ.sign : ℤ) • (P σ * if σ c = c then
        nrm d (fun b k => x k (σ b)) l 1 else 0) with hS
  have A : ∑ σ : Perm (Fin n), (σ.sign : ℤ) • (P σ * (l.map fun b => if σ b = c then
        nrm d (Function.update (fun b k => x k (σ b)) b fun k => x k (σ c)) l 1 else 0).sum) =
      l.length • (-S) := by
    rw [sl, List.map_congr_left (g := fun _ => -S) fun b hb =>
      tb x d l c b hc hb P fun σ => hP σ b hb]
    simp
  have B : ∑ σ : Perm (Fin n), (σ.sign : ℤ) • (P σ * ((if σ c = c then (l.length : R) else 0) *
        nrm d (fun b k => x k (σ b)) l 1)) = l.length • S := by
    rw [hS, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · rw [← nsmul_eq_mul, mul_smul_comm, smul_comm]
    · simp
  simp only [add_mul, one h0 x d hW l c hl, mul_add, smul_add, Finset.sum_add_distrib]
  rw [A, B]
  simp

end GeneralLinearForms.Proofs₂.CapelliInductionStep
