import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open PadicHodge

namespace ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent
variable {T : Type} [CommRing T] {n : ℕ}

theorem tupleMatrix_conj : ∀ {N : ℕ} (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T)
    (D : Fin N → Matrix (Fin n) (Fin n) T) (l r : Fin (N + 1) → GL (Fin n) T),
    (∀ i : Fin N, (r (Fin.castSucc i)).val * D i = D i * (l i.succ).val) →
    tup (fun i => (l i)⁻¹.val * h i * (r i).val) D = (l 0)⁻¹.val * tup h D * (r (Fin.last N)).val
  | 0, h, D, l, r, _ => by
    unfold tup
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, mul_one, mul_one]
    rfl
  | N + 1, h, D, l, r, hc => by
    have ih : tup (fun i : Fin (N + 1) => (l i.succ)⁻¹.val * h i.succ * (r i.succ).val) (fun i => D i.succ) =
        (l (0 : Fin (N + 1)).succ)⁻¹.val * tup (fun i => h i.succ) (fun i => D i.succ) *
          (r (Fin.last N).succ).val :=
      tupleMatrix_conj (fun i => h i.succ) (fun i => D i.succ) (fun i => l i.succ) (fun i => r i.succ)
        (fun i => by
          show (r (Fin.castSucc i).succ).val * D i.succ = D i.succ * (l i.succ.succ).val
          rw [Fin.succ_castSucc]; exact hc i.succ)
    have split : ∀ g : Fin (N + 2) → Matrix (Fin n) (Fin n) T,
        tup g D = g 0 * D 0 * tup (fun i => g i.succ) (fun i => D i.succ) := by
      intro g
      simp only [tup, List.ofFn_succ, List.prod_cons, mul_assoc]
    have e : (r 0).val * D 0 * (l (0 : Fin (N + 1)).succ)⁻¹.val = D 0 := by
      have := hc 0
      rw [Fin.castSucc_zero] at this
      rw [this, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [split, split h, ih, Fin.succ_last]
    calc (l 0)⁻¹.val * h 0 * (r 0).val * D 0 *
          ((l (0 : Fin (N + 1)).succ)⁻¹.val * tup (fun i => h i.succ) (fun i => D i.succ) * (r (Fin.last (N + 1))).val)
        = (l 0)⁻¹.val * h 0 * ((r 0).val * D 0 * (l (0 : Fin (N + 1)).succ)⁻¹.val) *
          tup (fun i => h i.succ) (fun i => D i.succ) * (r (Fin.last (N + 1))).val := by simp only [mul_assoc]
      _ = _ := by rw [e]; simp only [mul_assoc]

theorem tupleMatrix_eq_inv_mul_mul_frobenius {V : Type} [CommRing V] [IsDomain V] {N : ℕ} (S : SpecialFibreDatum V n N) {h h' : S.Tp V}
    {c : S.J → GL (Fin n) V} {q q' : S.J → Fin N → GL (Fin n) V}
    (hq : ∀ ψ i, (q' ψ i).val * Dm n (S.d ψ i) (S.a i) = Dm n (S.d ψ i) (S.a i) * (q ψ i).val)
    (hh : ∀ ψ i, h' ψ i = ((Fin.cons (c ψ) (q ψ) : Fin (N + 1) → _) i)⁻¹ * h ψ i *
      (Fin.snoc (q' ψ) (Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))) : Fin (N + 1) → _) i)
    (ψ : S.J) :
    S.mat h' ψ = (c ψ)⁻¹.val * S.mat h ψ * (c (S.prev ψ)).val.map S.φ := by
  have key := tupleMatrix_conj (fun i => (h ψ i).val) (fun i => Dm n (S.d ψ i) (S.a i))
    (Fin.cons (c ψ) (q ψ)) (Fin.snoc (q' ψ) (Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))))
    (fun i => by simpa only [Fin.snoc_castSucc, Fin.cons_succ] using hq ψ i)
  unfold SpecialFibreDatum.mat
  simp only [hh, Units.val_mul]
  rw [key, Fin.cons_zero, Fin.snoc_last]
  rfl

end ArtinAllFieldsProofs.CauchyBinetTelescopingNilpotent
