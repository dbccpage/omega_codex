import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
namespace ArtinAllFields.Gal.GaloisPointDerivations
open Matrix
variable {n : ℕ} {k R : Type} [CommRing k] [Ring R] [Algebra k R] {i l : Fin (n + 1)}

theorem triangularAlgebraMul_zero_apply_self (x y : Mat n k) (i) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Fintype.sum_eq_single i fun m h => by rw [cst_zero, if_neg (by omega)]; simp]; simp
theorem triangularAlgebraMul_zero_of_adjacent (x y : Mat n k) (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l := by
  rw [orderMul_apply, Fintype.sum_eq_add i l (by omega) fun m h => by rw [cst_zero, if_neg (by omega)]; simp]; simp
theorem single_orderMul_apply (y : Mat n k) (i m a c) : triangularAlgebraMul 0 (single i m 1) y a c = if i = a then cst 0 i m c * y m c else 0 := by
  split_ifs with h <;> simp [orderMul_apply, single_apply, h]
theorem orderMul_single_apply (y : Mat n k) (l a c) : triangularAlgebraMul 0 y (single l l 1) a c = if l = c then y a l else 0 := by
  split_ifs with h <;> simp [orderMul_apply, single_apply, h]

def DerAt (π : R →ₗ[k] Mat n k) (i l : Fin (n + 1)) (D : R →ₗ[k] k) : Prop := ∀ u v, D (u * v) = π u i i * D v + D u * π v l l

variable {π : R →ₗ[k] Mat n k} (hm : ∀ u v, π (u * v) = triangularAlgebraMul 0 (π u) (π v)) (hs : Function.Surjective π)
include hm hs

theorem DerAt.own {D} (hD : DerAt π i l D) (ne : i ≠ l) (h0 : ∀ u, π u = 0 → D u = 0) :
    ∃ a c : k, (c = 0 ∨ i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) ∧ ∀ u, D u = a * (π u i i - π u l l) + c * π u i l := by
  choose e he using fun i l => hs (single i l 1)
  have H (u v) (h : π u = π v) : D u = D v := by simpa [h, sub_eq_zero] using h0 (u - v)
  have K (u) : π u i i * D (e l l) + D u + D (e i i) * π u l l = π u i l * D (e i l) := by
    have := H (e i i * (u * e l l)) (π u i l • e i l) (by ext a c; simp [hm, he, single_orderMul_apply, orderMul_single_apply, single_apply, ite_and])
    simpa [hD _ _, he, hm, triangularAlgebraMul_zero_apply_self] using this
  have K1 : D (e l l) + D (e i i) = 0 := by simpa [he, ne] using K (e i i)
  refine ⟨D (e i i), D (e i l), or_iff_not_imp_right.2 fun h => ?_, fun u => by linear_combination K u - π u i i * K1⟩
  obtain ⟨m, b⟩ : ∃ m : Fin (n + 1), m.1 = min i.1 l.1 + 1 := ⟨⟨min i.1 l.1 + 1, by omega⟩, rfl⟩
  rw [← H (e i m * e m l) _ (by
    ext a c; simp [hm, he, single_orderMul_apply, single_apply, ite_and]; split_ifs <;> first | rfl | exact cst_of_btw _ (by omega)), hD]
  simp [he, show m ≠ i by omega, show m ≠ l by omega]

theorem isolate {u} (hu : π u = 0) (i l) : ∃ v, π v = 0 ∧ ∀ a c D, DerAt π a c D → D v = if a = i ∧ c = l then D u else 0 := by
  choose e he using fun i => hs (single i i 1)
  refine ⟨e i * (u * e l), by simp [hm, hu], fun a c D hD => ?_⟩
  simp [hD _ _, hm, hu, he, single_apply, ite_and, eq_comm]; split_ifs <;> rfl

end ArtinAllFields.Gal.GaloisPointDerivations
