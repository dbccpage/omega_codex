import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.ConjugatesProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.AlternatingMatrices

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights

section
variable {P : Type} [Group P]

theorem mk_word {Q : Type} [CommGroup Q] (t : P →* Q) {d : ℕ} (y : Fin d → P) (a : Fin d → ℤ) :
    t (List.ofFn fun i => y i ^ a i).prod = ∏ i, t (y i) ^ a i := by
  rw [mk_map_prod, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => map_zpow _ _ _

theorem mk_zpow_sum {Z : Type} [CommGroup Z] (z : Z) {g : ℕ} (a : Fin g → ℤ) :
    z ^ (∑ l, a l) = ∏ l, z ^ a l := by
  induction g with
  | zero => simp
  | succ g ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, zpow_add, ih]

theorem mk_coll {Z : Type} [CommGroup Z] {g d : ℕ} (lam : Fin d → Fin d → Z) (c : Fin g → Fin d → Fin d → ℤ)
    (A : Fin d → Fin d → ℤ) : (∏ l, ∏ i, ∏ k, lam i k ^ c l i k) * ∏ i, ∏ k, lam i k ^ A i k =
      ∏ i, ∏ k, lam i k ^ (∑ l, c l i k + A i k) := by
  simp only [zpow_add, mk_zpow_sum, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_comm

theorem rel_prod_pow_mem_lowerCentralSeries_two {q g n d : ℕ} (hq : ∀ z : P, z ^ q = 1) (x : Fin n → P) (y : Fin d → P) (A : Fin d → Fin d → ℤ)
    (hA : (((List.ofFn x).prod : P) : P ⧸ mk_L P 2) =
      ((∏ i, ∏ k, mk_lam (Abelianization.of (y i)) (Abelianization.of (y k)) ^ A i k :
        Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2)) (a b : Fin g → Fin d → ℤ)
    (h : ∀ i j, ((A j i - A i j : ℤ) : ZMod q) = ((∑ l, (a l i * b l j - a l j * b l i) : ℤ) : ZMod q)) :
    rel (fun l => (List.ofFn fun i => y i ^ a l i).prod) (fun l => (List.ofFn fun i => y i ^ b l i).prod) x ∈
      mk_L P 2 := by
  have hm : ∀ (f : Fin g → P), ((List.ofFn f).prod : P ⧸ mk_L P 2) =
      (List.ofFn fun i => (f i : P ⧸ mk_L P 2)).prod := fun f => mk_map_prod (QuotientGroup.mk' _) f
  have e : ∀ α β : Fin g → P, (((List.ofFn fun l => α l * β l * (α l)⁻¹ * (β l)⁻¹).prod : P) : P ⧸ mk_L P 2) =
      ((∏ l, mk_lam (Abelianization.of (α l)) (Abelianization.of (β l)) : Subgroup.center (P ⧸ mk_L P 2)) :
        P ⧸ mk_L P 2) := fun α β => by
    rw [hm, mk_cen_prod]
    exact congrArg List.prod (congrArg List.ofFn (funext fun l => (mk_lam_of _ _).symm))
  rw [← QuotientGroup.eq_one_iff, rel, QuotientGroup.mk_mul, e, hA, ← Subgroup.coe_mul]
  simp only [mk_word, mk_lam_exp]
  rw [mk_coll, mk_sym (q := q) (fun i k => mk_lam (Abelianization.of (y i)) (Abelianization.of (y k))) (fun i k => mk_lam_pow hq _ _) (fun i => mk_lam_self _)
    (fun i k => mk_lam_swap _ _) (fun i k => ∑ l, a l i * b l k + A i k)]
  · rfl
  · intro i k
    have := h i k
    push_cast at this ⊢
    rw [Finset.sum_sub_distrib] at this
    linear_combination -this

variable {p : ℕ}

theorem heisenberg_apply_last_eq_zero {n' d : ℕ} (x u : Fin (n' + 1) → P) (y : Fin d → P) (A : Fin d → Fin d → ℤ)
    (hA : (((List.ofFn fun c => u c * x c * (u c)⁻¹).prod : P) : P ⧸ mk_L P 2) =
      ((∏ i, ∏ k, mk_lam (Abelianization.of (y i)) (Abelianization.of (y k)) ^ A i k :
        Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2))
    (K K' : P →* Multiplicative (ZMod p)) (μ : P → ZMod p)
    (hμ : ∀ v w, μ (v * w) = μ v + μ w + Multiplicative.toAdd (K v) * Multiplicative.toAdd (K' w))
    (h1 : ∀ c, K (x c) = 1) (h2 : ∀ c, K' (x c) = 1) (h3 : ∀ c : Fin n', μ (x c.castSucc) = 0)
    (h4 : ∀ j, ∑ i, Multiplicative.toAdd (K (y i)) * ((A j i - A i j : ℤ) : ZMod p) = 0) :
    μ (x (Fin.last n')) = 0 := by
  have hc : ∀ c, μ (u c * x c * (u c)⁻¹) = μ (x c) := fun c => by
    have e : u c * x c * (u c)⁻¹ = ⁅u c, x c⁆ * x c := by rw [commutatorElement_def]; group
    rw [e, hμ, mk_mu_comm K K' μ hμ, h1, h2, toAdd_one]
    ring
  have h := mk_heis K K' μ hμ y (fun c => u c * x c * (u c)⁻¹) A hA
    (fun c => by rw [map_mul, map_mul, h2, mul_one, map_inv, mul_inv_cancel]) (fun c => (hc _).trans (h3 c))
  rw [hc] at h
  rw [← h]
  have h5 : ∑ j, (∑ i, Multiplicative.toAdd (K (y i)) * ((A j i - A i j : ℤ) : ZMod p)) *
      Multiplicative.toAdd (K' (y j)) = 0 := Finset.sum_eq_zero fun j _ => by rw [h4, zero_mul]
  push_cast at h5
  simp only [Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib] at h5 ⊢
  rw [Finset.sum_comm (f := fun j i => Multiplicative.toAdd (K (y i)) * (A i j : ZMod p) *
    Multiplicative.toAdd (K' (y j)))] at h5
  rw [sub_eq_zero] at h5 ⊢
  refine Eq.trans ?_ (h5.symm.trans ?_) <;>
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end
end AbsoluteGrothendieck.CurveSurfaceGroup
