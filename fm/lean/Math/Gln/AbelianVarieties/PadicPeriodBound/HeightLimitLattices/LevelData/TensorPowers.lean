import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.FourierTruncation

open Finset Matrix
noncomputable section
namespace HeightLimitLattices.Dat
open MumfordTateTateForms
variable {n m k : ℕ} {S : Type} [CommRing S]

theorem tens_mul (g h : Matrix (Fin n) (Fin n) S) : tens m (g * h) = tens m g * tens m h := by
  ext w w'
  simp only [tens, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
theorem tens_one : tens m (1 : Matrix (Fin n) (Fin n) S) = 1 := by
  ext w w'
  simp [tens, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
theorem tens_smul (c : S) (g : Matrix (Fin n) (Fin n) S) : tens m (c • g) = c ^ m • tens m g := by
  ext w w'
  simp [tens, prod_mul_distrib]

def pairs (k n : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun w j := (w (finProdFinEquiv (0, j)), w (finProdFinEquiv (1, j)))
  invFun v l := ![(v (finProdFinEquiv.symm l).2).1, (v (finProdFinEquiv.symm l).2).2] (finProdFinEquiv.symm l).1
  left_inv w := by
    funext l
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv v := by
    funext j
    simp only [Equiv.symm_apply_apply]
    rfl
def pw (k : ℕ) (ψ : Matrix (Fin n) (Fin n) S) (w : Fin (2 * k) → Fin n) : S := ∏ j, ψ (pairs k n w j).1 (pairs k n w j).2

theorem sum_pairs (F : Fin k → Fin n × Fin n → S) : ∑ w, ∏ j, F j (pairs k n w j) = ∏ j, ∑ p, F j p := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact (pairs k n).sum_comp fun v => ∏ j, F j (v j)
theorem tensorPower_dotProduct_eq_one (ψ v : Matrix (Fin n) (Fin n) S) (h : ∑ p : Fin n × Fin n, ψ p.1 p.2 * v p.1 p.2 = 1) :
    pw k ψ ⬝ᵥ pw k v = 1 := by
  simp only [dotProduct, pw, ← prod_mul_distrib]
  rw [sum_pairs fun _ p => ψ p.1 p.2 * v p.1 p.2]
  simp [h]
theorem formPower_vecMul_tensorPower (ψ g : Matrix (Fin n) (Fin n) S) : pw k ψ ᵥ* tens (2 * k) g = pw k (gᵀ * ψ * g) := by
  funext w'
  have : ∀ w, tens (2 * k) g w w' = ∏ j, g (pairs k n w j).1 (pairs k n w' j).1 * g (pairs k n w j).2 (pairs k n w' j).2 := by
    intro w
    rw [tens, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type, Fin.prod_univ_two, ← prod_mul_distrib]
    rfl
  simp only [vecMul, dotProduct, pw, this, ← prod_mul_distrib]
  rw [sum_pairs fun j p => ψ p.1 p.2 * (g p.1 (pairs k n w' j).1 * g p.2 (pairs k n w' j).2)]
  refine prod_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, transpose_apply, sum_mul, Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem formPower_smul (c : S) (ψ : Matrix (Fin n) (Fin n) S) (w) : pw k (c • ψ) w = c ^ k * pw k ψ w := by
  simp [pw, prod_mul_distrib]
theorem formPower_intCast (ψ : Matrix (Fin n) (Fin n) ℤ) (w) : ((pw k ψ w : ℤ) : S) = pw k (ψ.map (Int.cast : ℤ → S)) w := by
  simp [pw]

theorem exists_prim (ψ : Matrix (Fin n) (Fin n) ℤ) (h : ψ ≠ 0) : ∃ (d : ℕ) (ψ' v : Matrix (Fin n) (Fin n) ℤ),
    d ≠ 0 ∧ ψ = (d : ℤ) • ψ' ∧ ∑ p : Fin n × Fin n, ψ' p.1 p.2 * v p.1 p.2 = 1 := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range fun p : Fin n × Fin n => ψ p.1 p.2))).principal
  rw [Ideal.submodule_span_eq, ← Int.span_natAbs] at hd
  have h1 : ∀ i j, ∃ y, ψ i j = (d.natAbs : ℤ) * y := fun i j =>
    Ideal.mem_span_singleton.1 (hd ▸ Ideal.subset_span ⟨(i, j), rfl⟩)
  choose y hy using h1
  have d0 : d.natAbs ≠ 0 := fun h0 => h (by ext i j; simp [hy, h0])
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hd ▸ Ideal.mem_span_singleton_self (d.natAbs : ℤ))
  refine ⟨d.natAbs, of y, of fun i j => c (i, j), d0, by ext i j; simp [hy], ?_⟩
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 d0) ?_
  rw [mul_one, mul_sum]
  refine (sum_congr rfl fun p _ => ?_).trans hc
  simp only [of_apply, hy]; ring

theorem cast_eq_zero {N d : ℕ} (hN : N ≠ 0) (hd : d ≠ 0) (x : ZMod (N * d)) (h : (d : ZMod (N * d)) * x = 0) :
    ZMod.castHom (dvd_mul_right N d) (ZMod N) x = 0 := by
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : (((y * d : ℤ)) : ZMod (N * d)) = 0 := by push_cast; exact (mul_comm _ _).trans h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_right (Int.natCast_ne_zero.2 hd)).1 this

section Count
variable {P V : Type} [Group P] [Fintype P] (a : P → V → V) (h1 : ∀ v, a 1 v = v)
  (hm : ∀ p q v, a (p * q) v = a p (a q v)) (e : V) (H : Finset P) (hH : ∀ p, p ∈ H ↔ a p e = e)
include h1 hm hH
theorem count₀ {Γ : Type} [Fintype Γ] (f : P → Γ) (hf : ∀ p q, f p = f q → a p e = a q e) :
    Fintype.card P ≤ Fintype.card Γ * H.card := by
  classical
  rw [mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _) _ fun b _ => ?_
  rcases (univ.filter fun p => f p = b).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · simp [h]
  refine card_le_card_of_injOn (fun p => q⁻¹ * p) (fun p hp => ?_) fun _ _ _ _ h => mul_left_cancel h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hp hq
  rw [mem_coe, hH, hm, hf p q (hp.trans hq.symm), ← hm, inv_mul_cancel, h1]
omit h1 in
theorem count₁ [DecidableEq P] {q : P} (hq : q ∉ H) : Fintype.card P ≤ 2 * Hᶜ.card := by
  have : H.card ≤ Hᶜ.card := card_le_card_of_injOn (fun p => q * p) (fun p hp => by
    rw [mem_coe, mem_compl, hH, hm, (hH p).1 hp, ← hH]; exact hq) fun _ _ _ _ h => mul_left_cancel h
  have := card_add_card_compl H
  omega
end Count

end HeightLimitLattices.Dat
