import Mathlib
namespace AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
open Matrix
noncomputable section
structure as_S (K L : Type) [Field K] [Field L] [TopologicalSpace L] (n : ℕ) where
  κ : K →+* L
  th : Fin n → L
  D : Fin n → L → L
  cont : ∀ j, Continuous (D j)
  add : ∀ j x y, D j (x + y) = D j x + D j y
  mul : ∀ j x y, D j (x * y) = x * D j y + y * D j x
  cst : ∀ j c, D j (κ c) = 0
  auxiliaryDerivationDatum : ∀ j i, D j (th i) = if i = j then 1 else 0
variable {K L L' : Type} [Field K] [Field L] [TopologicalSpace L] [IsTopologicalRing L] [Field L'] [TopologicalSpace L']
  [IsTopologicalRing L'] {n : ℕ}
def as_θ (S : as_S K L n) (M : Matrix (Fin n) (Fin n) K) (j : Fin n) : L := ∑ l, S.κ (M j l) * S.th l
def as_D (S : as_S K L n) (v : Fin n → K) (x : L) : L := ∑ l, S.κ (v l) * S.D l x
variable (S : as_S K L n)
theorem as_D_cont (v : Fin n → K) : Continuous (as_D S v) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (S.cont j)
theorem as_D_add (v : Fin n → K) (x y : L) : as_D S v (x + y) = as_D S v x + as_D S v y := by
  simp only [as_D, S.add, mul_add, Finset.sum_add_distrib]
theorem as_D_mul (v : Fin n → K) (x y : L) : as_D S v (x * y) = x * as_D S v y + y * as_D S v x := by
  simp only [as_D, S.mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem as_D_κ (v : Fin n → K) (c : K) : as_D S v (S.κ c) = 0 := by
  simp only [as_D, S.cst, mul_zero, Finset.sum_const_zero]
theorem derivation_theta_eq_kappa_entry (M : Matrix (Fin n) (Fin n) K) (j l : Fin n) : S.D l (as_θ S M j) = S.κ (M j l) := by
  have := map_sum (AddMonoidHom.mk' (S.D l) (S.add l)) (fun i => S.κ (M j i) * S.th i) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at this
  rw [as_θ, this]
  simp only [S.mul, S.cst, S.auxiliaryDerivationDatum, mul_zero, add_zero, mul_ite, mul_one]
  simp
theorem as_D_θ (v : Fin n → K) (M : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    as_D S v (as_θ S M j) = S.κ ((M *ᵥ v) j) := by
  simp only [as_D, derivation_theta_eq_kappa_entry, Matrix.mulVec, dotProduct, map_sum, map_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _
theorem as_th (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (j : Fin n) :
    S.th j = ∑ a, S.κ (M⁻¹ j a) * as_θ S M a := by
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (Ne.isUnit hM)
  simp only [as_θ, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, h1, Matrix.one_apply]
  rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
def as_V (L' : Type) [Field L'] [TopologicalSpace L'] : Prop := ∀ (e : L →+* L') (δ : L → L'), Continuous δ →
  (∀ x y, δ (x + y) = δ x + δ y) → (∀ x y, δ (x * y) = e x * δ y + e y * δ x) → (∀ c, δ (S.κ c) = 0) →
  (∀ j, δ (S.th j) = 0) → ∀ x, δ x = 0
theorem as_chain (S : as_S K L 2) (T : as_S K L' 3) (hV : as_V S L') {M' : Matrix (Fin 2) (Fin 2) K} (hM' : M'.det ≠ 0) (e : L →+* L')
    (he : Continuous e) (heκ : ∀ c : K, e (S.κ c) = T.κ c) (v : Fin 3 → K) (u : Fin 2 → K)
    (h : ∀ a : Fin 2, as_D T v (e (as_θ S M' a)) = T.κ ((M' *ᵥ u) a)) (x : L) :
    as_D T v (e x) = e (as_D S u x) := by
  have ha : ∀ x y, as_D T v (e (x + y)) - e (as_D S u (x + y)) =
      as_D T v (e x) - e (as_D S u x) + (as_D T v (e y) - e (as_D S u y)) := fun x y => by
    rw [map_add, as_D_add, as_D_add, map_add]; ring
  have hm : ∀ x y, as_D T v (e (x * y)) - e (as_D S u (x * y)) =
      e x * (as_D T v (e y) - e (as_D S u y)) + e y * (as_D T v (e x) - e (as_D S u x)) := fun x y => by
    rw [map_mul, as_D_mul, as_D_mul, map_add, map_mul, map_mul]; ring
  have hκ : ∀ c, as_D T v (e (S.κ c)) - e (as_D S u (S.κ c)) = 0 := fun c => by
    rw [heκ, as_D_κ, as_D_κ, map_zero, sub_zero]
  refine sub_eq_zero.1 (hV e (fun x => as_D T v (e x) - e (as_D S u x))
    (((as_D_cont T v).comp he).sub (he.comp (as_D_cont S u))) ha hm hκ (fun j => ?_) x)
  have h0 : ∀ a : Fin 2, as_D T v (e (as_θ S M' a)) - e (as_D S u (as_θ S M' a)) = 0 := fun a => by
    rw [h, as_D_θ, heκ, sub_self]
  show as_D T v (e (S.th j)) - e (as_D S u (S.th j)) = 0
  rw [as_th S M' hM' j, Fin.sum_univ_two, ha, hm, hm, h0, h0, hκ, hκ]
  ring

theorem as_core (S : as_S K L 2) (T : as_S K L' 3) (hV : as_V S L') (hC : ∀ g : L, (∀ j, S.D j g = 0) → ∃ c, g = S.κ c)
    (M : Matrix (Fin 3) (Fin 3) K) (M' M'' : Matrix (Fin 2) (Fin 2) K) (e e'' : L →+* L') (r : Fin 2 → Fin 2 → L) (q : L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) (hM'' : M''.det ≠ 0)
    (he : Continuous e ∧ (∀ c, e (S.κ c) = T.κ c) ∧ ∀ a : Fin 2, e (as_θ S M' a) =
      ∑ j ∈ Finset.univ.filter (fun j => (![0, 0, 1] : Fin 3 → Fin 2) j = a), as_θ T M j)
    (he'' : Continuous e'' ∧ (∀ c, e'' (S.κ c) = T.κ c) ∧ ∀ a : Fin 2, e'' (as_θ S M'' a) =
      ∑ j ∈ Finset.univ.filter (fun j => (![0, 1, 1] : Fin 3 → Fin 2) j = a), as_θ T M j)
    (hr : (∀ j k, ∑ l, S.th l * S.D l (r j k) = - r j k) ∧ (∀ j, ∑ k, as_θ S M' k * r j k = 0) ∧
      ∀ k, ∑ j, as_θ S M' j * r j k = 0) (h02' : e (r 0 1) = e'' q) :
    ∃ h : K, ∀ j k, r j k = S.κ h * ((if j = k then (as_θ S M' j)⁻¹ else 0) - (as_θ S M' 0 + as_θ S M' 1)⁻¹) := by
  have inv : ∀ {n : ℕ} (N : Matrix (Fin n) (Fin n) K), N.det ≠ 0 → ∀ w : Fin n → K, ∃ v, N *ᵥ v = w :=
    fun N hN w => ⟨N⁻¹ *ᵥ w, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N (Ne.isUnit hN), Matrix.one_mulVec]⟩
  obtain ⟨v, hv⟩ := inv M hM ![0, 1, -1]
  obtain ⟨u, hu⟩ := inv M' hM' ![1, -1]
  have c1 := as_chain S T hV hM' e he.1 he.2.1 v u (fun a => by
    rw [he.2.2, hu, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases a <;> simp [as_D_add, as_D_θ, hv]) (r 0 1)
  have c2 := as_chain S T hV hM'' e'' he''.1 he''.2.1 v 0 (fun a => by
    rw [he''.2.2, Matrix.mulVec_zero, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases a <;> simp [as_D_add, as_D_θ, hv]) q
  have d1 : as_D S u (r 0 1) = 0 := by
    rw [h02', c2] at c1
    simp only [as_D, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at c1
    exact (map_eq_zero e).1 c1.symm
  have nz : ∀ a : Fin 2, ∃ w : Fin 2 → K, as_D S w (as_θ S M' a) = 1 ∧ as_D S w (as_θ S M' 0 + as_θ S M' 1) = 1 := fun a => by
    obtain ⟨w, hw⟩ := inv M' hM' (Pi.single a 1)
    refine ⟨w, by rw [as_D_θ, hw]; simp, ?_⟩
    rw [as_D_add, as_D_θ, as_D_θ, hw]
    fin_cases a <;> simp
  have D0 : ∀ w : Fin 2 → K, as_D S w (0 : L) = 0 := fun w => by simpa using as_D_κ S w 0
  have n0 : ∀ a : Fin 2, as_θ S M' a ≠ 0 := fun a h => by
    obtain ⟨w, hw, -⟩ := nz a
    rw [h, D0] at hw; exact zero_ne_one hw
  have ns : as_θ S M' 0 + as_θ S M' 1 ≠ 0 := fun h => by
    obtain ⟨w, -, hw⟩ := nz 0
    rw [h, D0] at hw; exact zero_ne_one hw
  set g := (as_θ S M' 0 + as_θ S M' 1) * r 0 1 with hg
  have g1 : S.κ (u 0) * S.D 0 g + S.κ (u 1) * S.D 1 g = 0 := by
    have : as_D S u g = 0 := by
      rw [hg, as_D_mul, d1, as_D_add, as_D_θ, as_D_θ, hu]; simp
    rwa [as_D, Fin.sum_univ_two] at this
  have g2 : S.th 0 * S.D 0 g + S.th 1 * S.D 1 g = 0 := by
    have h1 := hr.1 0 1
    rw [Fin.sum_univ_two] at h1
    rw [hg, S.mul, S.mul, S.add, S.add, derivation_theta_eq_kappa_entry, derivation_theta_eq_kappa_entry, derivation_theta_eq_kappa_entry, derivation_theta_eq_kappa_entry]
    have t0 : as_θ S M' 0 = _ := Fin.sum_univ_two _
    have t1 : as_θ S M' 1 = _ := Fin.sum_univ_two _
    linear_combination (as_θ S M' 0 + as_θ S M' 1) * h1 - r 0 1 * t0 - r 0 1 * t1
  have dt : S.κ (u 0) * S.th 1 + S.κ (-u 1) * S.th 0 ≠ 0 := fun h => by
    have a0 := congrArg (S.D 0) h
    have a1 := congrArg (S.D 1) h
    have z : ∀ l, S.D l 0 = 0 := fun l => by simpa using S.cst l 0
    simp only [S.add, S.mul, S.cst, S.auxiliaryDerivationDatum, z] at a0 a1
    have : u = 0 := by
      funext i
      fin_cases i
      · simpa using a1
      · simpa using a0
    rw [this, Matrix.mulVec_zero] at hu
    simpa using congrFun hu 0
  rw [map_neg] at dt
  obtain ⟨c, hc⟩ := hC g fun j => by
    apply mul_left_cancel₀ dt
    fin_cases j
    · show _ * S.D 0 g = _
      linear_combination S.th 1 * g1 - S.κ (u 1) * g2
    · show _ * S.D 1 g = _
      linear_combination S.κ (u 0) * g2 - S.th 0 * g1
  have r0 := hr.2.1 0
  have s0 := hr.2.2 0
  have s1 := hr.2.2 1
  rw [Fin.sum_univ_two] at r0 s0 s1
  have a0 := n0 0
  have a1 := n0 1
  have q01 : r 0 1 = S.κ c / (as_θ S M' 0 + as_θ S M' 1) := by
    rw [eq_div_iff ns, ← hc, hg, mul_comm]
  have q00 : r 0 0 = -(as_θ S M' 1 * r 0 1) / as_θ S M' 0 := by
    rw [eq_div_iff a0]; linear_combination r0
  have q11 : r 1 1 = -(as_θ S M' 0 * r 0 1) / as_θ S M' 1 := by
    rw [eq_div_iff a1]; linear_combination s1
  have q10 : r 1 0 = r 0 1 := mul_left_cancel₀ a1 (by linear_combination s0 - r0)
  refine ⟨-c, fun j k => ?_⟩
  fin_cases j <;> fin_cases k <;> simp only [map_neg, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [q00, q01, if_pos trivial]; field_simp; ring
  · rw [q01, if_neg (by decide)]; field_simp; ring
  · rw [q10, q01, if_neg (by decide)]; field_simp; ring
  · rw [q11, q01, if_pos trivial]; field_simp; ring
end
end AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
