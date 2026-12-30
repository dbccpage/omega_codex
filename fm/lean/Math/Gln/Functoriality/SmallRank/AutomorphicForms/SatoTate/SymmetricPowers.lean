import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.GL3Pieri
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg SatoTateFromSymPowers

theorem sTS : SatoTateOfSymmetricPowers := by
  intro hP hPl hD hWT hWE _ F _ _ 𝒮 f π h2 hsat hdet hsym
  exact ⟨symCusp 𝒮 f h2 hsat hsym, satoTate_abs_of_symmetricPowers hP hPl hD hWT hWE 𝒮 f h2 hsat hdet hsym,
    satoTate_full_of_symmetric_powers hP hPl hD hWT 𝒮 f h2 hsat hdet hsym⟩

theorem satoTateTrichotomyGL2Reduction_holds : SatoTateTrichotomyGL2Reduction := by
  intro hEx hB hTri hST
  have tri : Trichotomy := by
    intro F _ _ hF f hn hU
    obtain ⟨𝒮⟩ := hEx F hF
    have hTe := 𝒮.tmp f (by omega) hU
    obtain ⟨π, hr, hd, hi⟩ := 𝒮.dn f hTe
    have h2 : 𝒮.rk π = 2 := hr.trans hn
    have hsat : ∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v) := by
      filter_upwards [hTe] with v ⟨a, ha, _⟩
      rw [hd v a ha]
      exact ha
    rcases hTri F 𝒮 π h2 with ⟨η, h1, hne, ht⟩ | ⟨⟨N, hN, hb⟩, hs⟩ | h3
    · left
      obtain ⟨g, hg, hgs, _⟩ := 𝒮.up η
      refine ⟨g, hg.trans h1, ?_, ?_⟩
      · intro hall
        have hTg : g.IsTemperedAtAlmostAllPlaces := by
          filter_upwards [hgs, 𝒮.card η] with v h3 h4
          exact ⟨_, h3, h4.2⟩
        obtain ⟨A, _, hAd, _⟩ := 𝒮.dn g hTg
        apply hne
        have : ({η} : Multiset 𝒮.C) = {𝒮.one} := by
          refine (hB F 𝒮).1 _ _ ?_
          filter_upwards [hgs, hall, 𝒮.one_sa] with v a b c
          have e1 := hAd v _ a
          have e2 := hAd v _ b
          simp only [Multiset.singleton_bind]
          rw [c, ← e2, e1]
        simpa using this
      · filter_upwards [hsat, hgs, 𝒮.card η, 𝒮.tensor_satake π η] with v a b c d
        obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (c.1.trans h1)
        refine ⟨_, z, a, hz ▸ b, ?_⟩
        rw [ht, hz, Multiset.singleton_bind] at d
        have d' : 𝒮.sa π v = (𝒮.sa π v).map (z * ·) := by
          conv_lhs => rw [d]
          simp only [tn, Multiset.map_singleton, Multiset.bind_singleton, mul_comm]
        exact d'.symm
    · right; left
      refine ⟨⟨N, hN, ?_⟩, fun τ s t hl => hs τ s t (hi τ _ hl)⟩
      filter_upwards [pair_ae 𝒮 h2, hsat, hb] with v ⟨α, β, hv, _, _⟩ h3 h4
      exact ⟨α, β, hv ▸ h3, h4 α β hv⟩
    · right; right
      exact hST F 𝒮 f π h2 hsat hd h3
  refine ⟨tri, ?_⟩
  intro F _ _ hF f hn hU hnd ⟨τ, s, t, hl, hne⟩
  rcases tri F hF f hn hU with h | ⟨_, h⟩ | h
  · exact absurd h hnd
  · exact absurd (h τ s t hl) hne
  · exact h

end CyclicBaseChange
end
end
section
open Finset
namespace CyclicBaseChange.SchurPieriGLThree
section
variable {R : Type*} [CommRing R]
def G (a b : ℕ) (X Y Z : R) : R := ∑ i ∈ Icc b (a + b), ∑ j ∈ Icc 0 b, ∑ k ∈ Icc j i,
  X ^ k * Y ^ (i + j - k) * Z ^ (a + 2 * b - (i + j))
def alt (a b : ℕ) (X Y Z : R) : R := X ^ (a + b + 2) * (Y ^ (b + 1) - Z ^ (b + 1)) -
  Y ^ (a + b + 2) * (X ^ (b + 1) - Z ^ (b + 1)) + Z ^ (a + b + 2) * (X ^ (b + 1) - Y ^ (b + 1))
def P (a b : ℕ) (X Z : R) : R := ∑ i ∈ Icc b (a + b), X ^ (i + 1) * Z ^ (a + b - i)
def Q (b : ℕ) (Y Z : R) : R := ∑ j ∈ Icc 0 b, Y ^ j * Z ^ (b - j)

lemma inner (X Y : R) {i j : ℕ} (h : j ≤ i) :
    (∑ k ∈ Icc j i, X ^ k * Y ^ (i + j - k)) * (X - Y) = X ^ (i + 1) * Y ^ j - X ^ j * Y ^ (i + 1) := by
  induction i, h using Nat.le_induction with
  | base =>
    have : j + j - j = j := by omega
    simp only [Icc_self, sum_singleton, this]; ring
  | succ i hi ih =>
    have e : ∑ k ∈ Icc j i, X ^ k * Y ^ (i + 1 + j - k) = Y * ∑ k ∈ Icc j i, X ^ k * Y ^ (i + j - k) := by
      rw [mul_sum]; apply sum_congr rfl; intro k hk
      have : i + 1 + j - k = (i + j - k) + 1 := by have := (mem_Icc.mp hk).2; omega
      rw [this]; ring
    have e2 : i + 1 + j - (i + 1) = j := by omega
    rw [sum_Icc_succ_top (by omega), e, e2]
    linear_combination Y * ih

lemma Q_mul (b : ℕ) (Y Z : R) : Q b Y Z * (Y - Z) = Y ^ (b + 1) - Z ^ (b + 1) := by
  have := inner Y Z (Nat.zero_le b)
  simpa [Q] using this

lemma P_mul (a b : ℕ) (X Z : R) : P a b X Z * (X - Z) = X ^ (b + 1) * (X ^ (a + 1) - Z ^ (a + 1)) := by
  induction a with
  | zero => simp [P]
  | succ a ih =>
    have e : ∑ i ∈ Icc b (a + b), X ^ (i + 1) * Z ^ (a + 1 + b - i) = Z * P a b X Z := by
      rw [P, mul_sum]; apply sum_congr rfl; intro k hk
      have : a + 1 + b - k = (a + b - k) + 1 := by have := (mem_Icc.mp hk).2; omega
      rw [this]; ring
    have e2 : a + 1 + b = a + b + 1 := by omega
    have e3 : P (a + 1) b X Z = ∑ i ∈ Icc b (a + b), X ^ (i + 1) * Z ^ (a + 1 + b - i) +
        X ^ (a + b + 1 + 1) := by
      rw [P, e2, sum_Icc_succ_top (by omega)]; simp
    rw [e3, e]
    linear_combination Z * ih

lemma G_sub (a b : ℕ) (X Y Z : R) :
    G a b X Y Z * (X - Y) = P a b X Z * Q b Y Z - P a b Y Z * Q b X Z := by
  rw [G, P, P, Q, Q, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl; intro i hi
  rw [← sum_sub_distrib, sum_mul]
  apply sum_congr rfl; intro j hj
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have e : ∀ k, X ^ k * Y ^ (i + j - k) * Z ^ (a + 2 * b - (i + j)) =
      (X ^ k * Y ^ (i + j - k)) * (Z ^ (a + b - i) * Z ^ (b - j)) := by
    intro k
    have : a + 2 * b - (i + j) = (a + b - i) + (b - j) := by omega
    rw [this, pow_add]
  simp only [e]
  rw [← sum_mul]
  linear_combination (Z ^ (a + b - i) * Z ^ (b - j)) * inner X Y (i := i) (j := j) (by omega)

theorem weyl (a b : ℕ) (X Y Z : R) :
    G a b X Y Z * ((X - Y) * (X - Z) * (Y - Z)) = alt a b X Y Z := by
  calc _ = (G a b X Y Z * (X - Y)) * (X - Z) * (Y - Z) := by ring
    _ = (P a b X Z * (X - Z)) * (Q b Y Z * (Y - Z)) - (P a b Y Z * (Y - Z)) * (Q b X Z * (X - Z)) := by
      rw [G_sub]; ring
    _ = _ := by rw [P_mul, P_mul, Q_mul, Q_mul, alt]; ring

lemma G_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (a b : ℕ) (X Y Z : S) :
    f (G a b X Y Z) = G a b (f X) (f Y) (f Z) := by
  simp [G, map_sum, map_mul, map_pow]
end

abbrev Pl := MvPolynomial (Fin 3) ℤ
noncomputable def x0 : Pl := MvPolynomial.X 0
noncomputable def x1 : Pl := MvPolynomial.X 1
noncomputable def x2 : Pl := MvPolynomial.X 2
noncomputable def V : Pl := (x0 - x1) * (x0 - x2) * (x1 - x2)

lemma V_ne : V ≠ 0 := by
  have h : ∀ i j : Fin 3, i ≠ j → (MvPolynomial.X i - MvPolynomial.X j : Pl) ≠ 0 := fun i j hij =>
    sub_ne_zero.mpr fun e => hij (MvPolynomial.X_injective e)
  exact mul_ne_zero (mul_ne_zero (h 0 1 (by decide)) (h 0 2 (by decide))) (h 1 2 (by decide))

lemma cancel {p q : Pl} (h : p * V = q * V) : p = q := mul_right_cancel₀ V_ne h

lemma wV (a b : ℕ) : G a b x0 x1 x2 * V = alt a b x0 x1 x2 := weyl a b x0 x1 x2

lemma pieriP (a b : ℕ) : (x0 + x1 + x2) * G a b x0 x1 x2 = G (a + 1) b x0 x1 x2 +
    (if a ≠ 0 then G (a - 1) (b + 1) x0 x1 x2 else 0) +
    (if b ≠ 0 then x0 * x1 * x2 * G a (b - 1) x0 x1 x2 else 0) := by
  apply cancel
  have hh : ∀ a b, alt a b x0 x1 x2 = x0 ^ (a + b + 2) * (x1 ^ (b + 1) - x2 ^ (b + 1)) -
      x1 ^ (a + b + 2) * (x0 ^ (b + 1) - x2 ^ (b + 1)) + x2 ^ (a + b + 2) * (x0 ^ (b + 1) - x1 ^ (b + 1)) :=
    fun _ _ => rfl
  rcases a with _ | a <;> rcases b with _ | b
  · rw [if_neg (by simp), if_neg (by simp)]
    have h0 := wV 0 0
    have h1 := wV 1 0
    rw [hh] at h0 h1
    linear_combination (x0 + x1 + x2) * h0 - h1
  · rw [if_neg (by simp), if_pos (by simp), Nat.add_sub_cancel]
    have h0 := wV 0 (b + 1)
    have h1 := wV 1 (b + 1)
    have h2 := wV 0 b
    rw [hh] at h0 h1 h2
    linear_combination (x0 + x1 + x2) * h0 - h1 - x0 * x1 * x2 * h2
  · rw [if_pos (by simp), if_neg (by simp), Nat.add_sub_cancel]
    have h0 := wV (a + 1) 0
    have h1 := wV (a + 1 + 1) 0
    have h2 := wV a (0 + 1)
    rw [hh] at h0 h1 h2
    linear_combination (x0 + x1 + x2) * h0 - h1 - h2
  · rw [if_pos (by simp), if_pos (by simp), Nat.add_sub_cancel, Nat.add_sub_cancel]
    have h0 := wV (a + 1) (b + 1)
    have h1 := wV (a + 1 + 1) (b + 1)
    have h2 := wV a (b + 1 + 1)
    have h3 := wV (a + 1) b
    rw [hh] at h0 h1 h2 h3
    linear_combination (x0 + x1 + x2) * h0 - h1 - h2 - x0 * x1 * x2 * h3

lemma schurPoly_swap_vars_zero_one (a b : ℕ) : G a b x1 x0 x2 = G a b x0 x1 x2 := by
  apply cancel
  have h := weyl a b x1 x0 x2
  have h2 := wV a b
  simp only [alt, V] at *
  linear_combination -h - h2

lemma schurPoly_swap_vars_one_two (a b : ℕ) : G a b x0 x2 x1 = G a b x0 x1 x2 := by
  apply cancel
  have h := weyl a b x0 x2 x1
  have h2 := wV a b
  simp only [alt, V] at *
  linear_combination -h - h2

lemma dualP (a b : ℕ) : G a b (x1 * x2) (x0 * x2) (x0 * x1) = (x0 * x1 * x2) ^ b * G b a x0 x1 x2 := by
  have hx : x0 * x1 * x2 ≠ 0 := by
    have h : ∀ i : Fin 3, (MvPolynomial.X i : Pl) ≠ 0 := fun i => MvPolynomial.X_ne_zero i
    exact mul_ne_zero (mul_ne_zero (h 0) (h 1)) (h 2)
  apply mul_right_cancel₀ hx
  apply cancel
  have h := weyl a b (x1 * x2) (x0 * x2) (x0 * x1)
  have h2 := wV b a
  simp only [alt, V] at *
  linear_combination -h - (x0 * x1 * x2) ^ (b + 1) * h2

lemma schur_zero_zero_poly : G 0 0 x0 x1 x2 = 1 := by
  apply cancel
  have h := wV 0 0
  simp only [alt, V] at *
  linear_combination h
lemma schur_one_zero_poly : G 1 0 x0 x1 x2 = x0 + x1 + x2 := by
  apply cancel
  have h := wV 1 0
  simp only [alt, V] at *
  linear_combination h
lemma schur_two_zero_poly : G 2 0 x0 x1 x2 = x0 * x0 + x0 * x1 + x0 * x2 + x1 * x1 + x1 * x2 + x2 * x2 := by
  apply cancel
  have h := wV 2 0
  simp only [alt, V] at *
  linear_combination h

end CyclicBaseChange.SchurPieriGLThree
end
section
open Finset
noncomputable section
namespace CyclicBaseChange.SchurPieriGLThree

section ring
variable {R : Type*} [CommRing R]
def ev (X Y Z : R) : Pl →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![X, Y, Z]
lemma ev0 (X Y Z : R) : ev X Y Z x0 = X := by simp [ev, x0]
lemma ev1 (X Y Z : R) : ev X Y Z x1 = Y := by simp [ev, x1]
lemma ev2 (X Y Z : R) : ev X Y Z x2 = Z := by simp [ev, x2]

lemma pieriR (a b : ℕ) (X Y Z : R) : (X + Y + Z) * G a b X Y Z = G (a + 1) b X Y Z +
    (if a ≠ 0 then G (a - 1) (b + 1) X Y Z else 0) +
    (if b ≠ 0 then X * Y * Z * G a (b - 1) X Y Z else 0) := by
  have := congrArg (ev X Y Z) (pieriP a b)
  simpa only [map_mul, map_add, G_map, ev0, ev1, ev2, apply_ite (ev X Y Z), map_zero] using this
lemma schurPoly_swap_first_second (a b : ℕ) (X Y Z : R) : G a b Y X Z = G a b X Y Z := by
  have := congrArg (ev X Y Z) (schurPoly_swap_vars_zero_one a b)
  simpa only [G_map, ev0, ev1, ev2] using this
lemma schurPoly_swap_second_third (a b : ℕ) (X Y Z : R) : G a b X Z Y = G a b X Y Z := by
  have := congrArg (ev X Y Z) (schurPoly_swap_vars_one_two a b)
  simpa only [G_map, ev0, ev1, ev2] using this
lemma schurPoly_pairwise_products (a b : ℕ) (X Y Z : R) : G a b (Y * Z) (X * Z) (X * Y) = (X * Y * Z) ^ b * G b a X Y Z := by
  have := congrArg (ev X Y Z) (dualP a b)
  simpa only [map_mul, map_pow, G_map, ev0, ev1, ev2] using this
lemma schur_zero_zero_ring (X Y Z : R) : G 0 0 X Y Z = 1 := by
  have := congrArg (ev X Y Z) schur_zero_zero_poly
  simpa only [G_map, ev0, ev1, ev2, map_one] using this
lemma schur_one_zero_ring (X Y Z : R) : G 1 0 X Y Z = X + Y + Z := by
  have := congrArg (ev X Y Z) schur_one_zero_poly
  simpa only [G_map, map_add, ev0, ev1, ev2] using this
lemma schur_two_zero_ring (X Y Z : R) : G 2 0 X Y Z = X * X + X * Y + X * Z + Y * Y + Y * Z + Z * Z := by
  have := congrArg (ev X Y Z) schur_two_zero_poly
  simpa only [G_map, map_add, map_mul, ev0, ev1, ev2] using this

lemma schur_sum (f : ℂ →* R) (a b : ℕ) (x y z : ℂ) :
    ((schur a b x y z).map f).sum = G a b (f x) (f y) (f z) := by
  simp only [schur, G, Finset.sum, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
    Function.comp_def, map_mul, map_pow]
end ring

def ph (s : Multiset ℂ) : MonoidAlgebra ℤ ℂ := (s.map (MonoidAlgebra.of ℤ ℂ)).sum
lemma toMonoidAlgebra_add (s t) : ph (s + t) = ph s + ph t := by simp [ph]
lemma toMonoidAlgebra_zero : ph 0 = 0 := by simp [ph]
lemma toMonoidAlgebra_cons (a s) : ph (a ::ₘ s) = MonoidAlgebra.of ℤ ℂ a + ph s := by simp [ph]
lemma toMonoidAlgebra_singleton (a) : ph {a} = MonoidAlgebra.of ℤ ℂ a := by simp [ph]
open Classical in
lemma toMonoidAlgebra_coeff (s : Multiset ℂ) (c : ℂ) : (ph s).coeff c = (s.count c : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [toMonoidAlgebra_zero]
  | cons a s ih =>
    rw [toMonoidAlgebra_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_cons,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = c
    · subst h; simp; ring
    · simp [h, Ne.symm h]
lemma toMonoidAlgebra_inj {s t : Multiset ℂ} (h : ph s = ph t) : s = t := by
  classical
  ext c
  have := toMonoidAlgebra_coeff s c
  rw [h, toMonoidAlgebra_coeff t c] at this
  exact_mod_cast this.symm
lemma toMonoidAlgebra_map_mul (c : ℂ) (s : Multiset ℂ) : ph (s.map (c * ·)) = MonoidAlgebra.of ℤ ℂ c * ph s := by
  induction s using Multiset.induction_on with
  | empty => simp [toMonoidAlgebra_zero]
  | cons a s ih => simp only [Multiset.map_cons, toMonoidAlgebra_cons, ih, map_mul, mul_add]
lemma ph_tn_eq_mul (s t : Multiset ℂ) : ph (tn s t) = ph s * ph t := by
  induction s using Multiset.induction_on with
  | empty => simp [tn, toMonoidAlgebra_zero]
  | cons a s ih =>
    have : tn (a ::ₘ s) t = t.map (a * ·) + tn s t := by simp [tn, Multiset.cons_bind]
    rw [this, toMonoidAlgebra_add, ih, toMonoidAlgebra_map_mul, toMonoidAlgebra_cons, add_mul]
lemma ph_schur_eq_G (a b : ℕ) (x y z : ℂ) : ph (schur a b x y z) =
    G a b (MonoidAlgebra.of ℤ ℂ x) (MonoidAlgebra.of ℤ ℂ y) (MonoidAlgebra.of ℤ ℂ z) :=
  schur_sum _ a b x y z

lemma schur_hom (a b : ℕ) (c x y z : ℂ) :
    schur a b (c * x) (c * y) (c * z) = (schur a b x y z).map (c ^ (a + 2 * b) * ·) := by
  simp only [schur, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun i hi => Multiset.bind_congr fun j hj => Multiset.map_congr rfl fun k hk => ?_
  have hi' := Finset.mem_Icc.mp (Finset.mem_def.mpr hi)
  have hj' := Finset.mem_Icc.mp (Finset.mem_def.mpr hj)
  have hk' := Finset.mem_Icc.mp (Finset.mem_def.mpr hk)
  have e : c ^ (a + 2 * b) = c ^ k * c ^ (i + j - k) * c ^ (a + 2 * b - (i + j)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, mul_pow, e]
  ring

lemma schur_inv (a b : ℕ) (x y z : ℂ) :
    (schur a b x y z).map (·⁻¹) = schur a b x⁻¹ y⁻¹ z⁻¹ := by
  simp only [schur, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_inv, inv_pow]

lemma schur_dual (a b : ℕ) (x y z : ℂ) :
    schur a b (y * z) (x * z) (x * y) = (schur b a x y z).map ((x * y * z) ^ b * ·) := by
  apply toMonoidAlgebra_inj
  rw [ph_schur_eq_G, toMonoidAlgebra_map_mul, ph_schur_eq_G]
  simp only [map_mul, map_pow, schurPoly_pairwise_products]

lemma schur_card (a b : ℕ) (x y z : ℂ) (h : a + b ≠ 0) : 2 ≤ (schur a b x y z).card := by
  have e : (schur a b x y z).card = ∑ i ∈ Icc b (a + b), ∑ j ∈ Icc 0 b, (Icc j i).card := by
    simp only [schur, Multiset.card_bind, Function.comp_def, Multiset.card_map,
      Finset.sum, Finset.card_def]
  rw [e]
  have h1 : (Icc 0 (a + b)).card ≤ ∑ j ∈ Icc 0 b, (Icc j (a + b)).card :=
    Finset.single_le_sum (f := fun j => (Icc j (a + b)).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_refl _, Nat.zero_le _⟩)
  have h2 : ∑ j ∈ Icc 0 b, (Icc j (a + b)).card ≤ ∑ i ∈ Icc b (a + b), ∑ j ∈ Icc 0 b, (Icc j i).card :=
    Finset.single_le_sum (f := fun i => ∑ j ∈ Icc 0 b, (Icc j i).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
  have h3 : (Icc 0 (a + b)).card = a + b + 1 := by simp
  omega

lemma schur_dual' (a b : ℕ) (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (schur a b x y z).map (·⁻¹) = (schur b a x y z).map (((x * y * z) ^ (a + b))⁻¹ * ·) := by
  obtain ⟨w, hwd⟩ : ∃ w, w = x * y * z := ⟨_, rfl⟩
  have hw : w ≠ 0 := hwd ▸ mul_ne_zero (mul_ne_zero hx hy) hz
  have e1 : y * z = w * x⁻¹ := by rw [hwd]; field_simp
  have e2 : x * z = w * y⁻¹ := by rw [hwd]; field_simp
  have e3 : x * y = w * z⁻¹ := by rw [hwd]; field_simp
  have h := schur_dual a b x y z
  rw [← hwd, e1, e2, e3, schur_hom, ← schur_inv] at h
  rw [← hwd]
  have h' := congrArg (Multiset.map ((w ^ (a + 2 * b))⁻¹ * ·)) h
  simp only [Multiset.map_map, Function.comp_def] at h'
  have l : ∀ t : ℂ, (w ^ (a + 2 * b))⁻¹ * (w ^ (a + 2 * b) * t⁻¹) = t⁻¹ := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw), one_mul]
  have r : ∀ t : ℂ, (w ^ (a + 2 * b))⁻¹ * (w ^ b * t) = (w ^ (a + b))⁻¹ * t := fun t => by
    have : a + 2 * b = (a + b) + b := by omega
    rw [this, pow_add]
    field_simp
  simp only [l, r] at h'
  exact h'

end CyclicBaseChange.SchurPieriGLThree

namespace CyclicBaseChange
open SchurPieriGLThree in
theorem pieri : Pieri := by
  intro a b x y z
  have hm : (schur a b x y z).sum = G a b x y z := by
    simpa using schur_sum (MonoidHom.id ℂ) a b x y z
  refine ⟨?_, schur_dual' a b x y z, ?_, ?_, fun c => schur_hom a b c x y z, ?_, ?_, ?_, schur_card a b x y z, ?_⟩
  · apply toMonoidAlgebra_inj
    have e : ph {x, y, z} = MonoidAlgebra.of ℤ ℂ x + MonoidAlgebra.of ℤ ℂ y + MonoidAlgebra.of ℤ ℂ z := by
      simp only [Multiset.insert_eq_cons, toMonoidAlgebra_cons, toMonoidAlgebra_singleton, add_assoc]
    rw [ph_tn_eq_mul, e, ph_schur_eq_G, pieriR, toMonoidAlgebra_add, toMonoidAlgebra_add, ph_schur_eq_G, apply_ite ph, apply_ite ph, toMonoidAlgebra_zero]
    simp only [ph_schur_eq_G, toMonoidAlgebra_map_mul, map_mul]
  · apply toMonoidAlgebra_inj; simp only [ph_schur_eq_G]; rw [schurPoly_swap_first_second]
  · apply toMonoidAlgebra_inj; simp only [ph_schur_eq_G]; rw [schurPoly_swap_second_third]
  · apply toMonoidAlgebra_inj; rw [ph_schur_eq_G, schur_zero_zero_ring, toMonoidAlgebra_singleton, map_one]
  · apply toMonoidAlgebra_inj
    rw [ph_schur_eq_G, schur_one_zero_ring]
    simp only [Multiset.insert_eq_cons, toMonoidAlgebra_cons, toMonoidAlgebra_singleton, add_assoc]
  · apply toMonoidAlgebra_inj
    rw [ph_schur_eq_G, schur_two_zero_ring]
    simp only [Multiset.insert_eq_cons, toMonoidAlgebra_cons, toMonoidAlgebra_singleton, map_mul, add_assoc]
  · rw [hm]; exact weyl a b x y z
end CyclicBaseChange
end
end
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SatoTateGLThree
open RamanujanSelberg

theorem of_triple_multiset_eq_of_swap {Q : ℂ → ℂ → ℂ → Prop} (h12 : ∀ x y z, Q x y z → Q y x z) (h23 : ∀ x y z, Q x y z → Q x z y)
    {x y z x' y' z' : ℂ} (h : ({x, y, z} : Multiset ℂ) = {x', y', z'}) (q : Q x y z) : Q x' y' z' := by
  have two : ∀ u w, Q x' u w → ({x', u, w} : Multiset ℂ) = {x', y', z'} → Q x' y' z' := by
    intro u w hq e
    have e' : ({u, w} : Multiset ℂ) = {y', z'} := by
      simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right] using e
    have mu : u ∈ ({y', z'} : Multiset ℂ) := by rw [← e']; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at mu
    rcases mu with h1 | h1
    · subst h1
      have : w = z' := by simpa [Multiset.insert_eq_cons] using e'
      exact this ▸ hq
    · subst h1
      rw [Multiset.pair_comm y' u] at e'
      have : w = y' := by simpa [Multiset.insert_eq_cons] using e'
      exact h23 _ _ _ (this ▸ hq)
  have mem : x' ∈ ({x, y, z} : Multiset ℂ) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at mem
  rcases mem with h1 | h1 | h1
  · subst h1
    exact two _ _ q h
  · subst h1
    refine two x z (h12 _ _ _ q) ?_
    rw [← h]
    exact Multiset.cons_swap _ _ _
  · subst h1
    refine two x y (h12 _ _ _ (h23 _ _ _ q)) ?_
    rw [← h]
    have e3 : ({x', x, y} : Multiset ℂ) = {x, x', y} := Multiset.cons_swap _ _ _
    rw [e3]
    simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right]
    exact Multiset.pair_comm _ _

theorem s12 (hPi : Pieri) (a b : ℕ) (x y z : ℂ) : schur a b x y z = schur a b y x z := (hPi a b x y z).2.2.1
theorem s23 (hPi : Pieri) (a b : ℕ) (x y z : ℂ) : schur a b x y z = schur a b x z y := (hPi a b x y z).2.2.2.1

theorem schur_unit {a b : ℕ} {x y z w : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hw : w ∈ schur a b x y z) : ‖w‖ = 1 := by
  simp only [schur, Multiset.mem_bind, Multiset.mem_map] at hw
  obtain ⟨i, _, j, _, k, _, rfl⟩ := hw
  simp [hx, hy, hz]

variable {F : Type} [Field F] [NumberField F]

def IsRankThreeImageInSystem (𝒮 : Sys F) (π : 𝒮.C) (f : Form F) : Prop :=
  𝒮.rk π = 3 ∧ (∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v)) ∧ ∀ v a, Sat v f.φ a → 𝒮.sa π v = a

theorem exists_isRankThreeImageInSystem (𝒮 : Sys F) (f : Form F) (hn : f.n = 3) (hU : Unr f) : ∃ π, IsRankThreeImageInSystem 𝒮 π f := by
  have hTe := 𝒮.tmp f (by omega) hU
  obtain ⟨π, hr, hd, _⟩ := 𝒮.dn f hTe
  refine ⟨π, hr.trans hn, ?_, hd⟩
  filter_upwards [hTe] with v ⟨a, ha, _⟩
  rw [hd v a ha]
  exact ha

theorem triple (𝒮 : Sys F) {π : 𝒮.C} (h : 𝒮.rk π = 3) :
    ∀ᶠ v in cofinite, ∃ x y z, 𝒮.sa π v = {x, y, z} ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 := by
  filter_upwards [𝒮.card π] with v hv
  obtain ⟨x, y, z, e⟩ := Multiset.card_eq_three.1 (hv.1.trans h)
  refine ⟨x, y, z, e, hv.2 _ ?_, hv.2 _ ?_, hv.2 _ ?_⟩ <;> simp [e]

section
variable {𝒮 : Sys F} {π : 𝒮.C} {f : Form F}

theorem ae_iff (D : IsRankThreeImageInSystem 𝒮 π f) {Q : Pl F → ℂ → ℂ → ℂ → Prop} (h12 : ∀ v x y z, Q v x y z → Q v y x z)
    (h23 : ∀ v x y z, Q v x y z → Q v x z y) :
    (∀ᶠ v in cofinite, ∃ x y z, Sat v f.φ {x, y, z} ∧ Q v x y z) ↔
      ∀ᶠ v in cofinite, ∀ x y z, 𝒮.sa π v = {x, y, z} → Q v x y z := by
  constructor
  · intro h
    filter_upwards [h] with v ⟨x₀, y₀, z₀, hs, q⟩ x y z e
    exact of_triple_multiset_eq_of_swap (Q := Q v) (h12 v) (h23 v) ((D.2.2 v _ hs).symm.trans e) q
  · intro h
    filter_upwards [h, D.2.1, triple 𝒮 D.1] with v h1 h2 ⟨x, y, z, e, _⟩
    exact ⟨x, y, z, e ▸ h2, h1 x y z e⟩

theorem ae_schur (hPi : Pieri) (D : IsRankThreeImageInSystem 𝒮 π f) {a b : ℕ} (P : Pl F → Multiset ℂ → Prop) :
    (∀ᶠ v in cofinite, ∃ x y z, Sat v f.φ {x, y, z} ∧ P v (schur a b x y z)) ↔
      ∀ᶠ v in cofinite, ∀ x y z, 𝒮.sa π v = {x, y, z} → P v (schur a b x y z) :=
  ae_iff D (Q := fun v x y z => P v (schur a b x y z))
    (fun v x y z h => by rw [← s12 hPi a b x y z]; exact h)
    (fun v x y z h => by rw [← s23 hPi a b x y z]; exact h)

theorem ae_dist (hPi : Pieri) (D : IsRankThreeImageInSystem 𝒮 π f) (a b a' b' m : ℕ) :
    (∀ᶠ v in cofinite, ∃ x y z, Sat v f.φ {x, y, z} ∧
      schur a b x y z = (schur a' b' x y z).map ((x * y * z) ^ m * ·)) ↔
    ∀ᶠ v in cofinite, ∀ x y z, 𝒮.sa π v = {x, y, z} →
      schur a b x y z = (schur a' b' x y z).map ((x * y * z) ^ m * ·) :=
  ae_iff D (Q := fun _ x y z => schur a b x y z = (schur a' b' x y z).map ((x * y * z) ^ m * ·))
    (fun v x y z h => by
      show schur a b y x z = (schur a' b' y x z).map ((y * x * z) ^ m * ·)
      rw [← s12 hPi a b x y z, ← s12 hPi a' b' x y z, show y * x * z = x * y * z by ring]; exact h)
    (fun v x y z h => by
      show schur a b x z y = (schur a' b' x z y).map ((x * z * y) ^ m * ·)
      rw [← s23 hPi a b x y z, ← s23 hPi a' b' x y z, show x * z * y = x * y * z by ring]; exact h)

theorem lift_of (hB : Basic) (hPi : Pieri) (D : IsRankThreeImageInSystem 𝒮 π f) {a b : ℕ} {S : Multiset 𝒮.C}
    (h : IsSchurLift 𝒮 π a b S) : Lift f a b := by
  obtain ⟨S', hu, hs⟩ := (hB F 𝒮).2.2.2.2.2.2 S
  refine ⟨S', hu, (ae_schur hPi D (fun v m => S'.HasIsobaricSatakeParameters v m)).2 ?_⟩
  filter_upwards [h, hs] with v h1 h2 x y z e
  rw [← h1 x y z e]
  exact h2

theorem exists_isSchurLift_of_lift (hPi : Pieri) (D : IsRankThreeImageInSystem 𝒮 π f) {a b : ℕ} (h : Lift f a b) : ∃ S, IsSchurLift 𝒮 π a b S := by
  obtain ⟨S', hu, hs⟩ := h
  have h' := (ae_schur hPi D (fun v m => S'.HasIsobaricSatakeParameters v m)).1 hs
  have temp : ∀ i, (S'.f i).IsTemperedAtAlmostAllPlaces := by
    intro i
    filter_upwards [h', triple 𝒮 D.1] with v hv ⟨x, y, z, e, hx, hy, hz⟩
    obtain ⟨b', hb, hsum⟩ := hv x y z e
    refine ⟨b' i, hb i, fun w hw => ?_⟩
    apply schur_unit (a := a) (b := b) hx hy hz
    rw [hsum, Multiset.mem_sum]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simpa [hu i] using hw
  have ex : ∀ i, ∃ A, ∀ v a, Sat v (S'.f i).φ a → 𝒮.sa A v = a := fun i => by
    obtain ⟨A, _, hA, _⟩ := 𝒮.dn _ (temp i)
    exact ⟨A, hA⟩
  choose A hA using ex
  refine ⟨Finset.univ.val.map A, ?_⟩
  filter_upwards [h'] with v hv x y z e
  obtain ⟨b', hb, hsum⟩ := hv x y z e
  have e1 : (Finset.univ.val.map A).bind (𝒮.sa · v) = ∑ i, 𝒮.sa (A i) v := by
    simp [Multiset.bind, Multiset.join, Finset.sum, Function.comp_def]
  rw [e1, hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hu i, hA i v _ (hb i)]

theorem cusp_iff (hPi : Pieri) (D : IsRankThreeImageInSystem 𝒮 π f) {a b : ℕ} : CuspLift f a b ↔ ∃ A, IsSchurLift 𝒮 π a b {A} := by
  constructor
  · rintro ⟨g, h⟩
    have h' := (ae_schur hPi D (fun v m => Sat v g.φ m)).1 h
    have temp : g.IsTemperedAtAlmostAllPlaces := by
      filter_upwards [h', triple 𝒮 D.1] with v hv ⟨x, y, z, e, hx, hy, hz⟩
      exact ⟨_, hv x y z e, fun w hw => schur_unit hx hy hz hw⟩
    obtain ⟨A, _, hA, _⟩ := 𝒮.dn g temp
    refine ⟨A, ?_⟩
    filter_upwards [h'] with v hv x y z e
    rw [Multiset.singleton_bind]
    exact hA v _ (hv x y z e)
  · rintro ⟨A, h⟩
    obtain ⟨g, _, hg, _⟩ := 𝒮.up A
    refine ⟨g, (ae_schur hPi D (fun v m => Sat v g.φ m)).2 ?_⟩
    filter_upwards [h, hg] with v h1 h2 x y z e
    have := h1 x y z e
    rw [Multiset.singleton_bind] at this
    rw [← this]
    exact h2

theorem level_iff (hPi : Pieri) (D : IsRankThreeImageInSystem 𝒮 π f) (l : ℕ) : Level f l ↔ SchurLiftsSimpleUpToLevel 𝒮 π l :=
  ⟨fun h => ⟨fun a b hab => (cusp_iff hPi D).1 (h.1 a b hab),
      fun a b a' b' m h1 h2 h3 h4 => h.2 a b a' b' m h1 h2 h3 ((ae_dist hPi D a b a' b' m).2 h4)⟩,
    fun h => ⟨fun a b hab => (cusp_iff hPi D).2 (h.1 a b hab),
      fun a b a' b' m h1 h2 h3 h4 => h.2 a b a' b' m h1 h2 h3 ((ae_dist hPi D a b a' b' m).1 h4)⟩⟩

end
end SatoTateGLThree
end CyclicBaseChange
end
end
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SatoTateGLThree
open RamanujanSelberg

variable {F : Type} [Field F] [NumberField F]

theorem twist (hB : Basic) (𝒮 : Sys F) {ψ : 𝒮.C} (h1 : 𝒮.rk ψ = 1) {c : Pl F → ℂ}
    (hc : ∀ᶠ v in cofinite, 𝒮.sa ψ v = {c v}) (A : 𝒮.C) (m : ℕ) :
    ∃ B, 𝒮.rk B = 𝒮.rk A ∧ ∀ᶠ v in cofinite, 𝒮.sa B v = (𝒮.sa A v).map (c v ^ m * ·) := by
  induction m with
  | zero => exact ⟨A, rfl, Eventually.of_forall fun v => by simp⟩
  | succ m ih =>
    obtain ⟨B, hr, hv⟩ := ih
    obtain ⟨B', e⟩ := (hB F 𝒮).2.1 B ψ h1
    refine ⟨B', ?_, ?_⟩
    · have := (hB F 𝒮).2.2.1 B ψ
      rw [e, h1, hr] at this
      simpa using this
    · filter_upwards [𝒮.tensor_satake B ψ, hv, hc] with v a b d
      rw [e, Multiset.singleton_bind, d, b] at a
      rw [a]
      simp only [tn, Multiset.map_singleton, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]
      refine Multiset.map_congr rfl fun w _ => ?_
      ring

theorem mean_chi (hB : Basic) (hPi : Pieri) (hP : TraceMeanPrimeNumberTheorem) {𝒮 : Sys F} {π : 𝒮.C} {f : Form F} (D : IsRankThreeImageInSystem 𝒮 π f)
    (hlev : ∀ l, SchurLiftsSimpleUpToLevel 𝒮 π l) (x y z : Pl F → Circle)
    (hxyz : ∀ᶠ v in cofinite, Sat v f.φ {(x v : ℂ), (y v : ℂ), (z v : ℂ)}) (a b m : ℕ) (hab : a + b ≠ 0) :
    Mean (PlacesOfNormLe F) (fun v => chi a b m (x v) (y v) (z v)) 0 := by
  have : Infinite (Pl F) := TemperedSystemBasics.infinite_finitePlaces₂
  obtain ⟨A, hA⟩ := (hlev (a + b)).1 a b le_rfl
  have hψ : 𝒮.rk (𝒮.dual (𝒮.det π)) = 1 :=
    ((hB F 𝒮).2.2.2.2.1 (𝒮.det π)).1.trans ((hB F 𝒮).2.2.2.2.1 π).2.1
  have hc : ∀ᶠ v in cofinite, 𝒮.sa (𝒮.dual (𝒮.det π)) v = {((𝒮.sa π v).prod)⁻¹} := by
    filter_upwards [𝒮.dual_sa (𝒮.det π), 𝒮.det_sa π] with v h1 h2
    rw [h1, h2]
    simp
  obtain ⟨B, hBr, hBv⟩ := twist hB 𝒮 hψ hc A m
  have hae : ∀ᶠ v in cofinite, 𝒮.sa π v = {(x v : ℂ), (y v : ℂ), (z v : ℂ)} := by
    filter_upwards [hxyz] with v h
    exact D.2.2 v _ h
  have hAv : ∀ᶠ v in cofinite, 𝒮.sa A v = schur a b (x v) (y v) (z v) := by
    filter_upwards [hA, hae] with v h1 h2
    simpa using h1 _ _ _ h2
  have hrk : 2 ≤ 𝒮.rk A := by
    obtain ⟨v, h1, h2⟩ := (hAv.and (𝒮.card A)).exists
    rw [← h2.1, h1]
    exact (hPi a b _ _ _).2.2.2.2.2.2.2.2.1 hab
  have hm := SatoTateFromSymPowers.mean_zero hP 𝒮 B (Or.inl (hBr ▸ hrk))
  refine SatoTateFromSymPowers.mean_congr (hP F).2.1 ?_ hm
  filter_upwards [hBv, hAv, hae] with v e1 e2 e3
  rw [e1, e2, e3, Multiset.sum_map_mul_left, Multiset.map_id']
  have e4 : ({(x v : ℂ), (y v : ℂ), (z v : ℂ)} : Multiset ℂ).prod = (x v : ℂ) * y v * z v := by simp [mul_assoc]
  rw [e4]
  simp only [chi]
  rw [div_eq_mul_inv, inv_pow, mul_comm]

theorem st3 (hB : Basic) (hPi : Pieri) (hP : TraceMeanPrimeNumberTheorem) (hPl : PlN) (hDn : PlaceCountRealVersusNatural) (hW : WeylCriterionPU3) {𝒮 : Sys F} {π : 𝒮.C}
    {f : Form F} (D : IsRankThreeImageInSystem 𝒮 π f) (hlev : ∀ l, SchurLiftsSimpleUpToLevel 𝒮 π l) : SatoTateGL3 f := by
  intro Φ hc hs hh x y z hxyz
  have hm : Mean (PlacesOfNormLe F) (fun v => Φ (x v) (y v) (z v)) (WeylIntegralUnitaryThree Φ) :=
    hW (Pl F) (PlacesOfNormLe F) x y z (hP F).2.1 (fun a b m _ hab => mean_chi hB hPi hP D hlev x y z hxyz a b m hab) Φ
      ⟨hc, hs, hh⟩
  exact (hDn hPl F).2.1 _ _ hm

end SatoTateGLThree
open SatoTateGLThree RamanujanSelberg

theorem satoTateGL3Reduction_holds : SatoTateGL3Reduction := by
  intro hEx hB hPi hL hS hP hPl hDn hW
  have key : ∀ (F : Type) [Field F] [NumberField F], (IsTotallyReal F ∨ IsCMField F) → ∀ f : Form F, f.n = 3 → Unr f →
      Level f 1 ∧ (∀ l, 1 ≤ l → Level f l → ∀ a b, a + b ≤ l + 1 → Lift f a b) ∧
      (CuspLift f 1 1 → Level f 2) ∧ ((∀ l, Level f l) → SatoTateGL3 f) := by
    intro F _ _ hF f hn hU
    obtain ⟨𝒮⟩ := hEx F hF
    obtain ⟨π, D⟩ := exists_isRankThreeImageInSystem 𝒮 f hn hU
    obtain ⟨S, hS2⟩ := exists_isSchurLift_of_lift hPi D (hS F hF f hn hU)
    obtain ⟨l1, st, l2⟩ := hL F 𝒮 π D.1 ⟨S, hS2⟩
    refine ⟨(level_iff hPi D 1).2 l1, fun l h1 hl a b hab => ?_,
      fun hc => (level_iff hPi D 2).2 (l2 ((cusp_iff hPi D).1 hc)),
      fun hall => st3 hB hPi hP hPl hDn hW D fun l => (level_iff hPi D l).1 (hall l)⟩
    obtain ⟨S, h⟩ := st l h1 ((level_iff hPi D l).1 hl) a b hab
    exact lift_of hB hPi D h
  refine ⟨fun F _ _ hF f hn hU => ⟨(key F hF f hn hU).1, (key F hF f hn hU).2.1⟩,
    fun F _ _ hF f hn hU hc a b hab =>
      (key F hF f hn hU).2.1 2 (by norm_num) ((key F hF f hn hU).2.2.1 hc) a b hab, ?_⟩
  intro F _ _ hF f hn hU
  obtain ⟨k1, ks, _, kt⟩ := key F hF f hn hU
  by_cases hall : ∀ l, Level f l
  · exact Or.inl ⟨hall, kt hall⟩
  · right
    have hex : ∃ l, ¬ Level f l := not_forall.1 hall
    have hl := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex, Level f k := fun k hk => not_not.1 (Nat.find_min hex hk)
    have h2 : 2 ≤ Nat.find hex := by
      by_contra hlt
      have h01 : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
      apply hl
      rcases h01 with h | h <;> rw [h]
      · exact ⟨fun a b h => k1.1 a b (by omega), fun a b a' b' m h1 h2 => k1.2 a b a' b' m (by omega) (by omega)⟩
      · exact k1
    exact ⟨_, h2, hl, hmin _ (by omega), fun a b hab => ks (Nat.find hex - 1) (by omega) (hmin _ (by omega)) a b (by omega)⟩

theorem primeIdeal (h : TraceMeanPrimeNumberTheorem) (p : PlN) (d : PlaceCountRealVersusNatural) : PrimeIdeal := fun F _ _ => (d p F).2.2 h

end CyclicBaseChange
end
end
