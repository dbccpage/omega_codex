import Mathlib
set_option autoImplicit false
open Polynomial IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.ReflectProductPolynomial

section poly
variable {R : Type*} [CommRing R]

theorem reflect_one_sub (a : R) : reflect 1 (X - C a) = 1 - C a * X := by
  have h : (X : R[X]) = X ^ 1 := (pow_one X).symm
  rw [h, reflect_sub, reflect_monomial, reflect_C, revAt_le (le_refl 1)]
  simp

theorem natDegree_prod_X_sub_C {ι : Type*} (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, (X - C (a i))).natDegree ≤ s.card := by
  rcases subsingleton_or_nontrivial R with h | h
  · simp [Subsingleton.elim (∏ i ∈ s, (X - C (a i))) 0]
  · exact (natDegree_finsetProd_X_sub_C_eq_card s a).le

theorem reflect_prod {ι : Type*} (s : Finset ι) (a : ι → R) :
    reflect s.card (∏ i ∈ s, (X - C (a i))) = ∏ i ∈ s, (1 - C (a i) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_comm,
      reflect_mul _ _ (natDegree_X_sub_C_le (a j)) (natDegree_prod_X_sub_C s a), reflect_one_sub, ih]

theorem reflect_monic {N : ℕ} {h : R[X]} (h0 : h.coeff 0 = 1) (hd : h.natDegree ≤ N) :
    (reflect N h).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one N (natDegree_reflect_le.trans (max_le le_rfl hd))
    (by rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0])

theorem reflect_reflect {N : ℕ} (h : R[X]) : reflect N (reflect N h) = h := by
  ext i; simp

theorem prod_dvd {ι : Type*} (s : Finset ι) (a : ι → R) (f : R[X])
    (hr : ∀ i ∈ s, f.IsRoot (a i)) (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (a i - a j)) :
    (∏ i ∈ s, (X - C (a i))) ∣ f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have e := (mul_divByMonic_eq_iff_isRoot (p := f) (a := a j)).2 (hr j (Finset.mem_insert_self j s))
    rw [← e]
    refine mul_dvd_mul_left _ (ih _ (fun i hi => ?_) (fun i hi k hk => hu i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)))
    have h0 := hr i (Finset.mem_insert_of_mem hi)
    rw [← e, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at h0
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    exact (hu i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self j s) hij).mul_right_eq_zero.1 h0

theorem eq_prod {ι : Type*} [Fintype ι] (a : ι → R) (f : R[X]) (hf : f.Monic) (hd : f.natDegree = Fintype.card ι)
    (hr : ∀ i, f.IsRoot (a i)) (hu : ∀ i j, i ≠ j → IsUnit (a i - a j)) :
    f = ∏ i, (X - C (a i)) := by
  nontriviality R
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)) hf
    (prod_dvd _ a f (fun i _ => hr i) (fun i _ j _ h => hu i j h))
    (by rw [hd, natDegree_finsetProd_X_sub_C_eq_card]; rfl)

end poly

theorem eval_derivative_prod {L : Type*} [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → L)
    (hc : Function.Injective c) (i : ι) : (derivative (∏ j, (X - C (c j)))).eval (c i) ≠ 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hc h).symm

section hensel
variable {A L : Type*} [CommRing A] [Field L] (G : A →+* L) [IsLocalHom G]
include G

theorem not_isUnit_iff (x : A) : ¬ IsUnit x ↔ G x = 0 := by
  constructor
  · intro h; by_contra h'; exact h (isUnit_of_map_unit G x (Ne.isUnit h'))
  · intro h hu; exact (hu.map G).ne_zero h

theorem isUnit_iff (x : A) : IsUnit x ↔ G x ≠ 0 :=
  ⟨fun h h0 => (not_isUnit_iff G x).2 h0 h, fun h => by_contra fun h' => h ((not_isUnit_iff G x).1 h')⟩

theorem hensel_split [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : A[X]) (hf : f.Monic) (hdeg : f.natDegree = Fintype.card ι)
    (c : ι → L) (hc : Function.Injective c) (hmap : f.map G = ∏ i, (X - C (c i))) (hrange : ∀ i, ∃ a, G a = c i) :
    ∃ α : ι → A, f = ∏ i, (X - C (α i)) ∧ ∀ i, G (α i) = c i := by
  have key : ∀ i, ∃ a, f.IsRoot a ∧ G a = c i := by
    intro i
    obtain ⟨a₀, ha₀⟩ := hrange i
    have h1 : f.eval a₀ ∈ maximalIdeal A := by
      rw [mem_maximalIdeal, mem_nonunits_iff, not_isUnit_iff G, ← eval_map_apply, hmap, ha₀, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h2 : IsUnit (Ideal.Quotient.mk (maximalIdeal A) (f.derivative.eval a₀)) := by
      refine IsUnit.map _ ((isUnit_iff G _).2 ?_)
      rw [← eval_map_apply, ← derivative_map, hmap, ha₀]
      exact eval_derivative_prod c hc i
    obtain ⟨a, ha, hd⟩ := HenselianRing.is_henselian f hf a₀ h1 h2
    refine ⟨a, ha, ?_⟩
    rw [mem_maximalIdeal, mem_nonunits_iff, not_isUnit_iff G, map_sub, sub_eq_zero] at hd
    rw [hd, ha₀]
  choose α hα hG using key
  refine ⟨α, eq_prod α f hf hdeg hα fun i j hij => (isUnit_iff G _).2 ?_, hG⟩
  rw [map_sub, hG, hG, sub_ne_zero]
  exact fun h => hij (hc h)

end hensel

theorem mem_of_pow_mem {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (K : Subfield L) (g : K[X])
    (x : L) (hg : (g.map K.subtype).eval x = 0) (hd : (derivative (g.map K.subtype)).eval x ≠ 0) (n : ℕ)
    (hx : x ^ p ^ n ∈ K) : x ∈ K := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hd
  have hae : aeval x g = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hg
  have hint : IsIntegral K x := (isAlgebraic_iff_isIntegral).1 ⟨g, hg0, hae⟩
  obtain ⟨h, hh⟩ := minpoly.dvd K x hae
  have hsep : (minpoly K x).Separable := by
    rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    apply hd
    rw [hh, Polynomial.map_mul, derivative_mul, derivative_map, h0]
    simp only [Polynomial.map_zero, zero_mul, zero_add, eval_mul]
    have : (( minpoly K x).map K.subtype).eval x = 0 := by
      rw [← eval₂_eq_eval_map]; exact minpoly.aeval K x
    rw [this, zero_mul]
  have h1 := (minpoly.natSepDegree_eq_one_iff_pow_mem (F := K) (x := x) p).2 ⟨n, ⟨x ^ p ^ n, hx⟩, rfl⟩
  rw [hsep.natSepDegree_eq_natDegree, minpoly.natDegree_eq_one_iff] at h1
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end ArtinGaloisProofs.ReflectProductPolynomial
