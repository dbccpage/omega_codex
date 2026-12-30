import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Descent
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open IsLocalRing ArtinSoluble.CA Polynomial
variable {W R ι : Type} [CommRing W] [IsCNL W] [CommRing R]

structure Double (c : W →+* R) : Type 1 where
  D : Type
  [ring : CommRing D]
  [cnl : IsCNL D]
  i : W →+* D
  [loc : IsLocalHom i]
  c' : D →+* R
  τ : D →+* D
  comm : ∀ w, c' (i w) = c w
  fix : ∀ x, τ x = x ↔ ∃ w, i w = x
  res : ∀ x, τ x - x ∈ maximalIdeal D
attribute [instance] Double.ring Double.cnl Double.loc

open QuadraticAlgebra in
theorem exists_double (two : IsUnit (2 : W)) (c : W →+* R) {a b : W} (ha : a ∈ maximalIdeal W) (hb : b ∈ maximalIdeal W) {r : R}
    (e : r * r = c a + c b * r) : ∃ (𝒟 : Double c) (y : 𝒟.D), 𝒟.c' y = r ∧ 𝒟.τ y = 𝒟.i b - y ∧ y * y = 𝒟.i a + 𝒟.i b * y := by
  rw [← residue_eq_zero_iff] at ha hb
  have u (x : QuadraticAlgebra W a b) : IsUnit x ↔ IsUnit x.re := by
    rw [isUnit_iff_norm_isUnit, ← residue_ne_zero_iff_isUnit]; simp [norm_def, ha, hb]
  have : IsLocalRing (QuadraticAlgebra W a b) := .of_isUnit_or_isUnit_one_sub_self fun x => by
    rw [u, u]; exact isUnit_or_isUnit_one_sub_self x.re
  have := isCNL_of_finite_of_isLocalRing (algebraMap W (QuadraticAlgebra W a b)) (RingHom.finite_algebraMap.2 inferInstance)
  have : IsLocalHom (algebraMap W (QuadraticAlgebra W a b)) := ⟨fun _ => (u _).1⟩
  let c' : QuadraticAlgebra W a b →+* R := .mk' ⟨⟨fun x => c x.re + c x.im * r, by simp [re_one, im_one]⟩,
    fun x y => by simp; linear_combination -c x.im * c y.im * e⟩ fun x y => by simp; ring
  refine ⟨⟨QuadraticAlgebra W a b, algebraMap _ _, c', starRingEnd _, by simp [c', RingHom.mk'], fun x => ⟨fun h => ⟨x.re, ?_⟩, ?_⟩, fun x => ?_⟩,
    (⟨0, 1⟩ : QuadraticAlgebra W a b), by simp [c', RingHom.mk'], by ext <;> simp [starRingEnd_apply], by ext <;> simp⟩
  · have h : -x.im = x.im := congrArg im h
    exact QuadraticAlgebra.ext rfl (two.mul_left_cancel (by simp only [algebraMap_im]; linear_combination h))
  · rintro ⟨w, rfl⟩; ext <;> simp [starRingEnd_apply]
  · rw [mem_maximalIdeal, mem_nonunits_iff, u, ← residue_ne_zero_iff_isUnit]; simp [starRingEnd_apply, hb]

theorem exists_double_roots [IsLocalRing R] [Fintype ι] [DecidableEq ι] (two : IsUnit (2 : W)) {c : W →+* R}
    (inj : Function.Injective c) {r : ι → R} {χ : ι → W} (near : ∀ i, residue R (r i) = residue R (c (χ i))) {i k : ι} (ne : i ≠ k)
    (coll : χ k - χ i ∈ maximalIdeal W) (H : ∀ a, a ≠ i → a ≠ k → ∃ w, c w = r a) {Q : W[X]} (e : Q.map c = ∏ a, (X - C (r a))) :
    ∃ (𝒟 : Double c) (y : ι → 𝒟.D), (∀ a, 𝒟.c' (y a) = r a ∧ 𝒟.τ (y a) = y (Equiv.swap i k a)) ∧ Q.map 𝒟.i = ∏ a, (X - C (y a)) := by
  choose! w hw using H
  let M := ∏ a ∈ {i, k}ᶜ, (X - C (w a))
  have mon : M.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have split {R : Type} [CommRing R] (c : W →+* R) (r : ι → R) (h : ∀ a, a ≠ i → a ≠ k → c (w a) = r a) :
      ∏ a, (X - C (r a)) = M.map c * ((X - C (r i)) * (X - C (r k))) := by
    rw [← Finset.prod_compl_mul_prod {i, k}, Finset.prod_pair ne, Polynomial.map_prod]
    congr 1
    exact Finset.prod_congr rfl (by simp +contextual [h])
  rw [split c r hw] at e
  have ev (x) : ∃ y, c y = (c x - r i) * (c x - r k) := ⟨(Q /ₘ M).eval x, by
    rw [← eval_map_apply, map_divByMonic _ mon, e, mul_divByMonic_cancel_left _ (mon.map c)]; simp⟩
  choose q hq using ev
  obtain ⟨a, ha⟩ : ∃ a, c a = -((r i - c (χ i)) * (r k - c (χ i))) := ⟨-q (χ i), by rw [map_neg, hq]; ring⟩
  obtain ⟨b, hb⟩ : ∃ b, c b = r i - c (χ i) + (r k - c (χ i)) := ⟨q (χ i) - q (χ i + 1) + 1, by simp [hq]; ring⟩
  have mx {x} (h : residue R (c x) = 0) : x ∈ maximalIdeal W := fun u => ((u.map c).map (residue R)).ne_zero h
  obtain ⟨𝒟, y, y1, y2, y3⟩ := exists_double two c (a := a) (b := b) (r := r i - c (χ i)) (mx (by simp [ha, near]))
    ((Submodule.sub_mem_iff_left _ coll).1 (mx (by simp [hb, near]))) (by rw [ha, hb]; ring)
  obtain rfl : Q = M * ((X - C (χ i)) ^ 2 - C b * (X - C (χ i)) - C a) := map_injective c inj (by simp [e, ha, hb]; ring)
  refine ⟨𝒟, fun l => if l = i then 𝒟.i (χ i) + y else if l = k then 𝒟.i (χ i) + (𝒟.i b - y) else 𝒟.i (w l), fun l => ?_, ?_⟩
  · have fix (w) := (𝒟.fix _).2 ⟨w, rfl⟩
    by_cases h1 : l = i
    · simp [h1, ne.symm, y1, y2, 𝒟.comm, fix]
    by_cases h2 : l = k
    · simp [h2, ne.symm, y1, y2, 𝒟.comm, fix, hb]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne, 𝒟.comm, fix, hw]
  · rw [split 𝒟.i _ (by simp +contextual), Polynomial.map_mul]
    congr 1
    have := congrArg C y3
    simp only [map_mul, map_add] at this
    simp [ne.symm]
    linear_combination this

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
