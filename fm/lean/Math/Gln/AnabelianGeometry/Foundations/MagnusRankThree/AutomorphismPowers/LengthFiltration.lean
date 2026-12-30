import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationCharacteristic

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.TruncCoef

def SurfaceLengthFiltration (p g w n d : ℕ) : AddSubgroup (SurfaceWordRing p g w n) where
  carrier := {a | ∃ P, TruncCoef.J p (fun _ : SL g => 1) d P ∧ SurfaceWordRing.mk p g w n P = a}
  zero_mem' := ⟨0, fun e => by rw [coef_zero]; exact dvd_zero _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, J_add _ _ _ P Q hP hQ, map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨0 - P, J_sub _ _ _ 0 P (fun e => by rw [coef_zero]; exact dvd_zero _) hP, ?_⟩
    rw [map_sub, map_zero, zero_sub]

section
variable {p g w n : ℕ}

theorem mul_mem_lengthFiltration_add {a b : ℕ} {x y : SurfaceWordRing p g w n} (hx : x ∈ SurfaceLengthFiltration p g w n a)
    (hy : y ∈ SurfaceLengthFiltration p g w n b) : x * y ∈ SurfaceLengthFiltration p g w n (a + b) := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  exact ⟨P * Q, J_mul _ _ a b P Q hP hQ, map_mul _ _ _⟩

theorem mem_lengthFiltration_zero (x : SurfaceWordRing p g w n) : x ∈ SurfaceLengthFiltration p g w n 0 := by
  obtain ⟨P, rfl⟩ := RingQuot.mkRingHom_surjective (SurfaceTruncRel p g w n) x
  exact ⟨P, J_zero _ _ P, rfl⟩

theorem lengthFiltration_antitone {a b : ℕ} (h : a ≤ b) {x : SurfaceWordRing p g w n} (hx : x ∈ SurfaceLengthFiltration p g w n b) :
    x ∈ SurfaceLengthFiltration p g w n a := by
  obtain ⟨P, hP, rfl⟩ := hx
  exact ⟨P, J_anti _ _ h P hP, rfl⟩

theorem mul_mem_lengthFiltration_left {a : ℕ} (x : SurfaceWordRing p g w n) {y : SurfaceWordRing p g w n}
    (hy : y ∈ SurfaceLengthFiltration p g w n a) : x * y ∈ SurfaceLengthFiltration p g w n a := by
  have := mul_mem_lengthFiltration_add (mem_lengthFiltration_zero x) hy
  rwa [Nat.zero_add] at this

theorem mul_mem_lengthFiltration_right {a : ℕ} {x : SurfaceWordRing p g w n} (hx : x ∈ SurfaceLengthFiltration p g w n a)
    (y : SurfaceWordRing p g w n) : x * y ∈ SurfaceLengthFiltration p g w n a := by
  have := mul_mem_lengthFiltration_add hx (mem_lengthFiltration_zero y)
  rwa [Nat.add_zero] at this

theorem pow_mem_lengthFiltration {j : ℕ} {x : SurfaceWordRing p g w n} (hx : x ∈ SurfaceLengthFiltration p g w n j) (k : ℕ) :
    x ^ k ∈ SurfaceLengthFiltration p g w n (j * k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact mem_lengthFiltration_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact mul_mem_lengthFiltration_add ih hx

theorem monomial_mem_lengthFiltration (k : ℕ) (e : List (SL g)) :
    SurfaceWordRing.mk p g w n ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) ∈ SurfaceLengthFiltration p g w n (k + e.length) := by
  have := SurfaceWeightFiltration.mono_J p 1 k e (g := g)
  rw [Nat.one_mul] at this
  exact ⟨_, this, rfl⟩

theorem letter_mem_lengthFiltration_one (i : SL g) : SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) ∈ SurfaceLengthFiltration p g w n 1 := by
  have := monomial_mem_lengthFiltration (p := p) (w := w) (n := n) 0 [i]
  simpa [freeAlgebraWord] using this

theorem prime_mem_lengthFiltration_one : (p : SurfaceWordRing p g w n) ∈ SurfaceLengthFiltration p g w n 1 := by
  have := monomial_mem_lengthFiltration (p := p) (g := g) (w := w) (n := n) 1 []
  simpa [freeAlgebraWord] using this

theorem nsmul_mem_lengthFiltration_succ {d : ℕ} {x : SurfaceWordRing p g w n} (hx : x ∈ SurfaceLengthFiltration p g w n d) :
    p • x ∈ SurfaceLengthFiltration p g w n (d + 1) := by
  rw [nsmul_eq_mul, Nat.add_comm]; exact mul_mem_lengthFiltration_add prime_mem_lengthFiltration_one hx

theorem mem_lengthFiltration_of_mem_weightIdeal {j d : ℕ} (h : ∀ l, d - l ≤ j - w * l) {x : SurfaceWordRing p g w n}
    (hx : x ∈ SurfaceWeightFiltration.J p g w n j) : x ∈ SurfaceLengthFiltration p g w n d := by
  obtain ⟨P, hP, rfl⟩ := hx
  refine ⟨P, fun v => ?_, rfl⟩
  have h1 : freeMonoidWordWeight (fun _ : SL g => w) v = w * v.toList.length := by
    simp [freeMonoidWordWeight, List.map_const', List.sum_replicate, Nat.mul_comm]
  have h2 : freeMonoidWordWeight (fun _ : SL g => 1) v = v.toList.length := by
    simp [freeMonoidWordWeight, List.map_const', List.sum_replicate]
  have := hP v
  rw [h1] at this
  rw [h2]
  exact dvd_trans (pow_dvd_pow _ (h _)) this

end

section
variable {p g w n : ℕ}

theorem list_prod_mem_lengthFiltration {ι : Type} (a : ι → SurfaceWordRing p g w n) (ha : ∀ i, a i ∈ SurfaceLengthFiltration p g w n 1) :
    ∀ l : List ι, (l.map a).prod ∈ SurfaceLengthFiltration p g w n l.length
  | [] => by simpa using mem_lengthFiltration_zero (p := p) (g := g) (w := w) (n := n) 1
  | c :: l => by
    have := mul_mem_lengthFiltration_add (ha c) (list_prod_mem_lengthFiltration a ha l)
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact lengthFiltration_antitone (le_of_eq (by ring)) this

theorem prod_map_sub_prod_map_telescope_length {t : ℕ} {ι : Type} (a b : ι → SurfaceWordRing p g w n)
    (ha : ∀ i, a i ∈ SurfaceLengthFiltration p g w n 1) (hb : ∀ i, b i ∈ SurfaceLengthFiltration p g w n 1)
    (hab : ∀ i, a i - b i ∈ SurfaceLengthFiltration p g w n (1 + t)) :
    ∀ l : List ι, (l.map a).prod - (l.map b).prod ∈ SurfaceLengthFiltration p g w n (l.length + t)
  | [] => by simp only [List.map_nil, List.prod_nil, sub_self]; exact zero_mem _
  | c :: l => by
    have e : (List.map a (c :: l)).prod - (List.map b (c :: l)).prod =
        (a c - b c) * (l.map a).prod + b c * ((l.map a).prod - (l.map b).prod) := by
      simp only [List.map_cons, List.prod_cons]; noncomm_ring
    rw [e]
    have h1 := mul_mem_lengthFiltration_add (hab c) (list_prod_mem_lengthFiltration a ha l)
    have h2 := mul_mem_lengthFiltration_add (hb c) (prod_map_sub_prod_map_telescope_length a b ha hb hab l)
    rw [List.length_cons]
    exact add_mem (lengthFiltration_antitone (le_of_eq (by ring)) h1) (lengthFiltration_antitone (le_of_eq (by ring)) h2)

theorem map_sub_self_mem_lengthFiltration (T : SurfaceWordRing p g w n →+* SurfaceWordRing p g w n) (t : ℕ)
    (hT : ∀ i, T (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) ∈ SurfaceLengthFiltration p g w n 1)
    (hd : ∀ i, T (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) - SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) ∈
      SurfaceLengthFiltration p g w n (1 + t))
    (j : ℕ) (u : SurfaceWordRing p g w n) (hu : u ∈ SurfaceLengthFiltration p g w n j) :
    T u - u ∈ SurfaceLengthFiltration p g w n (j + t) := by
  obtain ⟨P, hP, rfl⟩ := hu
  rw [TruncCoef.expand P, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun v _ => ?_
  obtain ⟨q, hq⟩ := hP v
  have hwt : freeMonoidWordWeight (fun _ : SL g => 1) v = v.toList.length := by
    simp [freeMonoidWordWeight, List.map_const', List.sum_replicate]
  have hword : SurfaceWordRing.mk p g w n (word ℤ v) =
      (v.toList.map fun i => SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)).prod := by
    rw [word, map_list_prod, List.map_map]; rfl
  have hTw : T (SurfaceWordRing.mk p g w n (word ℤ v)) =
      (v.toList.map fun i => T (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i))).prod := by
    rw [hword, map_list_prod, List.map_map]; rfl
  have hD : T (SurfaceWordRing.mk p g w n (word ℤ v)) - SurfaceWordRing.mk p g w n (word ℤ v) ∈
      SurfaceLengthFiltration p g w n (v.toList.length + t) := by
    rw [hTw, hword]
    exact prod_map_sub_prod_map_telescope_length _ _ hT (fun i => letter_mem_lengthFiltration_one i) hd v.toList
  rw [map_zsmul, map_zsmul, ← zsmul_sub, hq, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, mul_assoc]
  refine lengthFiltration_antitone ?_ (mul_mem_lengthFiltration_add (pow_mem_lengthFiltration prime_mem_lengthFiltration_one _)
    (mul_mem_lengthFiltration_left _ hD))
  rw [hwt]
  generalize v.toList.length = W
  omega

end

end MagnusRankThree
end PadicSections
