import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Defs

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}

section LUVLagAux
open Polynomial

def PadicLagrangeInterpolation.q {R : Type} [CommRing R] (w : R) (a : ℕ) (z : Fin a) : R[X] :=
  ∏ s ∈ Finset.univ.erase z, (X - C (w + ((s : ℕ) : R)))

def PadicLagrangeInterpolation.d (a : ℕ) (z : Fin a) : ℤ := (-1) ^ (a - 1 - (z : ℕ)) * ((a - 1).choose (z : ℕ) : ℤ)

theorem PadicLagrangeInterpolation.card {a : ℕ} (z : Fin a) : (Finset.univ.erase z).card = a - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]

theorem PadicLagrangeInterpolation.fact0 (j : ℕ) : ∏ s ∈ Finset.range j, ((j : ℤ) - (s : ℤ)) = (j.factorial : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ']
    push_cast
    have h : ∀ s ∈ Finset.range j, ((j : ℤ) + 1 - ((s : ℤ) + 1)) = (j : ℤ) - s := fun s _ => by ring
    rw [Finset.prod_congr rfl h, ih, Nat.factorial_succ]; push_cast; ring

theorem PadicLagrangeInterpolation.fact1 (j m : ℕ) :
    ∏ s ∈ Finset.range (j + 1 + m), (if s = j then (1 : ℤ) else ((j : ℤ) - (s : ℤ))) =
      (-1) ^ m * (j.factorial : ℤ) * (m.factorial : ℤ) := by
  induction m with
  | zero =>
    rw [add_zero, Finset.prod_range_succ, if_pos rfl, mul_one,
      Finset.prod_congr rfl (g := fun s : ℕ => (j : ℤ) - (s : ℤ))
        (fun s hs => if_neg (Finset.mem_range.1 hs).ne), PadicLagrangeInterpolation.fact0]
    simp
  | succ m ih =>
    rw [← add_assoc, Finset.prod_range_succ, ih, if_neg (by omega), Nat.factorial_succ]
    push_cast; ring

theorem PadicLagrangeInterpolation.cval (a : ℕ) (j : Fin a) :
    (PadicLagrangeInterpolation.d a j : ℤ) * ∏ s ∈ Finset.univ.erase j, (((j : ℕ) : ℤ) - ((s : ℕ) : ℤ)) =
      ((a - 1).factorial : ℤ) := by
  have h1 : ∏ s ∈ Finset.univ.erase j, (((j : ℕ) : ℤ) - ((s : ℕ) : ℤ)) =
      ∏ s : Fin a, (if (s : ℕ) = (j : ℕ) then (1 : ℤ) else (((j : ℕ) : ℤ) - ((s : ℕ) : ℤ))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl, one_mul]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [if_neg]; exact fun h => (Finset.ne_of_mem_erase hs) (Fin.ext h)
  have h2 : ∏ s : Fin a, (if (s : ℕ) = (j : ℕ) then (1 : ℤ) else (((j : ℕ) : ℤ) - ((s : ℕ) : ℤ))) =
      ∏ s ∈ Finset.range a, (if s = (j : ℕ) then (1 : ℤ) else (((j : ℕ) : ℤ) - (s : ℤ))) :=
    Fin.prod_univ_eq_prod_range (fun s => if s = (j : ℕ) then (1 : ℤ) else (((j : ℕ) : ℤ) - (s : ℤ))) a
  have h3 := PadicLagrangeInterpolation.fact1 (j : ℕ) (a - 1 - (j : ℕ))
  rw [show (j : ℕ) + 1 + (a - 1 - (j : ℕ)) = a by omega] at h3
  have hc := Nat.choose_mul_factorial_mul_factorial (show (j : ℕ) ≤ a - 1 by omega)
  have hc' : ((a - 1).choose (j : ℕ) : ℤ) * ((j : ℕ).factorial : ℤ) * ((a - 1 - (j : ℕ)).factorial : ℤ) =
      ((a - 1).factorial : ℤ) := by exact_mod_cast hc
  have hs : ((-1 : ℤ) ^ (a - 1 - (j : ℕ))) * (-1) ^ (a - 1 - (j : ℕ)) = 1 := by
    rw [← mul_pow]; norm_num
  rw [h1, h2, h3, PadicLagrangeInterpolation.d]
  linear_combination (((a - 1).choose (j : ℕ) : ℤ) * ((j : ℕ).factorial : ℤ) *
    ((a - 1 - (j : ℕ)).factorial : ℤ)) * hs + hc'

theorem PadicLagrangeInterpolation.q_eval {R : Type} [CommRing R] (w t : R) {a : ℕ} (z : Fin a) :
    (PadicLagrangeInterpolation.q w a z).eval t = ∏ s ∈ Finset.univ.erase z, (t - (w + ((s : ℕ) : R))) := by
  simp only [PadicLagrangeInterpolation.q, eval_prod, eval_sub, eval_X, eval_C]

theorem PadicLagrangeInterpolation.q_eval_ne {R : Type} [CommRing R] (w : R) {a : ℕ} (z j : Fin a) (h : j ≠ z) :
    (PadicLagrangeInterpolation.q w a z).eval (w + ((j : ℕ) : R)) = 0 := by
  rw [PadicLagrangeInterpolation.q_eval]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩) (by ring)

theorem PadicLagrangeInterpolation.q_eval_self {R : Type} [CommRing R] (w : R) {a : ℕ} (j : Fin a) :
    (PadicLagrangeInterpolation.d a j : R) * (PadicLagrangeInterpolation.q w a j).eval (w + ((j : ℕ) : R)) = ((a - 1).factorial : R) := by
  have h := congrArg (fun x : ℤ => (x : R)) (PadicLagrangeInterpolation.cval a j)
  push_cast at h
  rw [PadicLagrangeInterpolation.q_eval, ← h]
  congr 1
  exact Finset.prod_congr rfl fun s _ => by ring

theorem PadicLagrangeInterpolation.ident0 (a y : ℕ) (hy : y < a) :
    ∑ z : Fin a, C ((PadicLagrangeInterpolation.d a z : ℤ) : Polynomial ℤ) * PadicLagrangeInterpolation.q (X : Polynomial ℤ) a z *
        C (((X : Polynomial ℤ) + (((z : ℕ)) : Polynomial ℤ)) ^ y) =
      C (((a - 1).factorial : Polynomial ℤ)) * (X : Polynomial (Polynomial ℤ)) ^ y := by
  apply sub_eq_zero.1
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun j : Fin a => (X : Polynomial ℤ) + (((j : ℕ)) : Polynomial ℤ))
  · intro i j h
    simp only [add_right_inj, Nat.cast_inj] at h
    exact Fin.ext h
  · intro j
    rw [eval_sub, eval_finset_sum, Finset.sum_eq_single j]
    · simp only [eval_mul, eval_C, eval_pow, eval_X]
      have h := PadicLagrangeInterpolation.q_eval_self (X : Polynomial ℤ) j
      linear_combination ((X : Polynomial ℤ) + (((j : ℕ)) : Polynomial ℤ)) ^ y * h
    · intro z _ hz
      simp only [eval_mul, eval_C]
      rw [PadicLagrangeInterpolation.q_eval_ne _ z j (Ne.symm hz), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt ?_ (lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) hy))
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := a - 1) fun z _ => ?_) (by omega)
    refine (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
    rw [PadicLagrangeInterpolation.q, natDegree_finsetProd_X_sub_C_eq_card, PadicLagrangeInterpolation.card]

theorem PadicLagrangeInterpolation.ident {R : Type} [CommRing R] (w : R) (a y : ℕ) (hy : y < a) :
    ∑ z : Fin a, C ((PadicLagrangeInterpolation.d a z : R)) * PadicLagrangeInterpolation.q w a z * C ((w + ((z : ℕ) : R)) ^ y) =
      C (((a - 1).factorial : R)) * X ^ y := by
  have h := congrArg (Polynomial.mapRingHom (Polynomial.eval₂RingHom (Int.castRingHom R) w))
    (PadicLagrangeInterpolation.ident0 a y hy)
  simp only [PadicLagrangeInterpolation.q, map_sum, map_mul, map_prod, map_sub, map_pow, Polynomial.coe_mapRingHom,
    Polynomial.map_C, Polynomial.map_X] at h
  simpa [PadicLagrangeInterpolation.q] using h

theorem PadicLagrangeInterpolation.coeff_mem {A : Type} [CommRing A] (V : Subring A) (π : A) (hπ : π ∈ V) (M : ℕ) (w : A)
    (hw : π ^ M * w ∈ V) {a : ℕ} (z : Fin a) (x : ℕ) : π ^ (M * (a - 1)) * (PadicLagrangeInterpolation.q w a z).coeff x ∈ V := by
  have hC : ∀ r ∈ V, C r ∈ (Polynomial.mapRingHom V.subtype).range := fun r hr => ⟨C ⟨r, hr⟩, by simp⟩
  have hX : (X : A[X]) ∈ (Polynomial.mapRingHom V.subtype).range := ⟨X, by simp⟩
  have he : C (π ^ (M * (a - 1))) * PadicLagrangeInterpolation.q w a z =
      ∏ s ∈ Finset.univ.erase z, (C (π ^ M) * (X - C (w + ((s : ℕ) : A)))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, PadicLagrangeInterpolation.card, ← C_pow, ← pow_mul]; rfl
  have hm : C (π ^ (M * (a - 1))) * PadicLagrangeInterpolation.q w a z ∈ (Polynomial.mapRingHom V.subtype).range := by
    rw [he]
    refine Subring.prod_mem _ fun s _ => ?_
    rw [mul_sub, ← C_mul]
    refine sub_mem (mul_mem (hC _ (pow_mem hπ M)) hX) (hC _ ?_)
    rw [mul_add]; exact add_mem hw (mul_mem (pow_mem hπ M) (natCast_mem V _))
  obtain ⟨r, hr⟩ := hm
  rw [← Polynomial.coeff_C_mul, ← hr, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact (r.coeff x).2

theorem PadicLagrangeInterpolation.eval_mem {A : Type} [CommRing A] (V : Subring A) (π : A) (hπ : π ∈ V) (M : ℕ) (w t : A)
    (hw : π ^ M * w ∈ V) (ht : π ^ M * t ∈ V) {a : ℕ} (z : Fin a) :
    π ^ (M * (a - 1)) * (PadicLagrangeInterpolation.q w a z).eval t ∈ V := by
  rw [PadicLagrangeInterpolation.q_eval, pow_mul, ← PadicLagrangeInterpolation.card z, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Subring.prod_mem _ fun s _ => ?_
  rw [mul_sub, mul_add]
  exact sub_mem ht (add_mem hw (mul_mem (pow_mem hπ M) (natCast_mem V _)))

theorem PadicLagrangeInterpolation.e1 (M a : ℕ) (h : 1 ≤ a) : M + 1 + M * (a - 1) + (a - 1) = (M + 1) * a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]; ring

theorem PadicLagrangeInterpolation.e2 (M a : ℕ) (h : 1 ≤ a) : M * a + M + 1 + M * (a - 1) + (a - 1) = (2 * M + 1) * a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]; ring

theorem PadicLagrangeInterpolation.one {A : Type} [CommRing A] (V : Subring A) (π : A) (hπ : π ∈ V) (v : A) (hv : v ∈ V)
    (M a : ℕ) (ha : v * ((a - 1).factorial : A) = π ^ (a - 1)) (w w' : A) (hw : π ^ M * w ∈ V)
    (hw' : π ^ M * w' ∈ V) :
    ∃ I T : Fin a → Fin a → A, (∀ x y, I x y ∈ V ∧ T x y ∈ V) ∧
      (∀ x y : Fin a, ∑ z, I x z * (w + ((z : ℕ) : A)) ^ (y : ℕ) = if x = y then π ^ ((M + 1) * a) else 0) ∧
      (∀ x y : Fin a, ∑ z, T x z * (w + ((z : ℕ) : A)) ^ (y : ℕ) =
        π ^ ((2 * M + 1) * a) * (w' + ((x : ℕ) : A)) ^ (y : ℕ)) ∧
      ∀ J : Ideal A, w' - w ∈ J → (∀ x y : Fin a, x ≠ y → T x y ∈ J) ∧
        ∀ x : Fin a, T x x - π ^ ((2 * M + 1) * a) ∈ J := by
  have hxw : ∀ x : Fin a, π ^ M * (w' + ((x : ℕ) : A)) ∈ V := fun x => by
    rw [mul_add]; exact add_mem hw' (mul_mem (pow_mem hπ M) (natCast_mem V _))
  refine ⟨fun x z => π ^ (M + 1) * v * (PadicLagrangeInterpolation.d a z : A) * (π ^ (M * (a - 1)) * (PadicLagrangeInterpolation.q w a z).coeff x),
    fun x z => π ^ (M * a + M + 1) * v * (PadicLagrangeInterpolation.d a z : A) *
      (π ^ (M * (a - 1)) * (PadicLagrangeInterpolation.q w a z).eval (w' + ((x : ℕ) : A))), ?_, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨mul_mem (mul_mem (mul_mem (pow_mem hπ _) hv) (intCast_mem V _))
        (PadicLagrangeInterpolation.coeff_mem V π hπ M w hw y x),
      mul_mem (mul_mem (mul_mem (pow_mem hπ _) hv) (intCast_mem V _))
        (PadicLagrangeInterpolation.eval_mem V π hπ M w _ hw (hxw x) y)⟩
  · intro x y
    dsimp only
    have h1 : 1 ≤ a := x.pos
    have hc := congrArg (fun p => Polynomial.coeff p (x : ℕ)) (PadicLagrangeInterpolation.ident w a (y : ℕ) y.2)
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow] at hc
    have hs : ∑ z : Fin a, π ^ (M + 1) * v * (PadicLagrangeInterpolation.d a z : A) *
          (π ^ (M * (a - 1)) * (PadicLagrangeInterpolation.q w a z).coeff (x : ℕ)) * (w + ((z : ℕ) : A)) ^ (y : ℕ) =
        π ^ (M + 1) * v * π ^ (M * (a - 1)) * ∑ z : Fin a, (PadicLagrangeInterpolation.d a z : A) *
          (PadicLagrangeInterpolation.q w a z).coeff (x : ℕ) * (w + ((z : ℕ) : A)) ^ (y : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    have hp : π ^ ((M + 1) * a) = π ^ (M + 1) * π ^ (M * (a - 1)) * π ^ (a - 1) := by
      rw [← pow_add, ← pow_add, PadicLagrangeInterpolation.e1 M a h1]
    rw [hs, hc]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl, hp]
      linear_combination (π ^ (M + 1) * π ^ (M * (a - 1))) * ha
    · rw [if_neg (fun h => hxy (Fin.ext h)), if_neg hxy, mul_zero, mul_zero]
  · intro x y
    dsimp only
    have h1 : 1 ≤ a := x.pos
    have hc := congrArg (Polynomial.eval (w' + ((x : ℕ) : A))) (PadicLagrangeInterpolation.ident w a (y : ℕ) y.2)
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hc
    have hs : ∑ z : Fin a, π ^ (M * a + M + 1) * v * (PadicLagrangeInterpolation.d a z : A) *
          (π ^ (M * (a - 1)) * (PadicLagrangeInterpolation.q w a z).eval (w' + ((x : ℕ) : A))) * (w + ((z : ℕ) : A)) ^ (y : ℕ) =
        π ^ (M * a + M + 1) * v * π ^ (M * (a - 1)) * ∑ z : Fin a, (PadicLagrangeInterpolation.d a z : A) *
          (PadicLagrangeInterpolation.q w a z).eval (w' + ((x : ℕ) : A)) * (w + ((z : ℕ) : A)) ^ (y : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    have hp : π ^ ((2 * M + 1) * a) = π ^ (M * a + M + 1) * π ^ (M * (a - 1)) * π ^ (a - 1) := by
      rw [← pow_add, ← pow_add, PadicLagrangeInterpolation.e2 M a h1]
    rw [hs, hc, hp]
    linear_combination ((w' + ((x : ℕ) : A)) ^ (y : ℕ) * π ^ (M * a + M + 1) * π ^ (M * (a - 1))) * ha
  · intro J hJ
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · dsimp only
      refine J.mul_mem_left _ (J.mul_mem_left _ ?_)
      rw [PadicLagrangeInterpolation.q_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ x⟩)]
      refine J.mul_mem_right _ ?_
      rw [show w' + ((x : ℕ) : A) - (w + ((x : ℕ) : A)) = w' - w by ring]; exact hJ
    · dsimp only
      have h1 : 1 ≤ a := x.pos
      have hd := PadicLagrangeInterpolation.q_eval_self w x
      obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (w' + ((x : ℕ) : A)) (w + ((x : ℕ) : A)) (PadicLagrangeInterpolation.q w a x)
      have hp : π ^ ((2 * M + 1) * a) = π ^ (M * a + M + 1) * π ^ (M * (a - 1)) * π ^ (a - 1) := by
        rw [← pow_add, ← pow_add, PadicLagrangeInterpolation.e2 M a h1]
      have key : π ^ (M * a + M + 1) * v * (PadicLagrangeInterpolation.d a x : A) *
            (π ^ (M * (a - 1)) * (PadicLagrangeInterpolation.q w a x).eval (w' + ((x : ℕ) : A))) - π ^ ((2 * M + 1) * a) =
          π ^ (M * a + M + 1) * v * (PadicLagrangeInterpolation.d a x : A) * π ^ (M * (a - 1)) * ((w' - w) * c) := by
        rw [show w' - w = w' + ((x : ℕ) : A) - (w + ((x : ℕ) : A)) by ring, ← hc]
        linear_combination (π ^ (M * a + M + 1) * v * π ^ (M * (a - 1))) * hd +
          (π ^ (M * a + M + 1) * π ^ (M * (a - 1))) * ha - hp
      rw [key]
      exact J.mul_mem_left _ (J.mul_mem_right _ hJ)

end LUVLagAux

theorem exists_lagrange_interpolation_mod_ideal {A U : Type} [CommRing A] [Fintype U] [DecidableEq U] (V : Subring A) (π : A) (hπ : π ∈ V) (hf : ∀ m : ℕ, ∃ v ∈ V, v * m.factorial = π ^ m) (M : ℕ) (a : U → ℕ)
    (w w' : U → A) (hw : ∀ u, π ^ M * w u ∈ V ∧ π ^ M * w' u ∈ V) : ∃ I T : Matrix (∀ u, Fin (a u)) (∀ u, Fin (a u)) A, (∀ x y, I x y ∈ V ∧ T x y ∈ V) ∧
      (∀ x y, ∑ z, I x z * ∏ u, (w u + (z u : ℕ)) ^ (y u : ℕ) = if x = y then π ^ ((M + 1) * ∑ u, a u) else 0) ∧
      (∀ x y : ∀ u, Fin (a u), ∑ z, T x z * ∏ u, (w u + (z u : ℕ)) ^ (y u : ℕ) = π ^ ((2 * M + 1) * ∑ u, a u) * ∏ u, (w' u + (x u : ℕ)) ^ (y u : ℕ)) ∧
      ∀ (J : Ideal A) x y, (∀ u, w' u - w u ∈ J → x u ≠ y u → T x y ∈ J) ∧ ((∀ u, w' u - w u ∈ J) → T x x - π ^ ((2 * M + 1) * ∑ u, a u) ∈ J) := by
  choose v hvV hvE using fun u => hf (a u - 1)
  choose I1 T1 hIT hI hT hJ using fun u =>
    PadicLagrangeInterpolation.one V π hπ (v u) (hvV u) M (a u) (hvE u) (w u) (w' u) (hw u).1 (hw u).2
  refine ⟨fun x y => ∏ u, I1 u (x u) (y u), fun x y => ∏ u, T1 u (x u) (y u), ?_, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨Subring.prod_mem _ fun u _ => (hIT u (x u) (y u)).1,
      Subring.prod_mem _ fun u _ => (hIT u (x u) (y u)).2⟩
  · intro x y
    calc ∑ z : ∀ u, Fin (a u), (∏ u, I1 u (x u) (z u)) * ∏ u, (w u + ((z u : ℕ) : A)) ^ (y u : ℕ)
        = ∑ z : ∀ u, Fin (a u), ∏ u, (I1 u (x u) (z u) * (w u + ((z u : ℕ) : A)) ^ (y u : ℕ)) :=
          Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib.symm
      _ = ∏ u, ∑ j : Fin (a u), I1 u (x u) j * (w u + ((j : ℕ) : A)) ^ (y u : ℕ) :=
          (Fintype.prod_sum (fun u (j : Fin (a u)) => I1 u (x u) j * (w u + ((j : ℕ) : A)) ^ (y u : ℕ))).symm
      _ = ∏ u, (if x u = y u then π ^ ((M + 1) * a u) else 0) := Finset.prod_congr rfl fun u _ => hI u (x u) (y u)
      _ = if x = y then π ^ ((M + 1) * ∑ u, a u) else 0 := by
          by_cases h : x = y
          · subst h
            rw [if_pos rfl, Finset.prod_congr rfl (fun u _ => if_pos rfl), Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
          · obtain ⟨u, hu⟩ : ∃ u, x u ≠ y u := by
              by_contra hh; push_neg at hh; exact h (funext hh)
            rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ u) (if_neg hu)
  · intro x y
    calc ∑ z : ∀ u, Fin (a u), (∏ u, T1 u (x u) (z u)) * ∏ u, (w u + ((z u : ℕ) : A)) ^ (y u : ℕ)
        = ∑ z : ∀ u, Fin (a u), ∏ u, (T1 u (x u) (z u) * (w u + ((z u : ℕ) : A)) ^ (y u : ℕ)) :=
          Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib.symm
      _ = ∏ u, ∑ j : Fin (a u), T1 u (x u) j * (w u + ((j : ℕ) : A)) ^ (y u : ℕ) :=
          (Fintype.prod_sum (fun u (j : Fin (a u)) => T1 u (x u) j * (w u + ((j : ℕ) : A)) ^ (y u : ℕ))).symm
      _ = ∏ u, (π ^ ((2 * M + 1) * a u) * (w' u + ((x u : ℕ) : A)) ^ (y u : ℕ)) :=
          Finset.prod_congr rfl fun u _ => hT u (x u) (y u)
      _ = π ^ ((2 * M + 1) * ∑ u, a u) * ∏ u, (w' u + ((x u : ℕ) : A)) ^ (y u : ℕ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  · intro J x y
    refine ⟨fun u hu hxy => ?_, fun hall => ?_⟩
    · show ∏ u, T1 u (x u) (y u) ∈ J
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
      exact J.mul_mem_right _ ((hJ u J hu).1 _ _ hxy)
    · show ∏ u, T1 u (x u) (x u) - π ^ ((2 * M + 1) * ∑ u, a u) ∈ J
      apply Ideal.Quotient.eq.1
      have each : ∀ u, Ideal.Quotient.mk J (T1 u (x u) (x u)) = Ideal.Quotient.mk J (π ^ ((2 * M + 1) * a u)) :=
        fun u => Ideal.Quotient.eq.2 ((hJ u J (hall u)).2 (x u))
      rw [map_prod, Finset.prod_congr rfl fun u _ => each u, ← map_prod, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

theorem exists_mul_factorial_eq_p_pow (m : ℕ) : ∃ v : ℂ_[p], PadicSubfieldElementCondition k v ∧ v * m.factorial = (p : ℂ_[p]) ^ m := by
  have hm : ((m.factorial : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  refine ⟨algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ m / m.factorial), ⟨IntermediateField.algebraMap_mem k _, ?_⟩, ?_⟩
  · rw [norm_algebraMap', Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
      Padic.valuation_mul (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (inv_ne_zero hm),
      Padic.valuation_pow, Padic.valuation_p, Padic.valuation_inv, Padic.valuation_natCast]
    have := padicValNat_factorial_le (p := p) m
    omega
  · rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_mul, div_mul_cancel₀ _ hm, map_pow, map_natCast]

end MumfordTateTateForms.LU
