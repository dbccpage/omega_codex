import Gln.GaussianModel.AllRanks.Heights.ShortVectors.IntegerSizes
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Grand.Pencil
open Finset Matrix NumberField Module
open RankTwoForms.Lattices.PrimeSums (len frame len_nonneg cube mem_cube card_cube)

theorem exists_kernel_off {ι κ : Type} [Fintype ι] [AddCommGroup κ] [Fintype κ] (φ : (ι → ℤ) →+ κ) {C k : ℕ} (l : Fintype.card κ < C * k ^ Fintype.card ι)
    (h : ∀ v : ι → ℤ, (∀ i, |v i| ≤ Fintype.card ι * k) → φ v = 0 → v = 0) {u : ι → ℤ} (n : u ≠ 0) :
    ∃ v : ι → ℤ, (∀ i, |v i| ≤ C * k) ∧ φ v = 0 ∧ u ⬝ᵥ v ≠ 0 := by
  classical
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, top⟩ := Finite.exists_max fun i => |u i|
  have uj : 0 < |u j| := (abs_pos.2 n).trans_le (top i)
  have kC : (k : ℤ) ≤ C * k := mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by rintro rfl; simp at l))
  have km : (k : ℤ) ≤ Fintype.card ι * k := mod_cast Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨y, s, y', s', ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (t := univ)
    (s := Fintype.piFinset fun i => range ((if i = j then C else 1) * k)) (f := fun y => φ fun i => y i)
    (by simp only [Fintype.card_piFinset, card_range, prod_mul_distrib]; simpa using l) (by simp)
  simp only [Fintype.mem_piFinset, mem_range] at s s'
  rw [← sub_eq_zero, ← map_sub] at e
  set v : ι → ℤ := (fun i => (y i : ℤ)) - fun i => (y' i : ℤ) with hv
  have c (i) : |v i| ≤ ((if i = j then C else 1) * k : ℕ) := by have := s i; have := s' i; simp only [hv, Pi.sub_apply, abs_le]; omega
  refine ⟨v, fun i => (c i).trans (by split_ifs <;> simp [kC]), e, fun z => ?_⟩
  have vj : |v j| ≤ Fintype.card ι * k := le_of_mul_le_mul_left (a := |u j|) (by
    rw [dotProduct, ← add_sum_erase _ _ (mem_univ j), add_eq_zero_iff_eq_neg] at z
    grw [← abs_mul, z, abs_neg, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (|u j| * k) fun i n => ?_, card_le_univ]
    · simp [mul_left_comm]
    · grw [abs_mul, top i, c i, ite_eq_right (ne_of_mem_erase n), one_mul]) uj
  have z := h v (fun i => if n : i = j then n ▸ vj else (c i).trans (by simpa [n] using km)) e
  exact ne (funext fun i => by simpa [hv, sub_eq_zero] using congrFun z i)

variable {K κ : Type} [Field K] [NumberField K] [Field κ] [Fintype κ] (ρ : 𝓞 K →+* κ) {m k C : ℕ}

theorem len_le_iff {a : 𝓞 K} : len a ≤ k ↔ ∀ i, |frame.repr a i| ≤ k := by
  simp only [len, pi_norm_le_iff_of_nonneg k.cast_nonneg, Int.norm_eq_abs, Basis.equivFun_apply]; norm_cast

def planeForm (x : Fin m → κ) : (Fin (m + 1) → 𝓞 K) →+ κ := .mk' (fun w => ρ (w 0) - (fun i => ρ (w i.succ)) ⬝ᵥ x) fun _ _ => by
  simp only [Pi.add_apply, map_add, dotProduct, add_mul, sum_add_distrib]; ring

omit [NumberField K] [Fintype κ] in
theorem planeForm_eq_zero {x : Fin m → κ} {w} : planeForm ρ x w = 0 ↔ ρ (w 0) = (fun i => ρ (w i.succ)) ⬝ᵥ x := sub_eq_zero

open Classical in
theorem card_solutions_le {w : Fin (m + 1) → κ} (n : w ≠ 0) : #{x | w 0 = (fun i : Fin m => w i.succ) ⬝ᵥ x} * Fintype.card κ ≤ Fintype.card κ ^ m := by
  by_cases! z : ∀ i : Fin m, w i.succ = 0
  · simp [z, show w 0 ≠ 0 from fun e => n (funext (Fin.cases e z))]
  obtain ⟨j, n⟩ := z
  have := card_le_card_of_injOn (s := univ.filter (w 0 = (fun i : Fin m => w i.succ) ⬝ᵥ ·) ×ˢ (univ : Finset κ)) (t := univ) (fun x => x.1 + Pi.single j x.2) (by simp) <| by
    rintro ⟨x, c⟩ h ⟨y, d⟩ h' e
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod] at h h' e
    obtain rfl : c = d := by simpa [← h.1.out, ← h'.1.out, n] using congrArg ((fun i : Fin m => w i.succ) ⬝ᵥ ·) e
    simpa using e
  simpa using this

theorem exists_sparse_over (l : 2 * (2 * k + 1) ^ ((m + 1) * finrank ℚ K) ≤ Fintype.card κ) (small : ∀ a, len a ≤ k → ρ a = 0 → a = 0) :
    ∃ S : Finset (Fin m → κ), Fintype.card κ ^ m ≤ 2 * #S ∧ ∀ x ∈ S, ∀ w, (∀ i, len (w i) ≤ k) → planeForm ρ x w = 0 → w = 0 := by
  classical
  let B : Finset (Fin (m + 1) → 𝓞 K) := (Fintype.piFinset fun _ => cube 0 k).erase 0
  have mem {w} : w ∈ B ↔ w ≠ 0 ∧ ∀ i, len (w i) ≤ k := by simp [B, mem_cube]
  let N := B.biUnion fun w => {x : Fin m → κ | ρ (w 0) = (fun i => ρ (w i.succ)) ⬝ᵥ x}
  have card : #(cube (0 : 𝓞 K) k) = (2 * k + 1) ^ finrank ℚ K := Nat.cast_injective (R := ℝ) (by rw [card_cube, max_eq_left (by positivity)]; simp)
  have b : #B ≤ (2 * k + 1) ^ ((m + 1) * finrank ℚ K) := card_erase_le.trans_eq (by simp [card, pow_mul'])
  have n : #N * Fintype.card κ ≤ #B * Fintype.card κ ^ m := by
    grw [card_biUnion_le, sum_mul]
    exact sum_le_card_nsmul _ _ _ fun w h => card_solutions_le (w := fun i => ρ (w i)) fun e =>
      (mem.1 h).1 (funext fun i => small _ ((mem.1 h).2 i) (congrFun e i))
  refine ⟨Nᶜ, ?_, fun x h w s o => by_contra fun n => mem_compl.1 h (mem_biUnion.2 ⟨w, mem.2 ⟨n, s⟩, by simpa [planeForm_eq_zero] using o⟩)⟩
  have : 2 * #N ≤ Fintype.card κ ^ m := Nat.le_of_mul_le_mul_right (c := Fintype.card κ) (by grw [mul_assoc, n, b, ← mul_assoc, l, mul_comm]) Fintype.card_pos
  simp [card_compl]; omega

section
variable {ρ} {x : Fin m → κ} (l : Fintype.card κ < C * k ^ ((m + 1) * finrank ℚ K))
  (h : ∀ w, (∀ i, len (w i) ≤ ((m + 1) * finrank ℚ K * k : ℕ)) → planeForm ρ x w = 0 → w = 0)
include l h

theorem exists_off_over {u : Fin m → 𝓞 K} (n : u ≠ 0) : ∃ w, ((∀ i, len (w i) ≤ (C * k : ℕ)) ∧ planeForm ρ x w = 0) ∧ u ⬝ᵥ Fin.tail w ≠ 0 := by
  classical
  let b := Pi.basis fun _ : Fin (m + 1) => frame (K := K)
  have size {v} {k : ℕ} : (∀ i, len (b.equivFun.symm v i) ≤ k) ↔ ∀ i, |v i| ≤ k := by
    obtain ⟨w, rfl⟩ := b.equivFun.surjective v
    simp only [LinearEquiv.symm_apply_apply, len_le_iff, Sigma.forall]; simp [b]
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  obtain ⟨a, n⟩ := not_forall.1 (frame.forall_coord_eq_zero_iff.not.2 n)
  let f : (Fin (m + 1) → 𝓞 K) →+ ℤ := .mk' (fun w => frame.coord a (u ⬝ᵥ Fin.tail w)) fun v w => by rw [← map_add, ← dotProduct_add]; rfl
  have e v : (fun i => f (b i)) ⬝ᵥ v = f (b.equivFun.symm v) := by
    simp only [Basis.equivFun_symm_apply, map_sum, map_zsmul, smul_eq_mul, dotProduct, mul_comm]
  obtain ⟨v, s, z, o⟩ := exists_kernel_off ((planeForm ρ x).comp b.equivFun.symm.toAddMonoidHom) (C := C) (k := k) (by simpa using l)
    (fun v s z => b.equivFun.symm.map_eq_zero_iff.1 (h _ (size.2 (by simpa using s)) z)) (u := fun i => f (b i)) fun z => n (by
      have := e (b.equivFun (Fin.cons 0 (Pi.single j 1)))
      rw [z, LinearEquiv.symm_apply_apply] at this
      simpa [f] using this.symm)
  exact ⟨b.equivFun.symm v, ⟨size.2 (mod_cast s), z⟩, fun z => o ((e v).trans ((congrArg (frame.coord a) z).trans (map_zero _)))⟩

theorem exists_rows_over (s : Finset (Fin m)) : ∃ A : Matrix (Fin m) (Fin m) (𝓞 K), A.det ≠ 0 ∧
    ∀ i ∈ s, ∃ w, ((∀ i, len (w i) ≤ (C * k : ℕ)) ∧ planeForm ρ x w = 0) ∧ A i = Fin.tail w := by
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert i s n ih =>
    obtain ⟨A, d, o⟩ := ih
    have e (v) : (A.updateRow i v).det = Aᵀ.adjugate i ⬝ᵥ v := by rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec]; rfl
    obtain ⟨w, a, z⟩ := exists_off_over l h (u := Aᵀ.adjugate i) fun z => d (by simpa [z] using e (A i))
    refine ⟨A.updateRow i (Fin.tail w), by rwa [e], forall_mem_insert .. |>.2 ⟨⟨w, a, by simp⟩, fun j t => ?_⟩⟩
    rw [updateRow_ne (ne_of_mem_of_not_mem t n)]; exact o j t

end

theorem map_det_mul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : Matrix (Fin m) (Fin m) R} {b : Fin m → R} {y} (e : A.map f *ᵥ y = f ∘ b) (i) :
    f A.det * y i = f ((A.adjugate *ᵥ b) i) := by
  rw [f.map_mulVec, ← e, ← f.mapMatrix_apply, f.map_adjugate, mulVec_mulVec, f.mapMatrix_apply, adjugate_mul, smul_mulVec, one_mulVec, f.map_det]; rfl

def SpannedOver (B : ℝ) (y : Fin m → K) : Prop := ∃ (A : Matrix (Fin m) (Fin m) (𝓞 K)) (b : Fin m → 𝓞 K), A.det ≠ 0 ∧ (∀ i j, house (A i j : K) ≤ B) ∧
  (∀ i, house (b i : K) ≤ B) ∧ A.map (algebraMap _ K) *ᵥ y = algebraMap _ K ∘ b

theorem exists_lifts {B : ℝ} (lo : 2 * (2 * ((m + 1) * finrank ℚ K * k) + 1) ^ ((m + 1) * finrank ℚ K) ≤ Fintype.card κ)
    (hi : Fintype.card κ < C * k ^ ((m + 1) * finrank ℚ K)) (size : ∀ a : 𝓞 K, len a ≤ (C * k : ℕ) → house (a : K) ≤ B)
    (small : ∀ a, len a ≤ ((m + 1) * finrank ℚ K * k : ℕ) ∨ house (a : K) ≤ m.factorial * B ^ m → ρ a = 0 → a = 0) :
    ∃ Y : Finset (Fin m → K), Fintype.card κ ^ m ≤ 2 * #Y ∧ ∀ y ∈ Y, SpannedOver B y := by
  classical
  obtain ⟨S, s, h⟩ := exists_sparse_over ρ lo fun a l => small a (.inl l)
  let f := algebraMap (𝓞 K) K
  have key (x) (n : x ∈ S) : ∃ (y : Fin m → K) (d : 𝓞 K) (u : Fin m → 𝓞 K), SpannedOver B y ∧ ρ d ≠ 0 ∧ (∀ i, f d * y i = f (u i)) ∧ ∀ i, ρ d * x i = ρ (u i) := by
    obtain ⟨A, d, o⟩ := exists_rows_over hi (h x n) univ
    choose w o row using fun i => o i (mem_univ i)
    obtain ⟨y, e⟩ := (mulVec_surjective_iff_isUnit (A := f.mapMatrix A)).2
      ((isUnit_iff_isUnit_det _).2 (f.map_det A ▸ .mk0 _ (RingOfIntegers.coe_ne_zero_iff.2 d))) (f ∘ (w · 0))
    have le (i j) : house (A i j : K) ≤ B := by rw [row]; exact size _ ((o i).1 _)
    exact ⟨y, A.det, _, ⟨A, (w · 0), d, le, fun i => size _ ((o i).1 0), e⟩, fun z => d (small _ (.inr (house_det_le le)) z), map_det_mul f e,
      map_det_mul ρ (funext fun i => .trans (by simp [mulVec, row, Fin.tail]) ((planeForm_eq_zero ρ).1 (o i).2).symm)⟩
  choose! y d u sp n e e' using key
  refine ⟨S.image y, ?_, forall_mem_image.2 sp⟩
  rwa [card_image_of_injOn fun x a x' a' q => funext fun i => ?_]
  have : d x' * u x i = d x * u x' i := RingOfIntegers.coe_injective (by rw [map_mul, map_mul, ← e x a, ← e x' a', q]; ring)
  have := congrArg ρ this
  rwa [map_mul, map_mul, ← e' x a, ← e' x' a', mul_left_comm, mul_right_inj' (n x a), mul_right_inj' (n x' a')] at this

variable (K) in
theorem exists_planes_over (pos : 0 < m) : ∃ C : ℝ, ∀ X ≥ (1 : ℝ),
    ∃ Y : Finset (Fin m → K), X ^ ((m + 1) * finrank ℚ K * m) < #Y ∧ ∀ y ∈ Y, SpannedOver (C * X) y := by
  obtain ⟨H, -, size⟩ := exists_house_le_len K
  obtain ⟨D, prime⟩ := exists_prime_near K
  obtain ⟨N, hN⟩ : ∃ N, (m + 1) * finrank ℚ K = N := ⟨_, rfl⟩
  obtain ⟨C, c⟩ := exists_gt (D * (2 * (2 * N + 1) ^ N))
  obtain ⟨E, e₁, e₂⟩ := exists_ge_ge (H * N) (m.factorial * (H * C) ^ m)
  refine ⟨H * C * (E + 2), fun X one => ?_⟩
  obtain ⟨k, k₁, k₂, k₃⟩ : ∃ k : ℕ, X ≤ k ∧ E < k ∧ k ≤ (E + 2) * X := by
    have : (0 : ℝ) ≤ E := by positivity
    refine ⟨E + ⌈X⌉₊, ?_, by simp; linarith, ?_⟩ <;> push_cast <;> nlinarith [Nat.le_ceil X, Nat.ceil_lt_add_one (zero_le_one.trans one)]
  have k₀ : 0 < k := by omega
  obtain ⟨P, _, p₁, p₂⟩ := prime (2 * (2 * (N * k) + 1) ^ N) (by positivity)
  have N₀ : 0 < N := hN ▸ Nat.mul_pos m.succ_pos finrank_pos
  have p₃ : 2 * k ^ N < P.absNorm := lt_of_le_of_lt (by gcongr; nlinarith) p₁
  have p₄ : P.absNorm < C * k ^ N := calc
    _ ≤ D * (2 * ((2 * N + 1) * k) ^ N) := p₂.trans (by gcongr; nlinarith)
    _ < _ := by rw [mul_pow]; nlinarith [pow_pos k₀ N]
  let := Ideal.Quotient.field P
  have := P.absNorm_ne_zero_iff.1 (by omega)
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have card : Fintype.card (𝓞 K ⧸ P) = P.absNorm := Nat.card_eq_fintype_card.symm
  subst hN
  obtain ⟨Y, many, sp⟩ := exists_lifts (Ideal.Quotient.mk P) (m := m) (k := k) (C := C) (B := H * C * k) (card ▸ p₁.le) (card ▸ p₄)
    (fun a l => by grw [size, l]; simp [mul_assoc]) fun a l z => eq_zero_of_house (Ideal.Quotient.eq_zero_iff_mem.1 z) (by
      have : house (a : K) ≤ k ^ (m + 1) := by
        obtain l | l := l
        · grw [size, l]; norm_cast; grw [← mul_assoc, e₁, k₂.le, pow_succ, ← Nat.le_self_pow pos.ne' k]
        · grw [l]; norm_cast; grw [mul_pow, ← mul_assoc, e₂, k₂.le, ← pow_succ']
      refine (pow_le_pow_left₀ (house_nonneg _) this _).trans_lt ?_
      rw [← pow_mul]; norm_cast; omega)
  have le : (H * C * k : ℝ) ≤ H * C * (E + 2) * X := by grw [k₃, ← mul_assoc]
  refine ⟨Y, ?_, fun y n => let ⟨A, b, d, p, q, e⟩ := sp y n; ⟨A, b, d, fun i j => (p i j).trans le, fun i => (q i).trans le, e⟩⟩
  grw [k₁]; norm_cast
  have := Nat.pow_lt_pow_left p₃ pos.ne'
  rw [card] at many
  grw [mul_pow, ← Nat.le_self_pow pos.ne' 2, ← pow_mul] at this; omega

end Grand.Pencil
