import Mathlib
section

open Finset
noncomputable section
namespace DworkFamily.G.TeichmullerCharacterLift

section cs
variable {F L : Type*} [Field F] [Fintype F] [DecidableEq F] [Field L]

omit [Fintype F] [DecidableEq F] in
theorem char_sum {ι : Type*} (ψ : AddChar F L) (S : Finset ι) (g : ι → F) :
    ψ (∑ i ∈ S, g i) = ∏ i ∈ S, ψ (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem add_detect {s : ℕ} (ψ : AddChar F L) (hψ : ψ.IsPrimitive) (f : Fin s → F → L) :
    (Fintype.card F : L) * ∑ y ∈ (univ : Finset (Fin s → F)).filter (fun y => ∑ i, y i = 0), ∏ i, f i (y i)
      = ∑ t : F, ∏ i, ∑ y : F, f i y * ψ (y * t) := by
  have h1 : ∀ t : F, ∏ i, ∑ y : F, f i y * ψ (y * t)
      = ∑ y : Fin s → F, ∏ i, (f i (y i) * ψ (y i * t)) := by
    intro t
    rw [Finset.prod_univ_sum]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y : Fin s → F, ∑ t : F, ∏ i, (f i (y i) * ψ (y i * t))
      = (∏ i, f i (y i)) * (if ∑ i, y i = 0 then (Fintype.card F : L) else 0) := by
    intro y
    simp_rw [Finset.prod_mul_distrib]
    rw [← Finset.mul_sum]
    congr 1
    have h3 : ∀ t, ∏ i, ψ (y i * t) = ψ (t * ∑ i, y i) := by
      intro t
      rw [← char_sum, Finset.mul_sum]
      simp [mul_comm]
    simp_rw [h3]
    rw [AddChar.sum_mulShift (∑ i, y i) hψ]
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp [mul_comm]

omit [DecidableEq F] in
theorem mul_sum_shift_eq_gaussSum (χ : MulChar F L) (ψ : AddChar F L) {t : F} (ht : t ≠ 0) :
    χ t * ∑ y : F, χ y * ψ (y * t) = gaussSum χ ψ := by
  have := gaussSum_mulShift χ ψ (Units.mk0 t ht)
  simp only [Units.val_mk0] at this
  rw [← this, gaussSum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp [AddChar.mulShift_apply, mul_comm]

theorem jac_gauss {s : ℕ} (hs : 0 < s) (χ : Fin s → MulChar F L) (h1 : ∀ i, χ i ≠ 1)
    (hp : ∀ t : F, t ≠ 0 → ∏ i, χ i t = 1) (ψ : AddChar F L) (hψ : ψ.IsPrimitive) :
    (Fintype.card F : L) * ∑ y ∈ (univ : Finset (Fin s → F)).filter (fun y => ∑ i, y i = 0), ∏ i, χ i (y i)
      = ((Fintype.card F : L) - 1) * ∏ i, gaussSum (χ i) ψ := by
  rw [add_detect ψ hψ (fun i => χ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have z : ∏ i, ∑ y : F, χ i y * ψ (y * 0) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hs⟩ : Fin s))
    simp [MulChar.sum_eq_zero_of_ne_one (h1 _)]
  have n : ∀ t ∈ (univ : Finset F).erase 0, ∏ i, ∑ y : F, χ i y * ψ (y * t) = ∏ i, gaussSum (χ i) ψ := by
    intro t ht
    have ht0 := (Finset.mem_erase.1 ht).1
    have := Finset.prod_congr (s₁ := (univ : Finset (Fin s))) rfl (fun i _ => mul_sum_shift_eq_gaussSum (χ i) ψ ht0)
    rw [Finset.prod_mul_distrib, hp t ht0, one_mul] at this
    exact this
  rw [z, zero_add, Finset.sum_congr rfl n, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
  simp

theorem jac_zero [CharZero L] {s : ℕ} (f : Fin s → F → L) (i₀ j₀ : Fin s) (hi : ∀ y, f i₀ y = 1)
    (χ : MulChar F L) (hχ : χ ≠ 1) (hj : ∀ y, f j₀ y = χ y) (ψ : AddChar F L) (hψ : ψ.IsPrimitive) :
    ∑ y ∈ (univ : Finset (Fin s → F)).filter (fun y => ∑ i, y i = 0), ∏ i, f i (y i) = 0 := by
  have hc : (Fintype.card F : L) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine (mul_eq_zero.1 ?_).resolve_left hc
  rw [add_detect ψ hψ f]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t = 0
  · subst ht
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    simp [hj, MulChar.sum_eq_zero_of_ne_one hχ]
  · apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp only [hi, one_mul]
    rw [AddChar.sum_mulShift t hψ]
    simp [ht]

theorem exists_prim [IsAlgClosed L] [CharZero L] : ∃ ψ : AddChar F L, ψ.IsPrimitive := by
  have hne : ringChar L ≠ ringChar F := by
    haveI := ringChar.charP F
    rw [ringChar.eq_zero]
    exact (CharP.char_ne_zero_of_finite F (ringChar F)).symm
  have P := AddChar.FiniteField.primitiveChar F L hne
  obtain ⟨n, c, hc⟩ := P
  haveI : FiniteDimensional L (CyclotomicField n L) :=
    IsCyclotomicExtension.finiteDimensional {(n : ℕ)} L _
  let φ := IsAlgClosed.lift (R := L) (S := CyclotomicField n L) (M := L)
  refine ⟨φ.toRingHom.toMonoidHom.compAddChar c, AddChar.IsPrimitive.of_ne_one ?_⟩
  intro h
  apply hc (one_ne_zero)
  ext x
  have := DFunLike.congr_fun h x
  simp only [MonoidHom.coe_compAddChar, Function.comp, AddChar.one_apply] at this
  simp only [AddChar.mulShift_one, AddChar.one_apply]
  apply φ.toRingHom.injective
  simpa using this

end cs
end DworkFamily.G.TeichmullerCharacterLift
end
end
section

open Finset Polynomial
open scoped Classical
noncomputable section
namespace DworkFamily.G.TeichmullerCharacterLift

structure Ctx {k F L : Type} [Field k] [Field F] [Fintype F] [Field L]
    (ι : F →+* k) (τ : k → L) (m Q e : ℕ) : Prop where
  hm : 0 < m
  hmk : (m : k) ≠ 0
  hQ : Fintype.card F = Q
  he : Q = m * e + 1
  he0 : 0 < e
  hι : ∀ x : k, x ^ Q = x → ∃ y, ι y = x
  t1 : ∀ ζ : k, ζ ^ m = 1 → τ ζ ^ m = 1
  t2 : ∀ ζ ζ' : k, ζ ^ m = 1 → ζ' ^ m = 1 → τ (ζ * ζ') = τ ζ * τ ζ'
  t3 : ∀ ζ : k, ζ ^ m = 1 → τ ζ = 1 → ζ = 1

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Fintype F] [Field L]
  {ι : F →+* k} {τ : k → L} {m Q e : ℕ}

def RR (ι : F →+* k) (m : ℕ) (y : F) : Finset k := nthRootsFinset m (ι y)
def nn (ι : F →+* k) (m Q : ℕ) (ζ : k) (y : F) : ℕ := ((RR ι m y).filter (fun x => x ^ Q = ζ * x)).card
def fc (ι : F →+* k) (τ : k → L) (m e c : ℕ) (y : F) : L :=
  if y = 0 then (if m ∣ c then 1 else 0) else (τ (ι y ^ e) ^ c)⁻¹
def NonzeroSumZeroVectors (F : Type) [Field F] [Fintype F] (s : ℕ) : Finset (Fin s → F) :=
  univ.filter (fun y => y ≠ 0 ∧ ∑ i, y i = 0)

theorem Ctx.prim (C : Ctx ι τ m Q e) : ∃ z : k, IsPrimitiveRoot z m := by
  haveI : NeZero (m : k) := ⟨C.hmk⟩
  haveI : NeZero m := ⟨C.hm.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k m

theorem Ctx.card_roots (C : Ctx ι τ m Q e) {a : k} (ha : a ≠ 0) : (nthRootsFinset m a).card = m := by
  obtain ⟨z, hz⟩ := C.prim
  rw [nthRootsFinset, Multiset.toFinset_card_of_nodup (hz.nthRoots_nodup ha), hz.card_nthRoots, if_pos]
  exact IsAlgClosed.exists_pow_nat_eq a C.hm

theorem Ctx.pow_Q (C : Ctx ι τ m Q e) (y : F) : ι y ^ Q = ι y := by
  rw [← map_pow, ← C.hQ, FiniteField.pow_card]

theorem Ctx.pow_e (C : Ctx ι τ m Q e) {y : F} (hy : y ≠ 0) : (ι y ^ e) ^ m = 1 := by
  have h0 : ι y ≠ 0 := by simpa using hy
  have := C.pow_Q y
  rw [C.he, pow_succ, mul_comm] at this
  have h2 := mul_left_cancel₀ h0 (this.trans (mul_one _).symm)
  rw [← pow_mul, mul_comm]
  exact h2

theorem Ctx.nn_zero (C : Ctx ι τ m Q e) (ζ : k) : nn ι m Q ζ (0 : F) = 1 := by
  have hQ0 : Q ≠ 0 := by rw [C.he]; omega
  have : (RR ι m (0 : F)).filter (fun x => x ^ Q = ζ * x) = {0} := by
    ext x
    simp only [RR, Finset.mem_filter, mem_nthRootsFinset C.hm, map_zero, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩
      exact pow_eq_zero_iff C.hm.ne' |>.1 h
    · rintro rfl
      simp [C.hm.ne', hQ0]
  rw [nn, this, Finset.card_singleton]

theorem Ctx.nn_ne (C : Ctx ι τ m Q e) (ζ : k) {y : F} (hy : y ≠ 0) :
    nn ι m Q ζ y = if ι y ^ e = ζ then m else 0 := by
  have h0 : ι y ≠ 0 := by simpa using hy
  have key : ∀ x ∈ RR ι m y, x ≠ 0 ∧ x ^ Q = ι y ^ e * x := by
    intro x hx
    have hx' : x ^ m = ι y := (mem_nthRootsFinset C.hm _).1 hx
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [zero_pow C.hm.ne'] at hx'
      exact h0 hx'.symm
    · rw [C.he, pow_succ, pow_mul, hx']
  rw [nn]
  split_ifs with h
  · rw [Finset.filter_true_of_mem]
    · exact C.card_roots h0
    · intro x hx
      rw [(key x hx).2, h]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hx2
    rw [(key x hx).2] at hx2
    exact h (mul_right_cancel₀ (key x hx).1 hx2)

theorem Ctx.t_one (C : Ctx ι τ m Q e) : τ 1 = 1 := by
  have h := C.t2 1 1 (one_pow _) (one_pow _)
  rw [mul_one] at h
  have h1 := C.t1 1 (one_pow _)
  have h0 : τ 1 ≠ 0 := by
    intro h2
    rw [h2, zero_pow C.hm.ne'] at h1
    exact zero_ne_one h1
  exact (mul_left_cancel₀ h0 ((mul_one _).trans h)).symm

theorem Ctx.t_pow (C : Ctx ι τ m Q e) {ζ : k} (h : ζ ^ m = 1) (c : ℕ) : τ (ζ ^ c) = τ ζ ^ c := by
  induction c with
  | zero => simpa using C.t_one
  | succ c ih =>
    rw [pow_succ, C.t2 _ _ (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]) h, ih, pow_succ]

theorem Ctx.t_ne (C : Ctx ι τ m Q e) {ζ : k} (h : ζ ^ m = 1) : τ ζ ≠ 0 := by
  intro h2
  have h1 := C.t1 ζ h
  rw [h2, zero_pow C.hm.ne'] at h1
  exact zero_ne_one h1

theorem Ctx.sum_mu (C : Ctx ι τ m Q e) (c : ℕ) :
    ∑ ζ ∈ nthRootsFinset m (1 : k), (τ ζ ^ c)⁻¹ = if m ∣ c then (m : L) else 0 := by
  have hmem : ∀ ζ, ζ ∈ nthRootsFinset m (1 : k) ↔ ζ ^ m = 1 := fun ζ => mem_nthRootsFinset C.hm _
  split_ifs with h
  · have : ∀ ζ ∈ nthRootsFinset m (1 : k), (τ ζ ^ c)⁻¹ = 1 := by
      intro ζ hζ
      obtain ⟨d, rfl⟩ := h
      rw [pow_mul, C.t1 ζ ((hmem ζ).1 hζ), one_pow, inv_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, C.card_roots one_ne_zero]
    simp
  · obtain ⟨z, hz⟩ := C.prim
    have hzm : z ^ m = 1 := hz.pow_eq_one
    have hz0 : z ≠ 0 := hz.ne_zero C.hm.ne'
    set u : L := (τ z ^ c)⁻¹ with hu
    have hu1 : u ≠ 1 := by
      intro h1
      have h2 : τ z ^ c = 1 := by simpa [hu] using h1
      rw [← C.t_pow hzm] at h2
      have h3 := C.t3 _ (by rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]) h2
      exact h (hz.dvd_of_pow_eq_one _ h3)
    have hs : u * ∑ ζ ∈ nthRootsFinset m (1 : k), (τ ζ ^ c)⁻¹ = ∑ ζ ∈ nthRootsFinset m (1 : k), (τ ζ ^ c)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun ζ => z * ζ) (fun ζ => z⁻¹ * ζ) ?_ ?_ ?_ ?_ ?_
      · intro ζ hζ
        rw [hmem] at hζ ⊢
        rw [mul_pow, hzm, hζ, one_mul]
      · intro ζ hζ
        rw [hmem] at hζ ⊢
        rw [mul_pow, inv_pow, hzm, hζ, inv_one, one_mul]
      · intro ζ _
        field_simp
      · intro ζ _
        field_simp
      · intro ζ hζ
        rw [hmem] at hζ
        rw [C.t2 _ _ hzm hζ, mul_pow, mul_inv]
    have : (u - 1) * ∑ ζ ∈ nthRootsFinset m (1 : k), (τ ζ ^ c)⁻¹ = 0 := by
      rw [sub_mul, hs, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hu1)

theorem Ctx.sum_roots_of_unity_weighted_count (C : Ctx ι τ m Q e) (c : ℕ) (y : F) :
    ∑ ζ ∈ nthRootsFinset m (1 : k), (τ ζ ^ c)⁻¹ * (nn ι m Q ζ y : L) = (m : L) * fc ι τ m e c y := by
  by_cases hy : y = 0
  · subst hy
    simp only [C.nn_zero, Nat.cast_one, mul_one, C.sum_mu, fc, if_true]
    split_ifs <;> simp
  · simp only [C.nn_ne _ hy, fc, if_neg hy]
    rw [Finset.sum_eq_single (ι y ^ e)]
    · simp [mul_comm]
    · intro ζ _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd ((mem_nthRootsFinset C.hm _).2 (C.pow_e hy)) h

end DworkFamily.G.TeichmullerCharacterLift
end
end
section

open Finset Polynomial
open scoped Classical
noncomputable section
namespace DworkFamily.G.TeichmullerCharacterLift

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Fintype F] [Field L]
  {ι : F →+* k} {τ : k → L} {m Q e : ℕ}

theorem Ctx.count (C : Ctx ι τ m Q e) {s : ℕ} (ξ : Fin s → k) (hξ : ∀ i, ξ i ^ m = 1) :
    Nat.card {x : Fin s → k // x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ Q = ξ i * x i}
      = ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, nn ι m Q (ξ i) (y i) := by
  let W : (Fin s → F) → Finset (Fin s → k) := fun y =>
    Fintype.piFinset (fun i => (RR ι m (y i)).filter (fun x => x ^ Q = ξ i * x))
  have hd : ∀ y ∈ NonzeroSumZeroVectors F s, ∀ y' ∈ NonzeroSumZeroVectors F s, y ≠ y' → Disjoint (W y) (W y') := by
    intro y _ y' _ hne
    refine Finset.disjoint_left.2 (fun x hx hx' => hne ?_)
    funext i
    have h1 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hx i)).1
    have h2 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hx' i)).1
    rw [RR, mem_nthRootsFinset C.hm] at h1 h2
    exact ι.injective (h1.symm.trans h2)
  have hc : ((NonzeroSumZeroVectors F s).biUnion W).card = ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, nn ι m Q (ξ i) (y i) := by
    rw [Finset.card_biUnion hd]
    exact Finset.sum_congr rfl (fun y _ => Fintype.card_piFinset _)
  rw [← hc]
  have hmem : ∀ x, x ∈ (NonzeroSumZeroVectors F s).biUnion W ↔ (x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ Q = ξ i * x i) := by
    intro x
    simp only [Finset.mem_biUnion, W, Fintype.mem_piFinset, Finset.mem_filter, RR,
      mem_nthRootsFinset C.hm, NonzeroSumZeroVectors, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hy0, hys⟩, hx⟩
      refine ⟨?_, ?_, fun i => (hx i).2⟩
      · rintro rfl
        apply hy0
        funext i
        have h1 := (hx i).1
        simp only [Pi.zero_apply, zero_pow C.hm.ne'] at h1
        exact ι.injective (by simpa using h1.symm)
      · simp_rw [fun i => (hx i).1]
        rw [← map_sum, hys, map_zero]
    · rintro ⟨hx0, hxs, hx⟩
      have hex : ∀ i, ∃ y, ι y = x i ^ m := fun i =>
        C.hι _ (by rw [← pow_mul, mul_comm, pow_mul, hx, mul_pow, hξ, one_mul])
      choose y hy using hex
      refine ⟨y, ⟨?_, ?_⟩, fun i => ⟨(hy i).symm, hx i⟩⟩
      · rintro rfl
        apply hx0
        funext i
        have h1 := hy i
        simp only [Pi.zero_apply, map_zero] at h1
        exact pow_eq_zero_iff C.hm.ne' |>.1 h1.symm
      · apply ι.injective
        rw [map_sum, map_zero]
        simp_rw [hy]
        exact hxs
  exact Nat.subtype_card _ hmem

theorem Ctx.total (C : Ctx ι τ m Q e) {s : ℕ} (c : Fin s → ℕ) :
    ∑ ξ ∈ Fintype.piFinset (fun _ : Fin s => nthRootsFinset m (1 : k)), (∏ i, τ (ξ i) ^ c i)⁻¹ *
      (Nat.card {x : Fin s → k // x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : L)
      = (m : L) ^ s * ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c i) (y i) := by
  have h1 : ∀ ξ ∈ Fintype.piFinset (fun _ : Fin s => nthRootsFinset m (1 : k)),
      (∏ i, τ (ξ i) ^ c i)⁻¹ *
        (Nat.card {x : Fin s → k // x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : L)
      = ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, ((τ (ξ i) ^ c i)⁻¹ * (nn ι m Q (ξ i) (y i) : L)) := by
    intro ξ hξ
    have hξ' : ∀ i, ξ i ^ m = 1 := fun i =>
      (mem_nthRootsFinset C.hm _).1 (Fintype.mem_piFinset.1 hξ i)
    rw [C.count ξ hξ']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.prod_univ_sum (fun _ : Fin s => nthRootsFinset m (1 : k))
    (fun i ζ => (τ ζ ^ c i)⁻¹ * (nn ι m Q ζ (y i) : L))]
  simp_rw [C.sum_roots_of_unity_weighted_count]
  rw [Finset.prod_mul_distrib]
  simp

theorem Ctx.formula [CharZero L] (C : Ctx ι τ m Q e) {s : ℕ} (c : Fin s → ℕ) :
    ((Nat.card {ξ : Fin s → k | ∀ i, ξ i ^ m = 1} : L) * ((Q : L) - 1))⁻¹ *
      ∑ᶠ (ξ : Fin s → k) (_ : ξ ∈ {ξ : Fin s → k | ∀ i, ξ i ^ m = 1}), (∏ i, τ (ξ i) ^ c i)⁻¹ *
        (Nat.card {x : Fin s → k // x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : L)
      = ((Q : L) - 1)⁻¹ * ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c i) (y i) := by
  have hH : {ξ : Fin s → k | ∀ i, ξ i ^ m = 1}
      = ↑(Fintype.piFinset (fun _ : Fin s => nthRootsFinset m (1 : k))) := by
    ext ξ
    simp [Fintype.mem_piFinset, mem_nthRootsFinset C.hm]
  have hcard : Nat.card {ξ : Fin s → k | ∀ i, ξ i ^ m = 1} = m ^ s := by
    rw [hH, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_piFinset_const,
      C.card_roots one_ne_zero]
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 C.hm.ne'
  rw [hcard, hH, finsum_mem_coe_finset, C.total c]
  push_cast
  rw [mul_inv]
  field_simp

def Ctx.theta (C : Ctx ι τ m Q e) : MulChar F L where
  toFun y := if y = 0 then 0 else (τ (ι y ^ e))⁻¹
  map_one' := by simp [C.t_one]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_eq_zero, hx, hy, or_self, if_false, map_mul, mul_pow]
    rw [C.t2 _ _ (C.pow_e hx) (C.pow_e hy), mul_inv]
  map_nonunit' x hx := by
    have h0 : x = 0 := by
      by_contra h
      exact hx (Ne.isUnit h)
    simp [h0]

theorem Ctx.theta_apply (C : Ctx ι τ m Q e) {y : F} (hy : y ≠ 0) :
    C.theta y = (τ (ι y ^ e))⁻¹ := by
  change (if y = 0 then 0 else (τ (ι y ^ e))⁻¹) = _
  rw [if_neg hy]

theorem Ctx.theta_pow_apply (C : Ctx ι τ m Q e) (c : ℕ) {y : F} (hy : y ≠ 0) :
    (C.theta ^ c) y = (τ (ι y ^ e) ^ c)⁻¹ := by
  have := MulChar.pow_apply_coe C.theta c (Units.mk0 y hy)
  simp only [Units.val_mk0] at this
  rw [this, C.theta_apply hy, inv_pow]

theorem Ctx.theta_pow_eq_one (C : Ctx ι τ m Q e) (c : ℕ) : C.theta ^ c = 1 ↔ m ∣ c := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = m * e := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
        C.hQ, C.he]
      simp
    have hg0 : (g : F) ≠ 0 := g.ne_zero
    have h1 : (C.theta ^ c) (g : F) = 1 := by
      rw [h]
      exact MulChar.one_apply g.isUnit
    rw [C.theta_pow_apply c hg0, inv_eq_one, ← C.t_pow (C.pow_e hg0)] at h1
    have h2 := C.t3 _ (by rw [← pow_mul, mul_comm, pow_mul, C.pow_e hg0, one_pow]) h1
    have h3 : g ^ (e * c) = 1 := by
      apply Units.ext
      apply ι.injective
      rw [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one, pow_mul, h2]
    have h4 := orderOf_dvd_of_pow_eq_one h3
    rw [hord, mul_comm m e] at h4
    exact Nat.dvd_of_mul_dvd_mul_left C.he0 h4
  · rintro ⟨d, rfl⟩
    ext a
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, C.theta_apply a.ne_zero, pow_mul, inv_pow,
      C.t1 _ (C.pow_e a.ne_zero), inv_one, one_pow]

end DworkFamily.G.TeichmullerCharacterLift
end
end
section

open Finset Polynomial
open scoped Classical
noncomputable section
namespace DworkFamily.G.TeichmullerCharacterLift

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Fintype F] [Field L]
  {ι : F →+* k} {τ : k → L} {m Q e : ℕ}

theorem Ctx.powerCharacter_eq_one_of_dvd (C : Ctx ι τ m Q e) {c : ℕ} (h : m ∣ c) (y : F) : fc ι τ m e c y = 1 := by
  by_cases hy : y = 0
  · simp [fc, hy, h]
  · obtain ⟨d, rfl⟩ := h
    rw [fc, if_neg hy, pow_mul, C.t1 _ (C.pow_e hy), one_pow, inv_one]

theorem Ctx.powerCharacter_eq_theta_pow_of_not_dvd (C : Ctx ι τ m Q e) {c : ℕ} (h : ¬ m ∣ c) (y : F) :
    fc ι τ m e c y = (C.theta ^ c) y := by
  by_cases hy : y = 0
  · subst hy
    rw [MulChar.map_zero]
    simp [fc, h]
  · rw [fc, if_neg hy, C.theta_pow_apply c hy]

theorem Ctx.sum_nonzeroSumZeroVectors_eq_sum_filter (C : Ctx ι τ m Q e) {s : ℕ} (c : Fin s → ℕ) (h : ∃ i, ¬ m ∣ c i) :
    ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c i) (y i)
      = ∑ y ∈ (univ : Finset (Fin s → F)).filter (fun y => ∑ i, y i = 0), ∏ i, fc ι τ m e (c i) (y i) := by
  apply Finset.sum_subset
  · intro y hy
    simp only [NonzeroSumZeroVectors, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  · intro y hy hy2
    have hy0 : y = 0 := by
      by_contra h0
      apply hy2
      simp only [NonzeroSumZeroVectors, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨h0, hy⟩
    subst hy0
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [fc, hi]

theorem Ctx.jac_vanish [CharZero L] [IsAlgClosed L] (C : Ctx ι τ m Q e) {s : ℕ} (c : Fin s → ℕ)
    (h0 : ∃ i, m ∣ c i) (h1 : ∃ i, ¬ m ∣ c i) : ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c i) (y i) = 0 := by
  rw [C.sum_nonzeroSumZeroVectors_eq_sum_filter c h1]
  obtain ⟨i₀, hi⟩ := h0
  obtain ⟨j₀, hj⟩ := h1
  obtain ⟨ψ, hψ⟩ := exists_prim (F := F) (L := L)
  exact jac_zero (fun i => fc ι τ m e (c i)) i₀ j₀ (C.powerCharacter_eq_one_of_dvd hi) (C.theta ^ c j₀)
    (fun h => hj ((C.theta_pow_eq_one _).1 h)) (C.powerCharacter_eq_theta_pow_of_not_dvd hj) ψ hψ

theorem Ctx.jac_g [CharZero L] (C : Ctx ι τ m Q e) {s : ℕ} (hs : 0 < s) (c : Fin s → ℕ)
    (h : ∀ i, ¬ m ∣ c i) (hsum : m ∣ ∑ i, c i) (ψ : AddChar F L) (hψ : ψ.IsPrimitive) :
    (Q : L) * ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c i) (y i)
      = ((Q : L) - 1) * ∏ i, gaussSum (C.theta ^ c i) ψ := by
  rw [C.sum_nonzeroSumZeroVectors_eq_sum_filter c ⟨⟨0, hs⟩, h _⟩]
  have hq : (Fintype.card F : L) = (Q : L) := by rw [C.hQ]
  have := jac_gauss hs (fun i => C.theta ^ c i) (fun i h1 => h i ((C.theta_pow_eq_one _).1 h1)) ?_ ψ hψ
  · rw [hq] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun i _ => C.powerCharacter_eq_theta_pow_of_not_dvd (h i) _))
  · intro t ht
    have h1 : ∀ i, (C.theta ^ c i) t = (τ (ι t ^ e))⁻¹ ^ c i := fun i => by
      rw [C.theta_pow_apply _ ht, inv_pow]
    simp_rw [h1]
    rw [Finset.prod_pow_eq_pow_sum]
    obtain ⟨d, hd⟩ := hsum
    rw [hd, pow_mul, inv_pow, C.t1 _ (C.pow_e ht), inv_one, one_pow]

theorem Ctx.jac_mul [CharZero L] [IsAlgClosed L] (C : Ctx ι τ m Q e) {s : ℕ} (hs : 2 ≤ s)
    (c c' : Fin s → ℕ) (h : ∀ i, ¬ m ∣ c i) (hsum : m ∣ ∑ i, c i) (hc : ∀ i, m ∣ c i + c' i) :
    (((Q : L) - 1)⁻¹ * ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c i) (y i)) *
      (((Q : L) - 1)⁻¹ * ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c' i) (y i)) = (Q : L) ^ (s - 2) := by
  have hs0 : 0 < s := by omega
  have h' : ∀ i, ¬ m ∣ c' i := fun i h2 => h i ((Nat.dvd_add_left h2).1 (hc i))
  have hsum' : m ∣ ∑ i, c' i := by
    have : m ∣ ∑ i, (c i + c' i) := Finset.dvd_sum (fun i _ => hc i)
    rw [Finset.sum_add_distrib] at this
    exact (Nat.dvd_add_right hsum).1 this
  have hinv : ∀ i, C.theta ^ c' i = (C.theta ^ c i)⁻¹ := fun i => by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, add_comm]
    exact (C.theta_pow_eq_one _).2 (hc i)
  obtain ⟨ψ, hψ⟩ := exists_prim (F := F) (L := L)
  have hψ' : (ψ⁻¹).IsPrimitive := AddChar.IsPrimitive.of_ne_one (fun h1 =>
    hψ one_ne_zero (by rw [AddChar.mulShift_one]; exact inv_eq_one.1 h1))
  have g1 := C.jac_g hs0 c h hsum ψ hψ
  have g2 := C.jac_g hs0 c' h' hsum' ψ⁻¹ hψ'
  have gg : (∏ i, gaussSum (C.theta ^ c i) ψ) * ∏ i, gaussSum (C.theta ^ c' i) ψ⁻¹ = (Q : L) ^ s := by
    rw [← Finset.prod_mul_distrib]
    have : ∀ i, gaussSum (C.theta ^ c i) ψ * gaussSum (C.theta ^ c' i) ψ⁻¹ = (Q : L) := fun i => by
      rw [hinv, gaussSum_mul_gaussSum_eq_card (fun h1 => h i ((C.theta_pow_eq_one _).1 h1)) hψ, C.hQ]
    simp [this]
  have hQ1 : (Q : L) - 1 ≠ 0 := by
    have : (Q : L) = ((m * e + 1 : ℕ) : L) := by rw [C.he]
    rw [this]
    push_cast
    have hm := C.hm
    have he := C.he0
    have : ((m * e : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simpa using this
  have hQ0 : (Q : L) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero, C.he]
    omega
  have hp : (Q : L) ^ s = (Q : L) ^ (s - 2) * (Q : L) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  set A := ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c i) (y i)
  set B := ∑ y ∈ NonzeroSumZeroVectors F s, ∏ i, fc ι τ m e (c' i) (y i)
  have hAB : (Q : L) ^ 2 * (A * B) = ((Q : L) - 1) ^ 2 * (Q : L) ^ s := by
    rw [← gg]
    linear_combination g1 * ((Q : L) * B) + g2 * (((Q : L) - 1) * ∏ i, gaussSum (C.theta ^ c i) ψ)
  rw [hp] at hAB
  have hAB' : A * B = ((Q : L) - 1) ^ 2 * (Q : L) ^ (s - 2) :=
    mul_left_cancel₀ (pow_ne_zero 2 hQ0) (by rw [hAB]; ring)
  have : (((Q : L) - 1)⁻¹ * A) * (((Q : L) - 1)⁻¹ * B) = (((Q : L) - 1) ^ 2)⁻¹ * (A * B) := by
    field_simp
  rw [this, hAB', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hQ1), one_mul]

end DworkFamily.G.TeichmullerCharacterLift
end
end
