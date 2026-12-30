import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.AveragingEndomorphisms
open Matrix
open Fintype (card)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section form
variable {R : Type} [CommRing R]
def bf (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace
theorem bilinForm_add_nsmul_left (E x y z : Matrix ι ι R) (n : ℕ) : bf E (x + n • y) z = bf E x z + n * bf E y z := by
  simp only [bf, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem bilinForm_add_nsmul_right (E x y z : Matrix ι ι R) (n : ℕ) : bf E z (x + n • y) = bf E z x + n * bf E z y := by
  simp only [bf, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem tr_cast (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (zc R a).trace := AddMonoidHom.map_trace (Int.castRingHom R) a
theorem bilinForm_intCast (E a b : Matrix ι ι ℤ) : ((bf E a b : ℤ) : R) = bf (zc R E) (zc R a) (zc R b) := by
  have e : zc R E.adjugate = (zc R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (zc R E).det := (Int.castRingHom R).map_det E
  rw [bf, Int.cast_mul, d, tr_cast, intCastMatrix_mul₃, intCastMatrix_mul₃, intCastMatrix_mul₃, e]
  rfl
theorem bilinForm_conj_invariant {E ρ ρ' : Matrix ι ι R} {χ : R} (h1 : ρ' * ρ = 1) (h2 : ρ * ρ' = 1) (hE : ρᵀ * E * ρ = χ • E) (a b : Matrix ι ι R) :
    bf E (ρ * a * ρ') (ρ * b * ρ') = bf E a b := by
  have t : ρ'ᵀ * ρᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have k1 : χ • (ρ' * E.adjugate * ρ'ᵀ) * E = E.det • 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    calc _ = ρ' * (E.adjugate * (ρ'ᵀ * ρᵀ) * E) * ρ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have k2 : E.det • χ • (ρ' * E.adjugate * ρ'ᵀ) = E.det • E.adjugate := by
    have := congrArg (· * E.adjugate) k1
    simp only [Matrix.mul_assoc _ E, mul_adjugate] at this
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  have k3 : (ρ * a * ρ' * E.adjugate * (ρ * b * ρ')ᵀ * E).trace = (a * (χ • (ρ' * E.adjugate * ρ'ᵀ)) * bᵀ * E).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    simp only [transpose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ ρ]
    simp only [← Matrix.mul_assoc]
  have k4 : ∀ X, E.det * (a * X * bᵀ * E).trace = (a * (E.det • X) * bᵀ * E).trace := fun X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [bf, bf, k3, k4, k2, k4]
end form

open scoped MatrixOrder in
theorem bilinForm_self_pos {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < bf E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [bf, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

theorem fix {E : Matrix ι ι ℤ} {S : AddSubgroup (Matrix ι ι ℤ)} {Rl : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop} (pos : ∀ a ∈ S, a ≠ 0 → 0 < bf E a a)
    (ex : ∀ a ∈ S, ∃ b ∈ S, Rl a (a + 4 • b)) (inv : ∀ a a' b b', Rl a a' → Rl b b' → bf E a' b' = bf E a b) : ∀ a ∈ S, Rl a a := by
  have nn : ∀ a ∈ S, 0 ≤ bf E a a := fun a m => by
    by_cases z : a = 0
    · simp [z, bf]
    · exact (pos a m z).le
  suffices h : ∀ n : ℕ, ∀ a ∈ S, bf E a a < n → Rl a a from fun a m => h ((bf E a a).toNat + 1) a m (by omega)
  intro n
  induction n with
  | zero => exact fun a m h => (h.not_ge (nn a m)).elim
  | succ n ih =>
    intro a m h
    obtain ⟨b, mb, r⟩ := ex a m
    by_cases z : b = 0
    · simpa [z] using r
    have p := pos b mb z
    have q1 := inv _ _ _ _ r r
    have q2 := nn _ (S.add_mem m (S.nsmul_mem mb 2))
    rw [bilinForm_add_nsmul_left, bilinForm_add_nsmul_right, bilinForm_add_nsmul_right] at q1 q2
    have q3 := inv _ _ _ _ r (ih b mb (by push_cast at *; omega))
    rw [bilinForm_add_nsmul_left] at q3
    push_cast at q3
    omega

def r4 : ProfiniteIntegerRing →+* ZMod 4 := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) 4).comp ProfiniteIntegerRing.subtype
theorem reduction_mod_four_intCastMatrix (a : Matrix ι ι ℤ) : r4.mapMatrix (zc ProfiniteIntegerRing a) = zc (ZMod 4) a := by ext; simp
theorem inj (zh : CoherentResidueProperties) : Function.Injective (Int.cast : ℤ → ProfiniteIntegerRing) :=
  (injective_iff_map_eq_zero (Int.castRingHom ProfiniteIntegerRing)).2 fun b h => zero_dvd_iff.1 (zh.2.2.2.1 0 b 0 ((smul_zero _).trans h.symm))

variable {Γ : Type} [Group Γ] {L : Sys Γ ι}
theorem m1 (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem m2 (s : Γ) : L.ρ s⁻¹ * L.ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem conjugation₂ (nor : Nor L L) (s : Γ) (a : Matrix ι ι ℤ) (m : a ∈ Hom L L ⊥) : ∃ a' ∈ Hom L L ⊥, zc ProfiniteIntegerRing a' = L.ρ s * zc ProfiniteIntegerRing a * L.ρ s⁻¹ :=
  let ⟨a', m', e⟩ := nor s a m
  ⟨a', m', by rw [e, Matrix.mul_assoc, m1, Matrix.mul_one]⟩

theorem triv (zh : CoherentResidueProperties) (is1 : IS1) {χ : Γ → ProfiniteIntegerRing} (pol : Pol χ L) (nor : Nor L L) {s : Γ} (hs : r4.mapMatrix (L.ρ s) = 1) :
    ∀ a ∈ Hom L L ⊥, zc ProfiniteIntegerRing a = L.ρ s * zc ProfiniteIntegerRing a * L.ρ s⁻¹ := by
  obtain ⟨E, -, ⟨-, pd⟩, hE⟩ := pol
  have hs' : r4.mapMatrix (L.ρ s⁻¹) = 1 := by rw [← one_mul (r4.mapMatrix _), ← hs, ← map_mul, m1, map_one, hs]
  refine fix (E := E) (Rl := fun a a' => zc ProfiniteIntegerRing a' = L.ρ s * zc ProfiniteIntegerRing a * L.ρ s⁻¹) (fun a m z => ?_) (fun a m => ?_) fun a a' b b' p q => inj zh ?_
  · have := bilinForm_self_pos pd m.1 fun e => z (by ext i k; simpa using congrFun (congrFun e i) k)
    rw [← bilinForm_intCast] at this
    exact_mod_cast this
  · obtain ⟨a', m', e⟩ := conjugation₂ nor s a m
    have f := congrArg r4.mapMatrix e
    rw [map_mul, map_mul, hs, hs', one_mul, mul_one, reduction_mod_four_intCastMatrix, reduction_mod_four_intCastMatrix] at f
    choose b hb using fun i k => (ZMod.intCast_eq_intCast_iff_dvd_sub (a i k) (a' i k) 4).1 (congrFun (congrFun f i) k).symm
    have g : 4 • Matrix.of b = a' - a := by ext i k; rw [Matrix.sub_apply, hb, Matrix.smul_apply, nsmul_eq_mul]; rfl
    exact ⟨.of b, (is1 Γ ι ι L L).1 ⊥ 4 _ four_pos (g ▸ sub_mem m' m), by rw [g, add_sub_cancel, e]⟩
  · rw [bilinForm_intCast, bilinForm_intCast, p, q, bilinForm_conj_invariant (m2 s) (m1 s) (hE s)]
end AbelianUniformBounds.P.AveragingEndomorphisms

open Matrix AbelianUniformBounds.P.AveragingEndomorphisms in
theorem AbelianUniformBounds.P.avg (zh : AbelianUniformBounds.CoherentResidueProperties) (is1 : AbelianUniformBounds.IS1) (_adj : AbelianUniformBounds.AdjointClosureOfEndomorphisms) : AbelianUniformBounds.AVG := by
  intro Γ ι _ _ _ L χ N Δ pol nor ⟨N0, pr⟩
  classical
  let π : Δ →* (Matrix ι ι (ZMod 4))ˣ := (((r4.mapMatrix : Matrix ι ι ProfiniteIntegerRing →+* _) : Matrix ι ι ProfiniteIntegerRing →* _).comp (L.ρ.comp Δ.subtype)).toHomUnits
  have eq : ∀ s t : Δ, π s = π t → ∀ a ∈ Hom L L ⊥, L.ρ s * zc ProfiniteIntegerRing a * L.ρ (s : Γ)⁻¹ = L.ρ t * zc ProfiniteIntegerRing a * L.ρ (t : Γ)⁻¹ := fun s t h a m => by
    have k : π (t⁻¹ * s) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have e := triv zh is1 pol nor (s := (t : Γ)⁻¹ * s) (congrArg Units.val k) a m
    conv_rhs => rw [e]
    simp only [← Matrix.mul_assoc, ← map_mul]
    rw [Matrix.mul_assoc _ _ (L.ρ (t : Γ)⁻¹), ← map_mul]
    congr 3 <;> group
  choose rep hr using fun g : π.range => g.2
  let _ := Fintype.ofFinite π.range
  refine ⟨Fintype.card π.range, ?_, mul_pos Fintype.card_pos N0, fun x => ?_⟩
  · have := Nat.card_le_card_of_injective (fun g : π.range => g.1.1) fun g g' h => Subtype.ext (Units.ext h)
    rwa [card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨y, my, hy⟩ := pr x
  choose c mc hc using fun g => conjugation₂ nor (rep g) y my
  have zs : zc ProfiniteIntegerRing (∑ g, c g) = ∑ g, L.ρ (rep g) * zc ProfiniteIntegerRing y * L.ρ (rep g : Γ)⁻¹ := by
    rw [show zc ProfiniteIntegerRing (∑ g, c g) = ∑ g, zc ProfiniteIntegerRing (c g) from map_sum (Int.castRingHom ProfiniteIntegerRing).mapMatrix c _]
    simp only [hc]
  refine ⟨∑ g, c g, ⟨(sum_mem fun g _ => mc g).1, fun t mt => ?_⟩, fun z mz => ?_⟩
  · rw [zs, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict ⟨t, mt⟩)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eq _ (⟨t, mt⟩ * rep g) (by rw [hr, map_mul, hr]; rfl) y my]
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc, m2, Matrix.mul_one]
  have tr : ∀ g, (c g * z).trace = (y * z).trace := fun g => inj zh (by
    rw [tr_cast, tr_cast, intCastMatrix_mul₃, intCastMatrix_mul₃, hc, Matrix.mul_assoc, ← mz.2 _ (inv_mem (rep g).2), ← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc, m2, Matrix.one_mul])
  have h := hy z ⟨mz.1, fun s m => mz.2 s (bot_le (a := Δ) m)⟩
  rw [Matrix.sub_mul, trace_sub, sub_eq_zero] at h ⊢
  rw [Matrix.sum_mul, trace_sum, mul_smul, Matrix.smul_mul, trace_smul, h]
  simp only [tr, Finset.sum_const, Finset.card_univ]
