import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.SelfDualSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.DistinctRatios

open Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open Ratio

namespace Dual
variable {d : ℕ} {W : Submodule ℂ (ComplexSquareMatrix₆ d)} {σ : Fin d → Fin d} {b : Fin d → ℂ} {ε : ℂ}

def Adj (W : Submodule ℂ (ComplexSquareMatrix₆ d)) (i j : Fin d) : Prop := i ≠ j ∧ ∃ Y ∈ W, Y i j ≠ 0
def F (σ : Fin d → Fin d) (b : Fin d → ℂ) (i j : Fin d) : ComplexSquareMatrix₆ d := single i j (b j) - single (σ j) (σ i) (b i)

structure Roots (W : Submodule ℂ (ComplexSquareMatrix₆ d)) (σ : Fin d → Fin d) (b : Fin d → ℂ) (ε : ℂ) : Prop where
  prim : Prim W
  sign : ε = 1 ∨ ε = -1
  inv (i) : σ (σ i) = i
  ne (i) : b i ≠ 0
  sym (i) : b (σ i) = ε * b i
  rel : ∀ Y ∈ W, ∀ i j, i ≠ j → Y (σ j) (σ i) * b j + b i * Y i j = 0
  off (i j) : Adj W i j → ∃ Y ∈ W, Y i j ≠ 0 ∧ ∀ k m, Y k m ≠ 0 → (i = k ∧ j = m) ∨ (σ j = k ∧ σ i = m)
  dg : ∀ Y ∈ W, diagonal Y.diag ∈ W

namespace Roots
variable (h : Roots W σ b ε) {i j k : Fin d}
include h

theorem flip (a : Adj W i j) : Adj W (σ j) (σ i) := by
  obtain ⟨n, Y, y, e⟩ := a
  refine ⟨fun r => n (by rw [← h.inv i, ← r, h.inv]), Y, y, fun z => mul_ne_zero (h.ne i) e ?_⟩
  simpa [z] using h.rel Y y i j n

theorem root (a : Adj W i j) : F σ b i j ∈ W := by
  obtain ⟨Y, y, e, s⟩ := h.off i j a
  have r := h.rel Y y i j a.1
  convert W.smul_mem (F σ b i j i j / Y i j) y using 1
  ext k m
  by_cases p : i = k ∧ j = m
  · obtain ⟨rfl, rfl⟩ := p; simp [e]
  by_cases q : σ j = k ∧ σ i = m
  · obtain ⟨rfl, rfl⟩ := q
    simp only [F, single, Matrix.sub_apply, of_apply, Matrix.smul_apply, smul_eq_mul, ite_eq_right p, and_self, ite_true, ite_eq_right fun t : σ j = i ∧ σ i = j => p ⟨t.1.symm, t.2.symm⟩]
    field_simp
    linear_combination -r
  · have : Y k m = 0 := by_contra fun z => (s k m z).elim p q
    simp [this, F, single, p, q]

theorem trans (a : Adj W i j) (a' : Adj W j k) (n : i ≠ k) (f : ε = 1 → σ i ≠ k) : Adj W i k := by
  obtain ⟨Y, y, e, s⟩ := h.off i j a
  obtain ⟨n', G, g, e'⟩ := a'
  refine ⟨n, _, (h.prim.1.2 _ y).2 _ g, ?_⟩
  rw [Matrix.sub_apply, mul_apply, mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun m _ r => mul_eq_zero_of_left (by_contra fun z => (s _ _ z).elim (r ·.2.symm) fun t => r (by rw [← t.2, ← t.1, h.inv])) _,
    Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _) fun m _ r => mul_eq_zero_of_right _ (by_contra fun z => (s _ _ z).elim (n' ·.2) (r ·.1.symm))]
  rcases eq_or_ne (σ i) k with rfl | t
  · obtain rfl := h.sign.resolve_left (f · rfl)
    have p := h.rel Y y i j a.1
    have q := h.rel G g j _ n'
    rw [h.inv, h.sym] at q
    refine fun z => mul_ne_zero (h.ne j) (mul_ne_zero e e') ?_
    linear_combination (b j * z + G i (σ j) * p + Y i j * q) / 2
  · have : Y (σ j) k = 0 := by_contra fun z => (s _ _ z).elim (n' ·.2) (t ·.2)
    simp [this, e, e']

theorem moves {S : Set (Fin d)} (z : ∀ k ∈ S, ∀ l, Adj W l k → l ∈ S) (hj : j ∈ S) (i) : i ∈ S :=
  Ratio.moves h.prim (fun Y y _ l hl k hk => by_contra fun e => hl (z k hk l ⟨fun r => hl (r ▸ hk), Y, y, e⟩)) hj i

theorem adj (n : i ≠ j) (f : ε = 1 → σ i ≠ j) : Adj W i j := by
  let S := {k | k = j ∨ Adj W k j ∨ σ k = j ∧ ∃ m, Adj W k m ∧ Adj W m j}
  have two {k m} (a : Adj W k m) (a' : Adj W m j) : k ∈ S := by
    by_cases p : k = j
    · exact .inl p
    by_cases q : σ k = j
    · exact .inr (.inr ⟨q, m, a, a'⟩)
    · exact .inr (.inl (h.trans a a' p fun _ => q))
  refine ((h.moves (S := S) ?_ (.inl rfl) i).resolve_left n).elim id fun ⟨_, m, a, a'⟩ => h.trans a a' n f
  rintro k (rfl | e | ⟨e, m, a, a'⟩) l t
  · exact .inr (.inl t)
  · exact two t e
  rcases eq_or_ne l m with rfl | p
  · exact .inr (.inl a')
  rcases eq_or_ne (σ l) m with rfl | q
  · exact .inr (.inl (by simpa only [h.inv, e] using h.flip a))
  · exact two (h.trans t a p fun _ => q) a'

theorem torus (i) : F σ 1 i i ∈ W := by
  have : _ - _ ∈ W := h.moves (S := {k | F σ 1 k k - F σ 1 (σ i) (σ i) ∈ W}) (fun k hk l a => ?_) (j := σ i) (by simp) i
  · refine (W.smul_mem_iff (two_ne_zero (α := ℂ))).1 ?_
    convert this using 1
    simp only [F, h.inv, Pi.one_apply, two_smul]; abel
  obtain ⟨n, Y, y, e⟩ := id a
  obtain ⟨G, g, e⟩ : ∃ G ∈ W, G k l ≠ 0 := ⟨_, (h.prim.1.2 _ y).1, by simpa using e⟩
  have r := h.rel G g k l n.symm
  have : F σ 1 l l - F σ 1 k k ∈ W := by
    refine (W.smul_mem_iff (mul_ne_zero (h.ne k) e)).1 ?_
    convert h.dg _ ((h.prim.1.2 _ (h.root a)).2 _ g) using 1
    have p (u v c) : diagonal (single u v c * G).diag = (c * G v u) • single u u (1 : ℂ) := by
      ext x y; simp only [diagonal_apply, diag_apply, mul_apply, single, ite_and]; split_ifs <;> aesop
    have q (u v c) : diagonal (G * single u v c).diag = (G v u * c) • single v v (1 : ℂ) := by
      ext x y; simp only [diagonal_apply, diag_apply, mul_apply, single, ite_and]; split_ifs <;> aesop
    have s (A B : ComplexSquareMatrix₆ d) : diagonal (A - B).diag = diagonal A.diag - diagonal B.diag := (diagonal_sub ..).symm
    simp only [F, sub_mul, mul_sub, s, p, q, Pi.one_apply]
    rw [mul_comm (b l), eq_neg_of_add_eq_zero_left r]
    module
  simpa using W.add_mem this hk

theorem all (i j) : F σ b i j ∈ W := by
  rcases eq_or_ne i j with rfl | n
  · simpa [F, smul_sub] using W.smul_mem (b i) (h.torus i)
  by_cases f : ε = 1 → σ i ≠ j
  · exact h.root (h.adj n f)
  · push Not at f
    obtain ⟨rfl, rfl⟩ := f
    simp [F, h.inv, h.sym]

theorem mem {X : ComplexSquareMatrix₆ d} (r : ∀ i j, X (σ j) (σ i) * b j + b i * X i j = 0) : X ∈ W := by
  refine (W.smul_mem_iff (two_ne_zero (α := ℂ))).1 ?_
  convert W.sum_mem (t := .univ) fun i _ => W.sum_mem (t := .univ) fun j _ => W.smul_mem (X i j / b j) (h.all i j) using 1
  have e (i k) : σ i = k ↔ i = σ k := ⟨fun t => by rw [← t, h.inv], fun t => by rw [t, h.inv]⟩
  ext k m
  have := r (σ m) (σ k)
  have n := h.ne m
  have n' := h.ne (σ k)
  simp only [h.inv] at this
  simp [Matrix.sum_apply, F, single, ite_and, e, mul_sub]
  field_simp
  linear_combination this
end Roots

theorem distinctProductsExcept_iff (c : ℂ) (x : Fin d → ℂ) : DistinctProductsExcept c (Finset.univ.val.map x) ↔ x.Injective ∧ ∀ i j k m, i ≠ j → x i * x m = x k * x j → (i = k ∧ j = m) ∨ x i * x m = c := by
  obtain ⟨e, h⟩ := exists_equiv x
  simp only [DistinctProductsExcept, e.surjective.forall, h, e.injective.eq_iff, ne_eq, Fintype.nodup_map_univ_iff_injective]
end Dual
open _root_.GeneralLinearForms.Link.SatoTateGroupIdentification.Dual

theorem s_dual : St_dual := by
  intro d W B s ε c h sg sy li k sim r X hX
  obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal s.2
  rw [e, LanglandsGroupTheory.Forms.roots_conj V.2.1, distinctProductsExcept_iff] at r
  have e' : (star V * s * V).1 = diagonal x := by simp only [Submonoid.coe_mul, Unitary.coe_star, e, mul_assoc, star_mul_mul, V.2.1, mul_one]
  have u (i) : x i * conj (x i) = 1 := by simpa [e', star_eq_conjTranspose] using congrFun₂ (star V * s * V).2.2 i i
  have st : ∀ Y ∈ cj V W, (of fun i j => x i * conj (x j) * Y i j) ∈ cj V W := fun Y y => by
    convert keeps_unitaryConj V k Y y using 1; ext; simp [e', star_eq_conjTranspose]; ring
  have t (Z : ComplexSquareMatrix₆ d) : V.1ᵀ * ((star V.1)ᵀ * Z) = Z := by rw [← mul_assoc, ← transpose_mul, V.2.1, transpose_one, one_mul]
  obtain ⟨C, hC⟩ : ∃ C, C = V.1ᵀ * B.1 * V.1 := ⟨_, rfl⟩
  have tr (Y : ComplexSquareMatrix₆ d) (a : ℂ) (z : a • B.1 = (V.1 * Y * star V.1)ᵀ * B.1 + B.1 * (V.1 * Y * star V.1)) : a • C = Yᵀ * C + C * Y := by
    simpa only [hC, Matrix.mul_smul, Matrix.smul_mul, transpose_mul, mul_add, add_mul, mul_assoc, t, V.2.1, mul_one] using congrArg (V.1ᵀ * · * V.1) z
  have sim' : diagonal x * C * diagonal x = c • C := by
    simpa only [e, hC, Matrix.mul_smul, Matrix.smul_mul, transpose_mul, diagonal_transpose, mul_assoc, t, V.2.1, mul_one] using congrArg (V.1ᵀ * · * V.1) sim
  have pr (i j) (n : C i j ≠ 0) : x i * x j = c := mul_left_cancel₀ n (by
    have := congrFun₂ sim' i j
    simp at this; linear_combination this)
  have ex (j) : ∃ i, C i j ≠ 0 := by
    by_contra! z
    have : star V.1 * star B.1 * (star V.1)ᵀ * C = 1 := by
      rw [hC, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ V.1ᵀ, ← transpose_mul, V.2.2, transpose_one, one_mul, star_mul_mul, V.2.1]
    simpa [mul_apply (N := C), z] using congrFun₂ this j j
  choose σ hσ using ex
  have un {i j} (p : x i * x j = c) : σ j = i := r.1 (mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (u j)) ((pr _ _ (hσ j)).trans p.symm))
  have iv (i) : σ (σ i) = i := un ((mul_comm _ _).trans (pr _ _ (hσ i)))
  have z {i j} (n : i ≠ σ j) : C i j = 0 := by_contra fun p => n (un (pr _ _ p)).symm
  have inj {i j} (n : i ≠ j) : σ i ≠ σ j := (Function.Involutive.injective iv).ne n
  have en (Y : ComplexSquareMatrix₆ d) (i j) : Y (σ j) (σ i) * C (σ j) j + C (σ i) i * Y i j = (Yᵀ * C + C * Y) (σ i) j := by
    rw [Matrix.add_apply, mul_apply, mul_apply, Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _) fun m _ n => mul_eq_zero_of_right _ (z n),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun m _ n => mul_eq_zero_of_left (z (inj n.symm)) _, transpose_apply]
  refine (mem_cj' V).1 (Roots.mem (σ := σ) (b := fun i => C (σ i) i) ⟨prim_unitaryConj V h, sg, iv, hσ, fun i => ?_, fun Y y i j n => ?_, ?_, fun Y y => ?_⟩ fun i j => ?_)
  · have : Cᵀ = ε • C := by simp only [hC, transpose_mul, transpose_transpose, sy, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    simpa [iv] using congrFun₂ this (σ i) i
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (li _ y)
    rw [en, ← tr Y a ha, Matrix.smul_apply, z (inj n), smul_zero]
  · rintro i j ⟨n, Y, y, ne⟩
    refine ⟨_, part st y (x i * conj (x j)), by simpa using ne, fun k m p => ?_⟩
    have q : x k * conj (x m) = x i * conj (x j) := by_contra fun q => p (ite_eq_right q)
    have q' : x i * x m = x k * x j := by linear_combination -x j * x m * q - x i * x m * u j + x k * x j * u m
    exact (r.2 i j k m n q').imp_right fun w => ⟨un (q' ▸ w), un (mul_comm (x i) _ ▸ w)⟩
  · convert part st y 1 using 1
    ext i j
    rcases eq_or_ne i j with rfl | n
    · simp [u]
    · rw [diagonal_apply_ne _ n, of_apply, ite_eq_right fun q => n (r.1 (by linear_combination x j * q - x i * u j))]
  · rw [en, ← tr _ 0 (by simpa only [mul_assoc, mul_star_mul, V.2.2, mul_one, zero_smul] using hX.symm), zero_smul, Matrix.zero_apply]

end GeneralLinearForms.Link.SatoTateGroupIdentification
