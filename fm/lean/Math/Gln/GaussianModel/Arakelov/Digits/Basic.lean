import Gln.GaussianModel.Arakelov.Digits.AdmissiblePolynomials
import Gln.GaussianModel.Arakelov.Digits.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Finset MvPolynomial Filter RamanujanBound RamanujanBound.Variety Matrix
open GaussianVarieties.Jets (Idx)
open Fintype (card)
open scoped Kronecker
variable {k R R' I J α : Type} [CommRing k] [CommRing R] [CommRing R'] {u n : I → ℕ} {f g : I → R} {U V W V' W' : I → Type}

theorem Short.succ : Short u (u · + 1) := Short.refl.add (.const 1)

theorem Short.sum {s : Finset α} {n : α → I → ℕ} (h : ∀ a, Short u (n a)) : Short u fun i => ∑ a ∈ s, n a i := by
  simpa [← Finset.sum_apply] using sum_induction n (Short u) (fun _ _ => add) (const 0) fun a _ => h a

namespace Digits

theorem smul [Algebra k R] {c : I → k} (a : Digits u c) (b : Digits u f) : Digits u fun i => c i • f i := by
  simpa [Algebra.smul_def] using (a.map (algebraMap k R)).mul b

theorem univ_sum [∀ i, Fintype (V i)] {f : ∀ i, V i → R} (h : Digits (I := Σ i, V i) (u ·.1) fun p => f p.1 p.2) (few : HasFewDigits u (card <| V ·)) :
    Digits u fun i => ∑ v, f i v := .sum (h.comp fun p : Σ i, (univ : Finset (V i)) => ⟨p.1, p.2⟩) few

theorem lift {f : I → R'} (h : Digits u f) {φ : R →+* R'} (onto : Function.Surjective φ) : ∃ g, Digits u g ∧ ∀ i, φ (g i) = f i := by
  obtain ⟨G, h, l⟩ := DigitsOn.lift h onto
  choose g m e using fun i => l i rfl
  exact ⟨g, h.seq id m, e⟩

theorem words (h : Digits u f) : ∃ (r : ℕ) (s : Fin r → R) (V : I → Idx) (c : (Σ i, V i) → ℤ) (e : (Σ i, V i) → Fin r → ℕ), HasFewDigits u (card <| V ·) ∧
    Digits (u ·.1) c ∧ (∀ j, Short (u ·.1) (e · j)) ∧ ∀ i, f i = ∑ v, c ⟨i, v⟩ • ∏ j, s j ^ e ⟨i, v⟩ j := by
  obtain ⟨S, N, fin, few, h⟩ := h.cost
  obtain ⟨r, s, -, rfl⟩ := fin.fin_param
  choose p cost e using fun i => HasGeneratedWeightLeCost.lift (eval₂Hom (Int.castRingHom R) s) (S := .range X) ((h i).mono (Set.range_subset_iff.2 fun j => ⟨X j, by simp⟩))
  have h := cost_digits_of_hasFewDigits (Set.finite_range X) few cost
  exact ⟨r, s, fun i => .of (p i).support, fun v => (p v.1).coeff v.2.1, (·.2.1), by simpa using h.support, (h.comp _).coeff _,
    fun j => h.degree.mono fun _ => Finsupp.le_degree .., fun i => (e i).symm.trans ((eval₂_eq' ..).trans ((sum_attach ..).symm.trans (by simp)))⟩

theorem monomials {σ : Type} [Finite σ] {f : I → MvPolynomial σ R} (h : Digits u f) (φ : I → MvPolynomial σ R →+ R')
    (k : ∀ {J : Type} (e : J → I) (m : J → σ →₀ ℕ) (c : J → R), Short (u <| e ·) (m · |>.degree) → Digits (u <| e ·) c →
      Digits (u <| e ·) fun j => φ (e j) (MvPolynomial.monomial (m j) (c j))) : Digits u fun i => φ i (f i) :=
  (sum (f := fun i m => φ i (MvPolynomial.monomial m ((f i).coeff m))) (k Sigma.fst _ _ h.degree ((h.comp _).coeff _)) h.support).congr fun i => by
    rw [← map_sum, ← as_sum]

theorem component {σ G : Type} [Finite σ] [AddCommMonoid G] {f : I → MvPolynomial σ R} (h : Digits u f) (w : σ → G) (g : I → G) :
    Digits u fun i => weightedHomogeneousComponent w (g i) (f i) := by
  classical
  exact h.monomials (fun i => (weightedHomogeneousComponent w (g i)).toAddMonoidHom) fun _ m c a b =>
    ((monomial a b).ite (const 0)).congr fun j => (weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w (m j) (c j) rfl)).symm

theorem proj {X : Variety k} [Algebra.FiniteType k X.A] {f : I → X.A} (h : Digits u f) (g : I → X.G) : Digits u fun i => X.O.proj (g i) (f i) := by
  classical
  obtain ⟨T, top⟩ := Algebra.FiniteType.out (R := k) (A := X.A)
  let s (p : Σ a : T, X.O.degrees a.1) : X.A := X.O.proj p.2 p.1.1
  obtain ⟨p, h, e⟩ := h.lift (φ := (aeval (R := k) s).toRingHom) fun a => Algebra.adjoin_le (S := (aeval s).range)
    (fun a m => by rw [← X.O.sum_proj a]; exact sum_mem fun g n => ⟨.X ⟨⟨a, m⟩, g, n⟩, aeval_X ..⟩) (top.ge trivial)
  simp only [← e]
  refine h.monomials (fun i => (X.O.proj (g i) ∘ₗ (aeval s).toLinearMap).toAddMonoidHom) fun _ m c a b =>
    (((monomial a b).map (aeval s)).ite (const 0)).congr fun j => (X.O.proj_eq_ite (h := ∑ p ∈ (m j).support, m j p • p.2.1) ?_ _).symm
  rw [aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (SetLike.prod_pow_mem_graded X.deg _ _ _ fun _ _ => X.O.proj_mem ..)

end Digits

theorem eventually_radical [Fintype α] {s : α → R} {z} (h : z ∈ (Ideal.span (.range s)).radical) (l : Short u n) (pos : ∀ i, 0 < n i) :
    ∀ᶠ N : ℕ in atTop, ∃ c : α → I → R, (∀ a, Digits u (c a)) ∧ ∀ i, z ^ (N * n i) = ∑ a, c a i * s a ^ n i := by
  classical
  let P (y : I → R) := ∃ c : α → I → R, (∀ a, Digits u (c a)) ∧ ∀ i, y i = ∑ a, c a i * s a ^ n i
  have comb {x y a b w} : P x → P y → Digits u a → Digits u b → (∀ i, w i = a i * x i + b i * y i) → P w := fun ⟨c, p, e⟩ ⟨d, q, f⟩ ha hb k =>
    ⟨_, fun j => (ha.mul (p j)).add (hb.mul (q j)), by simp [k, e, f, mul_sum, add_mul, mul_assoc, sum_add_distrib]⟩
  have mul {x a w} (p : P x) (ha : Digits u a) (k : ∀ i, w i = a i * x i) : P w := comb p p ha (.const 0) (by simpa)
  obtain ⟨m, h⟩ := h
  obtain ⟨N, p⟩ : ∃ N, P fun i => (z ^ m) ^ (N * n i) := by
    generalize z ^ m = z at h
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨a, rfl⟩ := h; exact ⟨1, fun b _ => if b = a then 1 else 0, fun _ => .const _, by simp⟩
    | zero => exact ⟨1, 0, fun _ => .const 0, fun i => by simp [(pos i).ne']⟩
    | smul a _ _ p => exact p.imp fun N p => mul p (.power a (l.mul N)) fun _ => mul_pow ..
    | add x y _ _ p q =>
      obtain ⟨M, p⟩ := p; obtain ⟨N, q⟩ := q
      have s := (l.mul (M + N)).comp (Sigma.fst (β := fun i => range ((M + N) * n i + 1)))
      have key (c : I → ℕ → Prop) (a b : I → ℕ) : Digits u fun i => ∑ j ∈ range ((M + N) * n i + 1),
          if c i j then x ^ (j - a i) * y ^ ((M + N) * n i - j - b i) * ((M + N) * n i).choose j else 0 :=
        .sum (.ite (((Digits.power x (s.mono fun j => (Nat.sub_le ..).trans (mem_range_succ_iff.1 j.2.2))).mul (.power y (s.mono fun _ => by omega))).mul
          (.natCast ((s.pow 2).mono fun _ => Nat.choose_le_two_pow ..))) (.const 0)) (by simpa using ((l.mul _).add (.const 1)).hasFewDigits_of_short)
      refine ⟨M + N, comb p q (key (M * n · ≤ ·) (M * n ·) 0) (key (¬ M * n · ≤ ·) 0 (N * n ·)) fun i => ?_⟩
      rw [add_pow, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases c : M * n i ≤ j <;> simp only [c, not_true, not_false_iff, ite_true, ite_false, Pi.zero_apply, Nat.sub_zero]
      · rw [← pow_sub_mul_pow x c]; ring
      · rw [← pow_sub_mul_pow y (m := N * n i) (by rw [add_mul]; omega)]; ring
  exact (eventually_ge_atTop (m * N)).mono fun M k => mul p (.power z (l.mul (M - m * N))) fun i => by
    rw [← pow_mul, ← pow_add, ← mul_assoc, ← add_mul, Nat.sub_add_cancel k]

class CardHasFewDigits (u : I → ℕ) (V : I → Type) [∀ i, Fintype (V i)] : Prop where
  out : HasFewDigits u (card <| V ·)

section
variable [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
instance [Fintype α] : CardHasFewDigits u fun _ => α := ⟨.const _⟩
instance [a : CardHasFewDigits u V] [b : CardHasFewDigits u W] : CardHasFewDigits u fun i => V i × W i := ⟨by simpa using a.1.mul b.1⟩
instance [a : CardHasFewDigits u V] [b : CardHasFewDigits u W] : CardHasFewDigits u fun i => V i ⊕ W i := ⟨by simpa using a.1.add b.1⟩
instance [a : CardHasFewDigits u V] [Fintype α] [DecidableEq α] : CardHasFewDigits u fun i => α → V i := ⟨by simpa using a.1.pow _⟩
theorem CardHasFewDigits.comp (h : CardHasFewDigits u V) (e : J → I) : CardHasFewDigits (u <| e ·) (V <| e ·) := ⟨h.1.comp e⟩
end

namespace Digits₂
variable {a b : ∀ i, Matrix (V i) (W i) R}

theorem of (h : ∀ {J : Type} (e : J → I) (v : ∀ j, V (e j)) (w : ∀ j, W (e j)), Digits (u <| e ·) fun j => a (e j) (v j) (w j)) : Digits₂ u a := digits₂_iff.2 (h ..)
theorem congr (h : Digits₂ u a) (e : ∀ i, a i = b i) : Digits₂ u b := funext e ▸ h
theorem comp (h : Digits₂ u a) (e : J → I) : Digits₂ (u <| e ·) (a <| e ·) := DigitsOn.comp h e
theorem unit {u'} (h : Digits₂ u a) (l : Short u' u) : Digits₂ u' a := DigitsOn.unit h l
theorem zero : Digits₂ u fun i => (0 : Matrix (V i) (W i) R) := of fun _ _ _ => .const 0
theorem add (h : Digits₂ u a) (k : Digits₂ u b) : Digits₂ u fun i => a i + b i := of fun _ _ _ => (h.seq ..).add (k.seq ..)
theorem sub (h : Digits₂ u a) (k : Digits₂ u b) : Digits₂ u fun i => a i - b i := of fun _ _ _ => (h.seq ..).sub (k.seq ..)
theorem neg (h : Digits₂ u a) : Digits₂ u fun i => -a i := of fun _ _ _ => (h.seq ..).neg
theorem smul (h : Digits₂ u a) (k : Digits u f) : Digits₂ u fun i => f i • a i := of fun e _ _ => (k.comp e).mul (h.seq ..)
theorem map {F : Type} [FunLike F R R'] [RingHomClass F R R'] (h : Digits₂ u a) (φ : F) : Digits₂ u fun i => (a i).map φ := of fun _ _ _ => (h.seq ..).map φ
theorem one [∀ i, DecidableEq (V i)] : Digits₂ u fun i => (1 : Matrix (V i) (V i) R) := of fun _ _ _ => .ite (.const 1) (.const 0)

theorem submatrix (h : Digits₂ u a) (v : ∀ i, V' i → V i) (w : ∀ i, W' i → W i) : Digits₂ u fun i => (a i).submatrix (v i) (w i) := of fun _ _ _ => h.seq ..

theorem kronecker {b : ∀ i, Matrix (V' i) (W' i) R} (h : Digits₂ u a) (k : Digits₂ u b) : Digits₂ u fun i => a i ⊗ₖ b i := of fun _ _ _ => (h.seq ..).mul (k.seq ..)

theorem mul [∀ i, Fintype (W i)] [s : CardHasFewDigits u W] {b : ∀ i, Matrix (W i) (U i) R} (h : Digits₂ u a) (k : Digits₂ u b) : Digits₂ u fun i => a i * b i :=
  of fun e _ _ => .univ_sum ((h.seq ..).mul (k.seq ..)) (s.1.comp e)

theorem sum {s : Finset α} {a : α → ∀ i, Matrix (V i) (W i) R} (h : ∀ p, Digits₂ u (a p)) : Digits₂ u fun i => ∑ p ∈ s, a p i :=
  of fun _ _ _ => (Digits.finset_sum fun p _ => (h p).seq ..).congr fun _ => (Matrix.sum_apply ..).symm

theorem fromCols {b : ∀ i, Matrix (V i) (W' i) R} (h : Digits₂ u a) (k : Digits₂ u b) : Digits₂ u fun i => (a i).fromCols (b i) :=
  (h.union k).mono fun _ _ ⟨v, w, e⟩ => by cases w; exacts [.inl ⟨v, _, e⟩, .inr ⟨v, _, e⟩]

theorem fromRows {b : ∀ i, Matrix (V' i) (W i) R} (h : Digits₂ u a) (k : Digits₂ u b) : Digits₂ u fun i => (a i).fromRows (b i) :=
  (h.union k).mono fun _ _ ⟨v, w, e⟩ => by cases v; exacts [.inl ⟨_, w, e⟩, .inr ⟨_, w, e⟩]

theorem blocks [Finite α] {a : α → ∀ i, Matrix (V i) (W i) R} (h : ∀ p, Digits₂ u (a p)) {b : ∀ i, Matrix (V' i) (W' i) R}
    (e : ∀ i v' w', ∃ p v w, a p i v w = b i v' w') : Digits₂ u b := (DigitsOn.iUnion h).mono fun i _ ⟨v, w, k⟩ => Set.mem_iUnion.2 (k ▸ e i v w)

end Digits₂

namespace Digit.ShortDeg
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {g h : I → G}
theorem add (a : ShortDeg u g) (b : ShortDeg u h) : ShortDeg u fun i => g i + h i := fun φ => ((a φ).add (b φ)).mono fun _ => by simp [Int.natAbs_add_le]
theorem neg (a : ShortDeg u g) : ShortDeg u fun i => -g i := fun φ => by simpa using a φ
theorem sub (a : ShortDeg u g) (b : ShortDeg u h) : ShortDeg u fun i => g i - h i := by simpa [sub_eq_add_neg] using a.add b.neg
theorem const (g : G) : ShortDeg u fun _ => g := fun _ => .const _
theorem smul {n : I → ℕ} (s : Short u n) (g : G) : ShortDeg u fun i => n i • g := fun φ => (s.mul (φ g).natAbs).mono fun _ => by simp [Int.natAbs_mul, mul_comm]
theorem map (a : ShortDeg u g) (f : G →+ H) : ShortDeg u fun i => f (g i) := fun φ => a (φ.comp f)
theorem comp {J : Type} (a : ShortDeg u g) (e : J → I) : ShortDeg (u <| e ·) (g <| e ·) := fun φ => (a φ).comp e
theorem unit {u'} (a : ShortDeg u g) (l : Short u' u) : ShortDeg u' g := fun φ => l.trans (a φ)
theorem prod {h : I → H} (a : ShortDeg u g) (b : ShortDeg u h) : ShortDeg u fun i => (g i, h i) := by simpa using (a.map (.inl G H)).add (b.map (.inr G H))

theorem pi {ι : Type} [Fintype ι] {g : I → ι → ℤ} (h : ∀ a, Short u fun i => (g i a).natAbs) : ShortDeg u g := by
  classical
  convert sum_induction (s := univ) (fun a i => g i a • (Pi.single a 1 : ι → ℤ)) (ShortDeg u) (fun _ _ => add) (const 0)
    fun a _ φ => ((h a).mul (φ (Pi.single a 1)).natAbs).mono fun _ => by rw [map_zsmul]; simp [Int.natAbs_mul, mul_comm]
  ext; simp [Pi.single_apply]
end Digit.ShortDeg

theorem Digits₁.of {f : ∀ i, V i → R} (h : ∀ {J : Type} (e : J → I) (v : ∀ j, V (e j)), Digits (u <| e ·) fun j => f (e j) (v j)) : Digits₁ u f := digits₁_iff.2 (h ..)

theorem Digits₁.vecMul [∀ i, Fintype (V i)] [s : CardHasFewDigits u V] {f : ∀ i, V i → R} {a : ∀ i, Matrix (V i) (W i) R} (h : Digits₁ u f) (k : Digits₂ u a) :
    Digits₁ u fun i => f i ᵥ* a i := .of fun e _ => .univ_sum ((h.seq ..).mul (k.seq ..)) (s.1.comp e)

end Arakelov
