import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Discriminant
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Monad
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.TorusLaurentCharacters

def IsLaurentPolynomialFunction {P : Type} [Fintype P] (f : (P → ℂˣ) → ℂ) : Prop :=
  ∃ (H : MvPolynomial P ℂ) (R : ℕ), ∀ u, f u * ∏ p, ((u p : ℂˣ) : ℂ) ^ R = eval (fun p => ((u p : ℂˣ) : ℂ)) H

section lau
variable {P : Type} [Fintype P] [DecidableEq P]

theorem isLaurentPolynomialFunction_congr {f g : (P → ℂˣ) → ℂ} (hg : IsLaurentPolynomialFunction g) (e : ∀ u, f u = g u) : IsLaurentPolynomialFunction f := by
  have : f = g := funext e
  rwa [this]

theorem laurent_const (c : ℂ) : IsLaurentPolynomialFunction fun _ : P → ℂˣ => c := ⟨C c, 0, fun u => by simp⟩

theorem laurent_coord (p : P) : IsLaurentPolynomialFunction fun u : P → ℂˣ => ((u p : ℂˣ) : ℂ) := ⟨X p, 0, fun u => by simp⟩

theorem laurent_coord_inv (p : P) : IsLaurentPolynomialFunction fun u : P → ℂˣ => (((u p)⁻¹ : ℂˣ) : ℂ) := by
  refine ⟨∏ q ∈ Finset.univ.erase p, X q, 1, fun u => ?_⟩
  rw [map_prod]
  simp only [pow_one, eval_X]
  rw [← Finset.mul_prod_erase Finset.univ (fun q => ((u q : ℂˣ) : ℂ)) (Finset.mem_univ p), ← mul_assoc]
  simp

theorem isLaurentPolynomialFunction_add {f g : (P → ℂˣ) → ℂ} (hf : IsLaurentPolynomialFunction f) (hg : IsLaurentPolynomialFunction g) : IsLaurentPolynomialFunction fun u => f u + g u := by
  obtain ⟨H1, R1, h1⟩ := hf
  obtain ⟨H2, R2, h2⟩ := hg
  refine ⟨H1 * ∏ p, X p ^ R2 + H2 * ∏ p, X p ^ R1, R1 + R2, fun u => ?_⟩
  simp only [map_add, map_mul, map_prod, map_pow, eval_X, ← h1, ← h2, pow_add, Finset.prod_mul_distrib]
  ring

theorem isLaurentPolynomialFunction_mul {f g : (P → ℂˣ) → ℂ} (hf : IsLaurentPolynomialFunction f) (hg : IsLaurentPolynomialFunction g) : IsLaurentPolynomialFunction fun u => f u * g u := by
  obtain ⟨H1, R1, h1⟩ := hf
  obtain ⟨H2, R2, h2⟩ := hg
  refine ⟨H1 * H2, R1 + R2, fun u => ?_⟩
  simp only [map_mul, ← h1, ← h2, pow_add, Finset.prod_mul_distrib]
  ring

theorem laurent_finset_sum {ι : Type} (s : Finset ι) {f : ι → (P → ℂˣ) → ℂ} (hf : ∀ i ∈ s, IsLaurentPolynomialFunction (f i)) :
    IsLaurentPolynomialFunction fun u => ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using laurent_const (P := P) 0
  | insert a s ha ih =>
    have := isLaurentPolynomialFunction_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact isLaurentPolynomialFunction_congr this fun u => by rw [Finset.sum_insert ha]

theorem laurent_finset_prod {ι : Type} (s : Finset ι) {f : ι → (P → ℂˣ) → ℂ} (hf : ∀ i ∈ s, IsLaurentPolynomialFunction (f i)) :
    IsLaurentPolynomialFunction fun u => ∏ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using laurent_const (P := P) 1
  | insert a s ha ih =>
    have := isLaurentPolynomialFunction_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact isLaurentPolynomialFunction_congr this fun u => by rw [Finset.prod_insert ha]

theorem laurent_pow {f : (P → ℂˣ) → ℂ} (hf : IsLaurentPolynomialFunction f) (m : ℕ) : IsLaurentPolynomialFunction fun u => f u ^ m := by
  induction m with
  | zero => simpa using laurent_const (P := P) 1
  | succ m ih => exact isLaurentPolynomialFunction_congr (isLaurentPolynomialFunction_mul ih hf) fun u => pow_succ _ _

theorem laurent_coord_zpow (p : P) (m : ℤ) : IsLaurentPolynomialFunction fun u : P → ℂˣ => ((u p : ℂˣ) : ℂ) ^ m := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact isLaurentPolynomialFunction_congr (laurent_pow (laurent_coord p) k) fun u => by simp
  · exact isLaurentPolynomialFunction_congr (laurent_pow (laurent_coord_inv p) k) fun u => by simp [zpow_neg, inv_pow]

theorem laurent_mvPolynomial_eval {Q : Type} (F : MvPolynomial Q ℂ) {g : Q → (P → ℂˣ) → ℂ} (hg : ∀ q, IsLaurentPolynomialFunction (g q)) :
    IsLaurentPolynomialFunction fun u => eval (fun q => g q u) F := by
  induction F using MvPolynomial.induction_on with
  | C a => exact isLaurentPolynomialFunction_congr (laurent_const a) fun u => by simp
  | add p q hp hq => exact isLaurentPolynomialFunction_congr (isLaurentPolynomialFunction_add hp hq) fun u => by simp
  | mul_X p q hp => exact isLaurentPolynomialFunction_congr (isLaurentPolynomialFunction_mul hp (hg q)) fun u => by simp
end lau

section dens
variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem dens {K : Type} [Field K] [NumberField K] (H : MvPolynomial ((K →+* ℂ) × τ) ℂ)
    (h : ∀ x : τ → K, eval (fun p => p.1 (x p.2)) H = 0) (z : (K →+* ℂ) × τ → ℂ) : eval z H = 0 := by
  classical
  set n := Module.finrank ℚ K
  let b : Module.Basis (Fin n) ℚ K := Module.finBasis ℚ K
  have hc : Fintype.card (K →ₐ[ℚ] ℂ) = n := AlgHom.card ℚ K ℂ
  let e : Fin n ≃ (K →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq hc).symm
  let eι : Fin n ≃ (K →+* ℂ) := e.trans (RingHom.equivRatAlgHom K ℂ).symm
  let A : Matrix (Fin n) (Fin n) ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ b e
  have hA : ∀ s j, A s j = eι j (b s) := fun s j => rfl
  have hdet : A.det ≠ 0 := by
    intro h0
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
    rw [show Algebra.embeddingsMatrixReindex ℚ ℂ b e = A from rfl, h0] at this
    simp at this
    exact Algebra.discr_not_zero_of_basis ℚ b this
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)
  let G : MvPolynomial (Fin n × τ) ℂ :=
    bind₁ (fun p : (K →+* ℂ) × τ => ∑ s, C (A s (eι.symm p.1)) * X (s, p.2)) H
  have hG : ∀ q, eval q G = eval (fun p => ∑ s, A s (eι.symm p.1) * q (s, p.2)) H := fun q => by
    show eval₂Hom (RingHom.id ℂ) q (bind₁ _ H) = eval₂Hom (RingHom.id ℂ) _ H
    rw [eval₂Hom_bind₁]
    refine congrArg (fun w => eval₂Hom (RingHom.id ℂ) w H) (funext fun p => ?_)
    show eval q _ = _
    simp
  have G0 : G = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset G
      (fun i => (Finset.range (G.degreeOf i + 1)).image (fun m : ℕ => (m : ℂ))) (fun i => ?_) (fun x hx => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega
    · choose N _ hN using fun i => Finset.mem_image.1 (hx i)
      rw [hG]
      refine (congrArg (fun w => eval w H) (funext fun p => ?_)).trans (h (fun c => ∑ s, (N (s, c) : K) * b s))
      show _ = p.1 (∑ s, (N (s, p.2) : K) * b s)
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hA, Equiv.apply_symm_apply, map_mul, map_natCast, ← hN, mul_comm]
  let q : Fin n × τ → ℂ := fun sc => ∑ j, A⁻¹ j sc.1 * z (eι j, sc.2)
  have := hG q
  rw [G0, map_zero] at this
  rw [this]
  refine congrArg (fun w => eval w H) (funext fun p => ?_)
  simp only [q, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ s, A s (eι.symm p.1) * (A⁻¹ j s * z (eι j, p.2)) = (A⁻¹ * A) j (eι.symm p.1) * z (eι j, p.2) := by
    intro j; rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
  simp only [this, hinv, Matrix.one_apply]
  rw [Finset.sum_eq_single (eι.symm p.1)]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem laurent_eq_zero_of_vanish_on_embeddings {K : Type} [Field K] [NumberField K] {f : ((K →+* ℂ) × τ → ℂˣ) → ℂ} (hf : IsLaurentPolynomialFunction f)
    (h0 : ∀ x : τ → Kˣ, f (fun p => Units.map p.1.toMonoidHom (x p.2)) = 0) (u : (K →+* ℂ) × τ → ℂˣ) : f u = 0 := by
  classical
  obtain ⟨H, R, hH⟩ := hf
  have hne : Nonempty (K →+* ℂ) := by
    have : 0 < Fintype.card (K →+* ℂ) := by
      rw [NumberField.Embeddings.card]; exact Module.finrank_pos
    exact Fintype.card_pos_iff.1 this
  obtain ⟨ι0⟩ := hne
  have key := dens (H * ∏ p, X p) (fun x => ?_) (fun p => ((u p : ℂˣ) : ℂ))
  · rw [map_mul, ← hH, map_prod] at key
    simp only [eval_X] at key
    have h1 : ∏ p, ((u p : ℂˣ) : ℂ) ^ R ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (u p).ne_zero
    have h2 : ∏ p, ((u p : ℂˣ) : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => (u p).ne_zero
    rcases mul_eq_zero.1 key with k | k
    · exact (mul_eq_zero.1 k).resolve_right h1
    · exact absurd k h2
  · rw [map_mul, map_prod]
    simp only [eval_X]
    by_cases hx : ∀ c, x c ≠ 0
    · have := hH (fun p => Units.map p.1.toMonoidHom (Units.mk0 (x p.2) (hx p.2)))
      rw [h0 (fun c => Units.mk0 (x c) (hx c)), zero_mul] at this
      simp only [Units.coe_map, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at this
      rw [← this, zero_mul]
    · push Not at hx
      obtain ⟨c, hc⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ (ι0, c)) (by simp [hc]), mul_zero]
end dens
end ArtinGaloisProofs.TorusLaurentCharacters
