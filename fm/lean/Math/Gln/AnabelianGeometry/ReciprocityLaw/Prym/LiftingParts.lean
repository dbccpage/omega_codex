import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Polynomial

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def cyclotomicPart (A : End K V) (N : ℕ) : Submodule K V := LinearMap.ker (aeval A (cyclotomic N K))

variable {A : End K V} {B : End K W} {N : ℕ}

theorem mem_cyclotomicPart {v : V} : v ∈ cyclotomicPart A N ↔ aeval A (cyclotomic N K) v = 0 :=
  Iff.rfl

theorem map_aeval (f : V →ₗ[K] W) (hf : ∀ v, f (A v) = B (f v)) (P : K[X]) (v : V) :
    f (aeval A P v) = aeval B P (f v) := by
  induction P using Polynomial.induction_on generalizing v with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval B), aeval_X, aeval_X, End.mul_apply, ih, hf,
      End.mul_apply]

theorem map_mem_cyclotomicPart (f : V →ₗ[K] W) (hf : ∀ v, f (A v) = B (f v)) {v : V}
    (hv : v ∈ cyclotomicPart A N) : f v ∈ cyclotomicPart B N := by
  rw [mem_cyclotomicPart, ← map_aeval f hf, mem_cyclotomicPart.1 hv, map_zero]

theorem exists_restrict_cyclotomicPart {G : Type} [Monoid G] (ρ : G →* End K V)
    (h : ∀ γ, Commute (ρ γ) A) (N : ℕ) :
    ∃ g : G →* End K (cyclotomicPart A N), ∀ γ v, (g γ v).1 = ρ γ v :=
  ⟨{ toFun γ := (ρ γ).restrict fun _ => map_mem_cyclotomicPart _ (LinearMap.congr_fun (h γ).eq)
     map_one' := by ext; simp
     map_mul' _ _ := by ext; simp }, fun _ _ => rfl⟩

theorem ne_zero_of_irreducible_cyclotomic (h : Irreducible (cyclotomic N K)) : N ≠ 0 := by
  rintro rfl
  simp at h

variable [CharZero K]

variable (A) in
def ratEval : ℚ[X] →+* End K V := (aeval A).toRingHom.comp (mapRingHom (algebraMap ℚ K))

theorem ratEval_apply (P : ℚ[X]) : ratEval A P = aeval A (P.map (algebraMap ℚ K)) := rfl

@[simp] theorem ratEval_X : ratEval A X = A := by simp [ratEval_apply]

@[simp] theorem ratEval_C (a : ℚ) : ratEval A (C a) = (a : K) • 1 := by
  simp [ratEval_apply, Algebra.algebraMap_eq_smul_one (A := End K V), -map_ratCast]

theorem cyclotomicPart_eq : cyclotomicPart A N = LinearMap.ker (ratEval A (cyclotomic N ℚ)) := by
  rw [ratEval_apply, map_cyclotomic, cyclotomicPart]

theorem map_ratEval (f : V →ₗ[K] W) (hf : ∀ v, f (A v) = B (f v)) (P : ℚ[X]) (v : V) :
    f (ratEval A P v) = ratEval B P (f v) := map_aeval f hf _ v

theorem comp_ratEval_mem (L : Submodule (⊥ : Subfield K) (V →ₗ[K] W)) (h : ∀ j ∈ L, j ∘ₗ A ∈ L)
    (P : ℚ[X]) {j : V →ₗ[K] W} (hj : j ∈ L) : j ∘ₗ ratEval A P ∈ L := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [ratEval_C, LinearMap.comp_smul]
    exact L.smul_mem ⟨a, SubfieldClass.ratCast_mem _ a⟩ hj
  | add P Q hP hQ => rw [map_add, LinearMap.comp_add]; exact add_mem hP hQ
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, ratEval_X]; exact h _ ih

theorem exists_partial_inverse (hA : IsOfFinOrder A) (hN : N ≠ 0) {Q : ℚ[X]}
    (hQ : IsCoprime (cyclotomic N ℚ) Q) :
    ∃ P : ℚ[X], (∀ v, ratEval A P v ∈ cyclotomicPart A N) ∧
      ∀ v ∈ cyclotomicPart A N, ratEval A P (ratEval A Q v) = v := by
  obtain ⟨m, hm, hAm⟩ := hA.exists_pow_eq_one
  obtain ⟨R, hR⟩ := (cyclotomic.dvd_X_pow_sub_one N ℚ).trans
    (dvd_pow_sub_one_of_dvd (dvd_mul_left N m))
  have separable : (cyclotomic N ℚ * R).Separable :=
    hR ▸ X_pow_sub_one_separable_iff.2 (Nat.cast_ne_zero.2 (mul_ne_zero hm.ne' hN))
  obtain ⟨a, b, hab⟩ := separable.isCoprime.mul_right hQ
  simp only [cyclotomicPart_eq, LinearMap.mem_ker]
  refine ⟨b * R, fun v => ?_, fun v hv => ?_⟩
  · rw [← End.mul_apply, ← map_mul, mul_left_comm, ← hR]
    simp [pow_mul, hAm]
  · simpa [hv] using congrArg (ratEval A · v) hab

theorem exists_projector (hA : IsOfFinOrder A) (hN : N ≠ 0) :
    ∃ P : ℚ[X], (∀ v, ratEval A P v ∈ cyclotomicPart A N) ∧
      ∀ v ∈ cyclotomicPart A N, ratEval A P v = v := by
  simpa using exists_partial_inverse hA hN isCoprime_one_right

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
