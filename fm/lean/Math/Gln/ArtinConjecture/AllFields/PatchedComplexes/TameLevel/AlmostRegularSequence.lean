import Mathlib
noncomputable section
open scoped Classical
namespace ArtinAllFields.Tm
variable {R Λ A ι M M' : Type} [CommRing R] [CommRing Λ] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Fintype ι]

def Ran (t : ι → Module.End R M) (s : Finset ι) (m : M) : Prop := ∃ y : ι → M, ∑ i ∈ s, t i (y i) = m

def Almost (t : ι → Module.End R M) (Δ : R) (Z : M → Prop) : Prop := ∃ w : FreeAlgebra R ι, FreeAlgebra.lift R (fun _ => (0 : R)) w = Δ ∧
  (∀ s, ∀ i ∉ s, ∀ m, Ran t s (t i m) → Ran t s (FreeAlgebra.lift R t w m)) ∧ ∀ m, Z m → Ran t .univ (Δ • m)

theorem word_map {B B' : Type} [Semiring B] [Semiring B'] [Algebra R B] [Algebra R B'] [Module R M'] [Module B M] [Module B' M']
    [IsScalarTower R B M] [IsScalarTower R B' M'] (f : M →ₗ[R] M') (t : ι → B) (t' : ι → B') (h : ∀ i m, f (t i • m) = t' i • f m) (w m) :
    f (FreeAlgebra.lift R t w • m) = FreeAlgebra.lift R t' w • f m := by
  induction w using FreeAlgebra.induction generalizing m <;> simp [*, mul_smul, add_smul]

theorem word_hom {B : Type} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (t : ι → A) (w) :
    f (FreeAlgebra.lift R t w) = FreeAlgebra.lift R (fun i => f (t i)) w := by
  induction w using FreeAlgebra.induction <;> simp [*]

theorem mem_span_smul [Module A M] {τ : ι → A} {s : Finset ι} {m : M} :
    m ∈ Ideal.span (τ '' s) • (⊤ : Submodule A M) ↔ ∃ y : ι → M, ∑ i ∈ s, τ i • y i = m := by
  refine ⟨fun h => Submodule.smul_induction_on h (fun r hr n _ => ?_) ?_,
    fun ⟨y, e⟩ => e ▸ sum_mem fun i hi => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, hi, rfl⟩) trivial⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' A).1 hr
    exact ⟨(c · • n), by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
  · rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩; exact ⟨y + z, by simp [Finset.sum_add_distrib]⟩

theorem Almost.sum [Module R M'] {t : ι → Module.End R M} {Δ Z} (h : Almost t Δ Z) {B : Type} (E : M' ≃ₗ[R] B →₀ M) {t' : ι → Module.End R M'}
    {Z' : M' → Prop} (e : ∀ i m b, E (t' i m) b = t i (E m b)) (z : ∀ m, Z' m → ∀ b, Z (E m b)) : Almost t' Δ Z' := by
  have key (s m) : Ran t' s m ↔ ∀ b, Ran t s (E m b) := by
    refine ⟨fun ⟨y, k⟩ b => ⟨fun i => E (y i) b, by simp [← k, e]⟩, fun k => ?_⟩
    choose y k using k
    refine ⟨fun i => E.symm (.indicator (E m).support fun b _ => y b i), E.injective (Finsupp.ext fun b => ?_)⟩
    by_cases c : E m b = 0 <;> simp [e, c, k]
  obtain ⟨w, a, r, c⟩ := h
  have k (m b) : E (FreeAlgebra.lift R t' w m) b = FreeAlgebra.lift R t w (E m b) := word_map (Finsupp.lapply b ∘ₗ E.toLinearMap) t' t (e · · b) w m
  refine ⟨w, a, ?_⟩
  simp only [key, e, k, map_smul]
  exact ⟨fun s i n m h b => r s i n _ (h b), fun m h b => c _ (z m h b)⟩

theorem Almost.restrict [Module A M] [IsScalarTower R A M] {t : ι → Module.End A M} {Δ Z} (h : Almost t (algebraMap R A Δ) Z)
    (su : Function.Surjective (algebraMap R A)) : Almost (fun i => (t i).restrictScalars R) Δ Z := by
  have key (w) : ∃ v, algebraMap R A (FreeAlgebra.lift R (fun _ => (0 : R)) v) = FreeAlgebra.lift A (fun _ => (0 : A)) w ∧
      ∀ m, FreeAlgebra.lift R (fun i => (t i).restrictScalars R) v m = FreeAlgebra.lift A t w m := by
    induction w using FreeAlgebra.induction with
    | grade0 a => obtain ⟨r, rfl⟩ := su a; exact ⟨algebraMap R _ r, by simp⟩
    | grade1 i => exact ⟨.ι R i, by simp⟩
    | mul _ _ a b => obtain ⟨a, h, k⟩ := a; obtain ⟨b, h', k'⟩ := b; exact ⟨a * b, by simp [h, k, h', k']⟩
    | add _ _ a b => obtain ⟨a, h, k⟩ := a; obtain ⟨b, h', k'⟩ := b; exact ⟨a + b, by simp [h, k, h', k']⟩
  obtain ⟨w, a, r, c⟩ := h
  obtain ⟨v, e, k⟩ := key w
  refine ⟨v + algebraMap R _ (Δ - FreeAlgebra.lift R (fun _ => (0 : R)) v), by simp, fun s i n m h => ?_, fun m h => algebraMap_smul A Δ m ▸ c m h⟩
  rw [map_add, LinearMap.add_apply, AlgHom.commutes, Module.algebraMap_end_apply, ← algebraMap_smul A, map_sub, e, a, sub_self, zero_smul, add_zero, k]
  exact r s i n m h

open Polynomial
variable {N : ℕ}

def cf (Y : Fin N → A) (k : ℕ) : A := (-1) ^ k * ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, Y i

def disc (x : Fin N → R) : R := ∏ a ∈ (Finset.univ : Finset (Fin N)).offDiag, (x a.1 - x a.2)

@[simp] theorem map_signedEsymm {F : Type} [FunLike F A Λ] [RingHomClass F A Λ] (f : F) (Y : Fin N → A) (k) : f (cf Y k) = cf (fun i => f (Y i)) k := by simp [cf]

theorem coeff_prod_one_sub_C_mul_X (Y : Fin N → A) (k) : (∏ j, (1 - C (Y j) * X)).coeff k = cf Y k := by
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg, Finset.prod_one_add, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, finset_sum_coeff,
    coeff_C_mul_X_pow, cf, Finset.powersetCard_eq_filter, Finset.mul_sum, Finset.sum_filter]
  simp +contextual [Finset.prod_neg, @eq_comm _ k]

end ArtinAllFields.Tm
