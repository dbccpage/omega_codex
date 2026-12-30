import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open NumberField Complex
open scoped Classical nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {m : Ideal (𝓞 K)}

theorem out_mk_sub_mem (m : Ideal (𝓞 K)) (a : 𝓞 K) : (Ideal.Quotient.mk m a).out - a ∈ m := by
  rw [← Ideal.Quotient.eq]
  exact Quotient.out_eq _

def idealEquivCoeIdeal (I : Ideal (𝓞 K)) : I ≃ {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)} :=
  (Submodule.equivMapOfInjective (Algebra.linearMap (𝓞 K) K) RingOfIntegers.coe_injective I).toEquiv

theorem idealEquivCoeIdeal_apply (I : Ideal (𝓞 K)) (x : I) : ((idealEquivCoeIdeal I x : _) : K) = ((x : 𝓞 K) : K) := rfl

theorem exists_equiv_spanSingleton_mul (B : Ideal (𝓞 K)) {γ : K} (hγ : γ ≠ 0) {D : FractionalIdeal (𝓞 K)⁰ K}
    (hD : FractionalIdeal.spanSingleton (𝓞 K)⁰ γ * (B : FractionalIdeal (𝓞 K)⁰ K) = D) :
    ∃ e : B ≃ {x : K // x ∈ D}, ∀ b, ((e b : _) : K) = γ * ((b : 𝓞 K) : K) := by
  refine ⟨Equiv.ofBijective (fun b => ⟨γ * ((b : 𝓞 K) : K), hD ▸ FractionalIdeal.mul_mem_mul
    (FractionalIdeal.mem_spanSingleton_self _ γ) (FractionalIdeal.mem_coeIdeal_of_mem _ b.2)⟩)
    ⟨?_, ?_⟩, fun b => rfl⟩
  · intro a b h
    exact Subtype.ext (RingOfIntegers.ext (mul_left_cancel₀ hγ (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    rw [← hD] at hx
    obtain ⟨y, hy, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hx
    obtain ⟨z, hz, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
    exact ⟨⟨z, hz⟩, rfl⟩

theorem exists_equiv_quotient_prod_mul {A C : Ideal (𝓞 K)} {δ : 𝓞 K} (hA : A ≠ ⊥) (hC : IsCoprime C m)
    (h : Ideal.span {δ} = A * C) :
    ∃ e : (𝓞 K ⧸ m) × ↥(A * m) ≃ A, ∀ p, ((e p : A) : 𝓞 K) = δ * p.1.out + p.2 := by
  have hδA : δ ∈ A := by
    rw [← Ideal.span_singleton_le_iff_mem, h]; exact Ideal.mul_le_left
  have hcancel : ∀ x, δ * x ∈ A * m → x ∈ m := fun x hx => by
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_mul_span_singleton, h,
      mul_assoc, ← Ideal.dvd_iff_le, mul_dvd_mul_iff_left hA, Ideal.dvd_iff_le] at hx
    rw [← Ideal.span_singleton_le_iff_mem]
    calc Ideal.span {x} = (C ⊔ m) * Ideal.span {x} := by
          rw [Ideal.isCoprime_iff_sup_eq.1 hC, Ideal.top_mul]
      _ ≤ m := by rw [Ideal.sup_mul]; exact sup_le hx Ideal.mul_le_left
  refine ⟨Equiv.ofBijective (fun p => ⟨δ * p.1.out + p.2,
    A.add_mem (A.mul_mem_right _ hδA) ((Ideal.mul_le_left : A * m ≤ A) p.2.2)⟩) ⟨?_, ?_⟩, fun p => rfl⟩
  · rintro ⟨q, a⟩ ⟨r, b⟩ he
    have he' : δ * q.out + (a : 𝓞 K) = δ * r.out + (b : 𝓞 K) := congrArg Subtype.val he
    have hqr : q = r := by
      rw [← Ideal.Quotient.mk_out q, ← Ideal.Quotient.mk_out r, Ideal.Quotient.eq]
      refine hcancel _ ?_
      rw [show δ * (q.out - r.out) = (b : 𝓞 K) - a by linear_combination he']
      exact Ideal.sub_mem _ b.2 a.2
    subst hqr
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he'))
  · rintro ⟨x, hx⟩
    have hx' : x ∈ Ideal.span {δ} ⊔ A * m := by
      rw [h, ← Ideal.mul_sup, Ideal.isCoprime_iff_sup_eq.1 hC, Ideal.mul_top]; exact hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 hy
    refine ⟨⟨Ideal.Quotient.mk m w, ⟨z - δ * ((Ideal.Quotient.mk m w).out - w),
      Ideal.sub_mem _ hz (Ideal.mul_mem_mul hδA (out_mk_sub_mem m w))⟩⟩, Subtype.ext ?_⟩
    change δ * (Ideal.Quotient.mk m w).out + (z - δ * ((Ideal.Quotient.mk m w).out - w)) = δ * w + z
    ring

theorem eq_of_out_sub_out_mem {m : Ideal (𝓞 K)} {x y : 𝓞 K ⧸ m} (h : x.out - y.out ∈ m) : x = y := by
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Ideal.Quotient.eq.2 h

theorem finsum_out_eq_finsum_of_representatives {A : Type} (J : Ideal (𝓞 K)) (f : 𝓞 K → ℂ) (hf : ∀ a b, a - b ∈ J → f a = f b)
    (e : A → 𝓞 K) (h1 : ∀ a b, e a - e b ∈ J → a = b) (h2 : ∀ x, ∃ a, e a - x ∈ J) :
    ∑ᶠ x : 𝓞 K ⧸ J, f x.out = ∑ᶠ a, f (e a) := by
  symm
  refine finsum_eq_of_bijective (fun a => Ideal.Quotient.mk J (e a))
    ⟨fun a b h => h1 a b (Ideal.Quotient.eq.1 h), fun x => ?_⟩ fun a => (hf _ _ (out_mk_sub_mem J _)).symm
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, ha⟩ := h2 x
  exact ⟨a, Ideal.Quotient.eq.2 ha⟩

end AlgebraicNumberTheory
