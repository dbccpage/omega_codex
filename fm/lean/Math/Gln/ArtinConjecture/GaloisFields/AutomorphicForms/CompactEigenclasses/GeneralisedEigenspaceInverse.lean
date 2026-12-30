import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.GeneralisedEigenspaceInverse

theorem sub_mem_span {k σ : Type} [Field k] (c : σ → k) (f : MvPolynomial σ k) :
    f - MvPolynomial.C (MvPolynomial.aeval c f) ∈
      Ideal.span (Set.range fun p => MvPolynomial.X p - MvPolynomial.C (c p)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    have := Ideal.add_mem _ hf hg
    convert this using 1
    simp only [map_add]
    ring
  | mul_X f p hf =>
    have h1 := Ideal.mul_mem_right (MvPolynomial.X p) _ hf
    have h2 := Ideal.mul_mem_left _ (MvPolynomial.C (MvPolynomial.aeval c f))
      (Ideal.subset_span ⟨p, rfl⟩ : MvPolynomial.X p - MvPolynomial.C (c p) ∈
        Ideal.span (Set.range fun p => MvPolynomial.X p - MvPolynomial.C (c p)))
    convert Ideal.add_mem _ h1 h2 using 1
    simp only [map_mul, MvPolynomial.aeval_X]
    ring

theorem inv_on {k σ M : Type} [Field k] [AddCommGroup M] [Module (MvPolynomial σ k) M] (c : σ → k) (y : M)
    (hy : ∀ p, ∃ n : ℕ, (MvPolynomial.X p - MvPolynomial.C (c p)) ^ n • y = 0) (τ : MvPolynomial σ k)
    (hτ : MvPolynomial.aeval c τ ≠ 0) : ∃ r : MvPolynomial σ k, τ • (r • y) = y := by
  let J : Ideal (MvPolynomial σ k) := Ideal.torsionOf (MvPolynomial σ k) M y
  have hx : ∀ p, MvPolynomial.X p - MvPolynomial.C (c p) ∈ J.radical := fun p => by
    obtain ⟨n, hn⟩ := hy p
    exact ⟨n, (Ideal.mem_torsionOf_iff _ _).2 hn⟩
  have hspan : Ideal.span (Set.range fun p => MvPolynomial.X p - MvPolynomial.C (c p)) ≤ J.radical :=
    Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact hx p)
  obtain ⟨K, hK⟩ := hspan (sub_mem_span c τ)
  let q := Ideal.Quotient.mk J
  have hn : IsNilpotent (q (τ - MvPolynomial.C (MvPolynomial.aeval c τ))) :=
    ⟨K, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hK⟩
  have hu : IsUnit (q (MvPolynomial.C (MvPolynomial.aeval c τ))) :=
    ((IsUnit.mk0 _ hτ).map MvPolynomial.C).map q
  have h := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rw [← map_add, add_sub_cancel] at h
  obtain ⟨w, hw⟩ := h.exists_left_inv
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hm : r * τ - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, map_one, sub_self]
  have e := (Ideal.mem_torsionOf_iff _ _).1 hm
  rw [sub_smul, one_smul, sub_eq_zero, mul_smul] at e
  refine ⟨r, ?_⟩
  rw [smul_smul, mul_comm, mul_smul]
  exact e
end ArtinGaloisProofs.GeneralisedEigenspaceInverse
