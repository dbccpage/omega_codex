import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic

noncomputable section

namespace PadicSections
namespace G

open B K

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem place_push_algEquiv_mul₂ (σ τ : F' ≃ₐ[F] F') (W : HPlace k F') :
    HPlace.push (ConstantPreservingAut₄ (σ * τ)) W = HPlace.push (ConstantPreservingAut₄ σ) (HPlace.push (ConstantPreservingAut₄ τ) W) := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₄, ValuationSubring.mem_comap]
  rfl

theorem place_push_algEquiv_pow (τ : F' ≃ₐ[F] F') (j : ℕ) (W : HPlace k F') :
    HPlace.push (ConstantPreservingAut₄ (τ ^ j)) W = (HPlace.push (ConstantPreservingAut₄ τ))^[j] W := by
  induction j generalizing W with
  | zero =>
    apply Subtype.ext
    ext x
    simp [HPlace.push, ConstantPreservingAut₄, ValuationSubring.mem_comap]
    rfl
  | succ j ih =>
    rw [pow_succ, place_push_algEquiv_mul₂, ih, Function.iterate_succ_apply]

theorem divisor_push_single (s : ConstantPreservingAut₃ k F') (W : HPlace k F') (n : ℤ) :
    HDiv.push s (Finsupp.single W n) = Finsupp.single (HPlace.push s W) n := by
  simp [HDiv.push, Finsupp.mapDomain_single]

theorem exists_push_sub_eq_single_iterate_sub (τ : F' ≃ₐ[F] F') (W : HPlace k F') (j : ℕ) :
    ∃ M : HDiv k F', HDiv.push (ConstantPreservingAut₄ τ) M - M =
      Finsupp.single ((HPlace.push (ConstantPreservingAut₄ τ))^[j] W) 1 - Finsupp.single W 1 := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + Finsupp.single ((HPlace.push (ConstantPreservingAut₄ τ))^[j] W) 1, ?_⟩
    rw [map_add, divisor_push_single, Function.iterate_succ_apply']
    calc _ = (HDiv.push (ConstantPreservingAut₄ τ) M - M) +
          (Finsupp.single (HPlace.push (ConstantPreservingAut₄ τ) ((HPlace.push (ConstantPreservingAut₄ τ))^[j] W)) 1 -
            Finsupp.single ((HPlace.push (ConstantPreservingAut₄ τ))^[j] W) 1) := by abel
      _ = _ := by rw [hM]; abel

end G
end PadicSections

namespace PadicSections
namespace G

open B K

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem exists_iterate_push_eq_of_res_eq (c : UnramifiedGaloisCover.UnramifiedGaloisCover₂ k F F') (τ : F' ≃ₐ[F] F')
    (hτ : ∀ σ, σ ∈ Subgroup.zpowers τ) (P Q : HPlace k F') (h : c.res P = c.res Q) :
    ∃ j : ℕ, P = (HPlace.push (ConstantPreservingAut₄ τ))^[j] Q := by
  have := c.hfin
  obtain ⟨W, -, exists_place_above₆⟩ := c.exists_place_above₆ (c.res Q)
  obtain ⟨a, ha⟩ := (exists_place_above₆ P).1 h
  obtain ⟨b, hb⟩ := (exists_place_above₆ Q).1 rfl
  have hm : a * b⁻¹ ∈ Submonoid.powers τ := (mem_powers_iff_mem_zpowers).2 (hτ _)
  obtain ⟨j, hj⟩ := hm
  have hj' : τ ^ j = a * b⁻¹ := hj
  refine ⟨j, ?_⟩
  rw [← place_push_algEquiv_pow, hj', hb, ← place_push_algEquiv_mul₂, inv_mul_cancel_right]
  exact ha

open Classical in
theorem exists_neg_of_push_eq_zero (c : UnramifiedGaloisCover.UnramifiedGaloisCover₂ k F F') (E : HDiv k F') (hE : c.push E = 0)
    (P : HPlace k F') (hP : 0 < E P) : ∃ Q, c.res Q = c.res P ∧ E Q < 0 := by
  by_contra hno
  push Not at hno
  have key : c.push E (c.res P) =
      ∑ Q ∈ E.support.filter (fun Q => c.res Q = c.res P), E Q := by
    simp [UnramifiedGaloisCover.UnramifiedGaloisCover₂.push, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply,
      Finset.sum_filter]
    rfl
  have hpos : 0 < ∑ Q ∈ E.support.filter (fun Q => c.res Q = c.res P), E Q :=
    Finset.sum_pos' (fun Q hQ => hno Q (Finset.mem_filter.1 hQ).2)
      ⟨P, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hP.ne', rfl⟩, hP⟩
  rw [hE, Finsupp.zero_apply] at key
  linarith

end G
end PadicSections
