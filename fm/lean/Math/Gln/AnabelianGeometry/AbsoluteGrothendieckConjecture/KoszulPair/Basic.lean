import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements

open Pointwise RingTheory.Sequence

namespace AbsoluteGrothendieck

theorem mem_of_reg {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (r s : R) (h : IsSMulRegular (QuotSMulTop r M) s) (x : M)
    (hx : s • x ∈ r • (⊤ : Submodule R M)) : x ∈ r • (⊤ : Submodule R M) :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ s).mp h x hx

theorem koszul_pair_map_into_proper_ideal : AbsoluteGrothendieck.magnusKoszulPairNotRegular := by
  unfold magnusKoszulPairNotRegular
  intro R T _ _ _ _ f₁ f₂ I d m₁ m₂ hreg hf₁ hI hd hm₁ _ hcomm
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hreg
  obtain ⟨-, h2⟩ := hreg
  have hmem : f₂ • m₁ ∈ f₁ • (⊤ : Submodule R T) := by
    rw [← hcomm]; exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hm : m₁ ∈ f₁ • (⊤ : Submodule R T) := mem_of_reg f₁ f₂ h2 m₁ hmem
  obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  have h1 : f₁ * d u = f₁ * 1 := by rw [mul_one, ← smul_eq_mul, ← map_smul, hm₁]
  have hu : d u = 1 := mul_left_cancel₀ hf₁ h1
  exact hI ((Ideal.eq_top_iff_one I).mpr (hu ▸ hd u))

theorem ring_reg {R : Type} [CommRing R] [IsDomain R] (f₁ f₂ : R) (hf₁ : f₁ ≠ 0)
    (hdiv : ∀ a : R, f₁ ∣ f₂ * a → f₁ ∣ a) : IsWeaklyRegular R [f₁, f₂] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨fun x y h => mul_left_cancel₀ hf₁ h, ?_⟩
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ f₂).mpr ?_
  intro a ha
  obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
  obtain ⟨c, hc⟩ := hdiv a ⟨b, by rw [← smul_eq_mul f₂, ← hb, smul_eq_mul]⟩
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨c, Submodule.mem_top, by rw [hc, smul_eq_mul]⟩

theorem coprimeWeaklyRegularFree_holds : AbsoluteGrothendieck.coprimeWeaklyRegularFree := by
  unfold coprimeWeaklyRegularFree
  intro R T _ _ _ _ _ _ f₁ f₂ hf₁ _ hrel
  have h := (ring_reg f₁ f₂ hf₁
    (fun a ha => hrel.dvd_of_dvd_mul_left ha)).isWeaklyRegular_rTensor (M₂ := T)
  exact (LinearEquiv.isWeaklyRegular_congr (TensorProduct.lid R T) _).mp h

theorem regularSequenceSatisfiable_holds : AbsoluteGrothendieck.regularSequenceSatisfiable := by
  unfold regularSequenceSatisfiable
  refine ⟨MvPolynomial.X 0, MvPolynomial.X 1, ?_⟩
  have hX0 : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) := MvPolynomial.X_prime
  have hndvd : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∣ MvPolynomial.X 1 := by
    rintro ⟨c, hc⟩
    have := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) hc
    simp at this
  refine ⟨ring_reg _ _ hX0.ne_zero
    (fun a ha => (hX0.dvd_or_dvd ha).resolve_left hndvd), ?_⟩
  intro htop
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈
      Ideal.ofList [(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1] •
        (⊤ : Submodule (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) :=
    by rw [← htop]; exact Submodule.mem_top
  have hle : Ideal.ofList [(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1] •
      (⊤ : Submodule (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ≤
        RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
    rw [Submodule.smul_le]
    intro r hr n _
    have hr' : r ∈ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
      refine (Ideal.span_le).mpr ?_ hr
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx
      rcases hx with rfl | rfl <;> simp
    exact Ideal.mul_mem_right n _ hr'
  have := hle h1
  simp at this

end AbsoluteGrothendieck
