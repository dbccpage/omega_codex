import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.CoordinateExample

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K]

def tripodPoints (K : Type) [NontriviallyNormedField K] : Fin 3 → Fin (1 + 1) → K :=
  fun c j => if c = 0 then (if j = 0 then 1 else 0) else if c = 1 then (if j = 0 then 0 else 1)
    else -1

theorem tripodPoints_ne (c : Fin 3) : tripodPoints K c ≠ 0 := by
  intro h
  fin_cases c
  · have := congrFun h 0; simp [tripodPoints] at this
  · have := congrFun h 1; simp [tripodPoints] at this
  · have := congrFun h 0; simp [tripodPoints] at this

theorem tripodPoints_ℓ_ne (c : Fin 3) :
    (∑ l, gaussCompletionConst K 1 (tripodPoints K c l) * gaussCompletionVar K 1 l) ≠ 0 := by
  fin_cases c
  · exact g_lin_ne (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ 0
      (by simp [tripodPoints])
  · exact g_lin_ne (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ 1
      (by simp [tripodPoints])
  · exact g_lin_ne (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ 0
      (by simp [tripodPoints])

def tripodSecondMomentSum (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (j k : Fin (1 + 1)) :
    GaussCompletion K 1 :=
  ∑ c, gaussCompletionConst K 1 (tripodPoints K c j * tripodPoints K c k) /
    ∑ l, gaussCompletionConst K 1 (tripodPoints K c l) * gaussCompletionVar K 1 l

theorem tripodSecondMomentSum_expl (j k : Fin (1 + 1)) : tripodSecondMomentSum K j k =
    gaussCompletionConst K 1 (tripodPoints K 0 j * tripodPoints K 0 k) / gaussCompletionVar K 1 0 +
    gaussCompletionConst K 1 (tripodPoints K 1 j * tripodPoints K 1 k) / gaussCompletionVar K 1 1 +
    gaussCompletionConst K 1 (tripodPoints K 2 j * tripodPoints K 2 k) / (-gaussCompletionVar K 1 0 - gaussCompletionVar K 1 1) := by
  rw [tripodSecondMomentSum, Fin.sum_univ_three]
  simp only [tripodPoints]
  simp
  ring

theorem tripodSecondMomentSum_eq (j k : Fin (1 + 1)) :
    tripodSecondMomentSum K 0 0 * threePointHyperplaneVector K j * threePointHyperplaneVector K k = tripodSecondMomentSum K j k := by
  have h0 := gaussCompletionVar_ne_zero (K := K) 0
  have h1 := gaussCompletionVar_ne_zero (K := K) 1
  have h2 := tripodPoints_ℓ_ne (K := K) 2
  simp only [tripodPoints] at h2
  simp at h2
  have h2' : -gaussCompletionVar K 1 0 - gaussCompletionVar K 1 1 ≠ 0 := by
    intro h; apply h2; linear_combination h
  rw [tripodSecondMomentSum_expl, tripodSecondMomentSum_expl]
  fin_cases j <;> fin_cases k <;>
    simp [threePointHyperplaneVector, tripodPoints] <;> field_simp <;> ring

theorem tripodSecondMomentSum_ne : tripodSecondMomentSum K 0 0 ≠ 0 := by
  have h0 := gaussCompletionVar_ne_zero (K := K) 0
  have h1 := gaussCompletionVar_ne_zero (K := K) 1
  have h2 := tripodPoints_ℓ_ne (K := K) 2
  simp only [tripodPoints] at h2
  simp at h2
  have h2' : -gaussCompletionVar K 1 0 - gaussCompletionVar K 1 1 ≠ 0 := by
    intro h; apply h2; linear_combination h
  have e : tripodSecondMomentSum K 0 0 * (gaussCompletionVar K 1 0 * (-gaussCompletionVar K 1 0 - gaussCompletionVar K 1 1)) =
      -gaussCompletionVar K 1 1 := by
    rw [tripodSecondMomentSum_expl]
    simp [tripodPoints]
    field_simp
    ring
  intro hm
  rw [hm, zero_mul] at e
  exact h1 (neg_eq_zero.mp e.symm)

theorem tripodSecondMomentSum_closed (j k l : Fin (1 + 1)) :
    gaussCompletionPderiv K 1 l (tripodSecondMomentSum K j k) = gaussCompletionPderiv K 1 k (tripodSecondMomentSum K j l) := by
  rw [← partialDerivationBase_apply, ← partialDerivationBase_apply, tripodSecondMomentSum, tripodSecondMomentSum,
    deriv_moment_sum_eq_neg (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ tripodPoints_ℓ_ne,
    deriv_moment_sum_eq_neg (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ tripodPoints_ℓ_ne]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show tripodPoints K c l * tripodPoints K c j * tripodPoints K c k =
    tripodPoints K c k * tripodPoints K c j * tripodPoints K c l by ring]

theorem exists_rawFormCoeffData_coord_eq_zero (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH]
    [IsGalois (GaussCompletion K 1) HH] :
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (m : Unit → K)
      (E : Unit → Fin (1 + 1) → Fin (1 + 1) → HH) (yv : Unit → Fin (1 + 1) → HH) (ρ : Unit → HH)
      (x : Fin 3 → Fin (1 + 1) → K),
      rawFormCoeffData K 1 HH D' m E yv ρ x ∧ (∃ j k, E () j k ≠ 0) ∧ ∃ c j, x c j = 0 := by
  choose D' hD' using fun j => partialsExtendToGalois_var (K := K) (d := 1) HH j
  refine ⟨D', fun _ => 1, fun _ j k => algebraMap _ HH (tripodSecondMomentSum K j k),
    fun _ j => algebraMap _ HH (threePointHyperplaneVector K j), fun _ => algebraMap _ HH (tripodSecondMomentSum K 0 0),
    tripodPoints K, ⟨hD', ?_, ?_, tripodPoints_ne, ?_⟩, ⟨0, 0, (map_ne_zero _).mpr tripodSecondMomentSum_ne⟩,
    ⟨0, 1, by simp [tripodPoints]⟩⟩
  · intro _
    refine Or.inr ⟨(map_ne_zero _).mpr tripodSecondMomentSum_ne, ?_, ?_, wt_θv HH, ?_, ?_⟩
    · intro j k
      rw [← map_mul, ← map_mul, tripodSecondMomentSum_eq]
    · intro h
      have := congrFun h 0
      simp only [Pi.zero_apply] at this
      exact (map_ne_zero _).mpr (threePointHyperplaneVector_ne (K := K) 0) this
    · intro j k l
      rw [hD', hD', tripodSecondMomentSum_closed]
    · intro j k l n _
      exact wt_prop_div HH D' hD' j k l n
  · intro σ
    exact ⟨Equiv.refl _, fun _ => ⟨rfl, fun j k => σ.commutes _⟩⟩
  · intro j k
    rw [Fintype.sum_unique, map_one, one_mul]
    rfl

theorem rawFormCoeffDataExample_check : rawFormCoeffDataExample = type_of% @exists_rawFormCoeffData_coord_eq_zero := rfl

theorem curve_uniqueness_example (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH]
    [IsGalois (GaussCompletion K 1) HH] :
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (u : Unit → Fin (1 + 1) → HH) (M : Unit → HH)
      (x : Fin 3 → Fin (1 + 1) → K), isHyperplaneMomentData K 1 HH D' u M x ∧
      (∀ p ∈ ({⊥} : Finset (Ideal (MvPolynomial (Fin (1 + 1)) K))),
        p.IsPrime ∧ isHomogeneousMvIdeal p ∧ ringKrullDim (MvPolynomial (Fin (1 + 1)) K ⧸ p) = 2) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra HH Ω] (Q : Fin (1 + 1) → Ω), Q ≠ 0 →
        ∑ j, algebraMap HH Ω (extensionVar K 1 HH j) * Q j = 0 →
        ((∃ p ∈ ({⊥} : Finset (Ideal (MvPolynomial (Fin (1 + 1)) K))),
            ∀ P ∈ p, eval₂ ((algebraMap HH Ω).comp (extensionConstHom K 1 HH)) Q P = 0) ↔
          ∃ (y : Unit) (c : Ω), ∀ j, Q j = c * algebraMap HH Ω (u y j)) := by
  choose D' hD' using fun j => partialsExtendToGalois_var (K := K) (d := 1) HH j
  refine ⟨D', fun _ j => algebraMap _ HH (threePointHyperplaneVector K j), fun _ => algebraMap _ HH (threePointMomentSum K 0 0),
    threeExamplePoints K, ⟨hD', fun _ _ _ => Subsingleton.elim _ _, ?_, ?_, ?_, ?_, ?_, ?_, threeExamplePoints_ne, ?_,
    wt_θv HH |> fun h _ => h⟩, ?_, ?_⟩
  · intro _
    show algebraMap _ HH (1 : GaussCompletion K 1) = 1
    exact map_one _
  · intro _ j
    exact (map_ne_zero _).mpr (threePointHyperplaneVector_ne j)
  · intro _
    exact (map_ne_zero _).mpr threePointMomentSum_ne_zero
  · intro σ
    exact ⟨Equiv.refl _, fun _ => ⟨fun j => σ.commutes _, σ.commutes _⟩⟩
  · intro _ i k
    rw [← map_mul, ← map_mul, hD', hD', threePointMomentSum_mul_vector_closed]
  · intro _ i j k
    rw [hD', hD', ← map_mul, ← map_mul, pderiv_threePointHyperplaneVector_mul_symm]
  · intro j k
    rw [Fintype.sum_unique, ← map_mul, ← map_mul, threePointMomentSum_eq]
    rfl
  · intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    refine ⟨Ideal.isPrime_bot, ?_, ?_⟩
    · intro P hP m
      rw [Ideal.mem_bot] at hP ⊢
      rw [hP, map_zero]
    · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
        MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp
  · intro Ω _ _ Q _ hQ
    have ht1 : algebraMap HH Ω (extensionVar K 1 HH 1) ≠ 0 := by
      simp only [extensionVar]
      exact (map_ne_zero _).mpr ((map_ne_zero _).mpr (gaussCompletionVar_ne_zero 1))
    refine ⟨fun _ => ⟨(), Q 0, fun j => ?_⟩, fun _ => ⟨⊥, Finset.mem_singleton_self _,
      fun P hP => by rw [Ideal.mem_bot] at hP; rw [hP]; exact eval₂_zero _ _⟩⟩
    rw [Fin.sum_univ_two] at hQ
    fin_cases j
    · show Q 0 = Q 0 * algebraMap HH Ω (algebraMap _ HH (1 : GaussCompletion K 1))
      rw [map_one, map_one, mul_one]
    · show Q 1 = Q 0 * algebraMap HH Ω (algebraMap _ HH (-(gaussCompletionVar K 1 0 / gaussCompletionVar K 1 1)))
      simp only [extensionVar] at hQ ht1
      rw [map_neg, map_neg, map_div₀, map_div₀]
      field_simp
      linear_combination hQ

theorem curveUniquenessExample_check : curveUniquenessExample = type_of% @curve_uniqueness_example := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
