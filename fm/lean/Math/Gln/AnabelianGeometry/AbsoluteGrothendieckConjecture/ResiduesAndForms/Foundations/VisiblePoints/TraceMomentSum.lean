import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.TraceSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FormCoefficient

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

open scoped Classical in
theorem r3l_sum (k0 : Type) [Field k0] (Ω : Type) [Field Ω] [Algebra k0 Ω] {n : ℕ}
    {Y : Type} [Fintype Y] (v : Y → Fin n → Ω) {N : ℕ} (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k0 (v y) (v (yr r))) (F : Y → Ω) :
    ∑ r, ∑ y' ∈ Finset.univ.filter (fun y' => sameVanishingIdeal k0 (v (yr r)) (v y')), F y' =
      ∑ y, F y := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨r0, hr0, hu⟩ := hyr y
  rw [Finset.sum_eq_single r0]
  · have hs : sameVanishingIdeal k0 (v (yr r0)) (v y) := fun P => (hr0 P).symm
    rw [if_pos hs]
  · intro r _ hr
    have hs : ¬ sameVanishingIdeal k0 (v (yr r)) (v y) := fun hs => hr (hu r (fun P => (hs P).symm))
    rw [if_neg hs]
  · intro h; exact absurd (Finset.mem_univ r0) h

def rationalFunctionAtGenerators (k0 : Type) [Field k0] {Ω : Type} [Field Ω] [Algebra k0 Ω] {n : ℕ}
    (v : Fin n → Ω) (A B : MvPolynomial (Fin n) k0) : IntermediateField.adjoin k0 (Set.range v) :=
  aeval (fun j => (⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ :
      IntermediateField.adjoin k0 (Set.range v))) A /
    aeval (fun j => (⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ :
      IntermediateField.adjoin k0 (Set.range v))) B

theorem rationalFunctionAtGenerators_map (k0 : Type) [Field k0] {Ω : Type} [Field Ω] [Algebra k0 Ω] {n : ℕ}
    (v v' : Fin n → Ω) (A B : MvPolynomial (Fin n) k0)
    (σ : IntermediateField.adjoin k0 (Set.range v) →ₐ[k0] Ω)
    (hσ : ∀ j, σ ⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ = v' j) :
    σ (rationalFunctionAtGenerators k0 v A B) = aeval v' A / aeval v' B := by
  unfold rationalFunctionAtGenerators
  rw [map_div₀, ← AlgHom.comp_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [hσ]

open scoped Classical in
theorem r3l_comp {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y]
    {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω]
    (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1)) (c : K →+* k0)
    (hc : ∀ c0, algebraMap k0 Ω (c c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (th : Fin (d + 1) → k0)
    (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l))
    (htr : Transcendental k0 (algebraMap HH Ω (extensionVar K d HH a))) (y : Y)
    [Algebra (RatFunc k0)
      (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))]
    [IsScalarTower k0 (RatFunc k0)
      (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))]
    [FiniteDimensional (RatFunc k0)
      (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))]
    (hX : (algebraMap (RatFunc k0)
      (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))) RatFunc.X : Ω) =
        algebraMap HH Ω (extensionVar K d HH a))
    (σ : Y → (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) →ₐ[k0] Ω))
    (hσ : ∀ y', sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j))
        (fun j => algebraMap HH Ω (u y' j)) →
      ∀ j, σ y' ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ =
        algebraMap HH Ω (u y' j))
    (w : Fin (d + 1) → K)
    (g : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))
    (hg : ∀ (y' : Y)
      (σ' : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) →ₐ[k0] Ω),
        (∀ j, σ' ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ =
          algebraMap HH Ω (u y' j)) →
        σ' g = algebraMap HH Ω (M y' * (∑ j, extensionConstHom K d HH (w j) * u y' j) * u y' a))
    (A B : MvPolynomial (Fin (d + 1)) k0) :
    ((algebraMap (RatFunc k0)
      (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))
        (Algebra.trace (RatFunc k0) _
          (rationalFunctionAtGenerators k0 (fun j => algebraMap HH Ω (u y j)) A B * g)) : Ω)) =
      ∑ y' ∈ Finset.univ.filter (fun y' => sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j))
        (fun j => algebraMap HH Ω (u y' j))),
        aeval (fun j => algebraMap HH Ω (u y' j)) A / aeval (fun j => algebraMap HH Ω (u y' j)) B *
          algebraMap HH Ω (M y' * (∑ j, extensionConstHom K d HH (w j) * u y' j) * u y' a) := by
  rw [traceEqSumVisiblePoints_thm hK h Ω k0 a c hc th hth htr y hX σ hσ]
  refine Finset.sum_congr rfl fun y' hy' => ?_
  have hs := (Finset.mem_filter.mp hy').2
  rw [map_mul, rationalFunctionAtGenerators_map k0 _ _ A B (σ y') (hσ y' hs), hg y' (σ y') (hσ y' hs)]

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
