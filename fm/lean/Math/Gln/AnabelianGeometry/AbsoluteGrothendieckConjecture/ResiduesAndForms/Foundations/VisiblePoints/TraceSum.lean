import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.EmbeddingVisiblePoint

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem trace_eq_sum_over_visible_points {k0 Ω : Type} [Field k0] [CharZero k0] [Field Ω] [IsAlgClosed Ω] [Algebra k0 Ω]
    {n : ℕ} (v : Fin n → Ω)
    [Algebra (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v))]
    [IsScalarTower k0 (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v))]
    [FiniteDimensional (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v))]
    (t : Ω)
    (hX : (algebraMap (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v)) RatFunc.X : Ω) = t)
    {Y : Type} (w : Y → Fin n → Ω) (hw : Function.Injective w) (S : Finset Y)
    (emb : ∀ τ : IntermediateField.adjoin k0 (Set.range v) →ₐ[k0] Ω,
      τ (algebraMap (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v)) RatFunc.X) = t →
      ∃ y', ∀ j, τ ⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ = w y' j)
    (memS : ∀ (τ : IntermediateField.adjoin k0 (Set.range v) →ₐ[k0] Ω) (y' : Y),
      (∀ j, τ ⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ = w y' j) → y' ∈ S)
    (σ : Y → (IntermediateField.adjoin k0 (Set.range v) →ₐ[k0] Ω))
    (hσ : ∀ y' ∈ S, ∀ j, σ y' ⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ = w y' j)
    (hfix : ∀ y' ∈ S,
      σ y' (algebraMap (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v)) RatFunc.X) = t)
    (g : IntermediateField.adjoin k0 (Set.range v)) :
    ((algebraMap (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v))
        (Algebra.trace (RatFunc k0) _ g) : Ω)) = ∑ y' ∈ S, σ y' g := by
  classical
  let F := IntermediateField.adjoin k0 (Set.range v)
  let _ : Algebra (RatFunc k0) Ω :=
    ((IntermediateField.val F : F →ₐ[k0] Ω).toRingHom.comp (algebraMap (RatFunc k0) F)).toAlgebra
  have hRΩ : ∀ r : RatFunc k0, algebraMap (RatFunc k0) Ω r = (algebraMap (RatFunc k0) F r : Ω) :=
    fun _ => rfl
  have : IsScalarTower k0 (RatFunc k0) Ω := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hRΩ, ← IsScalarTower.algebraMap_apply]
    rfl
  have hcomm : ∀ τ : F →ₐ[k0] Ω, τ (algebraMap (RatFunc k0) F RatFunc.X) = t →
      ∀ r : RatFunc k0, τ (algebraMap (RatFunc k0) F r) = algebraMap (RatFunc k0) Ω r := by
    intro τ hτ r
    have e : (τ : F →+* Ω).comp (algebraMap (RatFunc k0) F) = algebraMap (RatFunc k0) Ω := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k0))
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
          ← IsScalarTower.algebraMap_apply, AlgHom.coe_toRingHom, AlgHom.commutes]
      · show τ (algebraMap (RatFunc k0) F (algebraMap (Polynomial k0) (RatFunc k0) Polynomial.X)) =
          algebraMap (RatFunc k0) Ω (algebraMap (Polynomial k0) (RatFunc k0) Polynomial.X)
        rw [RatFunc.algebraMap_X, hRΩ, hτ]
        exact hX.symm
    exact congrArg (fun f : RatFunc k0 →+* Ω => f r) e
  let lift : ∀ τ : F →ₐ[k0] Ω, τ (algebraMap (RatFunc k0) F RatFunc.X) = t → (F →ₐ[RatFunc k0] Ω) :=
    fun τ hτ => { τ.toRingHom with commutes' := hcomm τ hτ }
  have key : ∀ τ : F →ₐ[RatFunc k0] Ω, ∃ y', ∀ j,
      τ ⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ = w y' j := fun τ =>
    emb (τ.restrictScalars k0) (by rw [AlgHom.restrictScalars_apply, τ.commutes, hRΩ]; exact hX)
  choose yτ hyτ using key
  have hF : (algebraMap (RatFunc k0) Ω (Algebra.trace (RatFunc k0) F g)) =
      ∑ τ : F →ₐ[RatFunc k0] Ω, τ g := trace_eq_sum_embeddings (E := Ω)
  rw [← hRΩ]
  refine hF.trans (Finset.sum_bij (fun τ _ => yτ τ) ?_ ?_ ?_ ?_)
  · intro τ _
    exact memS (τ.restrictScalars k0) (yτ τ) (hyτ τ)
  · intro τ1 _ τ2 _ he
    apply AlgHom.restrictScalars_injective k0
    apply IntermediateField.adjoin_algHom_ext k0
    rintro _ ⟨j, rfl⟩
    simp only [AlgHom.restrictScalars_apply]
    rw [hyτ, hyτ, he]
  · intro y' hy'
    refine ⟨lift (σ y') (hfix y' hy'), Finset.mem_univ _, ?_⟩
    apply hw
    funext j
    rw [← hyτ]
    exact hσ y' hy' j
  · intro τ _
    have e : τ.restrictScalars k0 = σ (yτ τ) := by
      apply IntermediateField.adjoin_algHom_ext k0
      rintro _ ⟨j, rfl⟩
      rw [AlgHom.restrictScalars_apply, hyτ, hσ _ (memS (τ.restrictScalars k0) (yτ τ) (hyτ τ))]
    rw [← e, AlgHom.restrictScalars_apply]

theorem theta_eq_neg_sum_div_coord {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ} {HH : Type}
    [Field HH] [Algebra (GaussCompletion K d) HH] {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type}
    [Fintype Y] {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ]
    {x : Γ → Fin (d + 1) → K} (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω]
    [Algebra HH Ω] (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1))
    (th : Fin (d + 1) → k0)
    (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l)) (z : Y) :
    algebraMap HH Ω (extensionVar K d HH a) =
      -(∑ l ∈ Finset.univ.erase a, algebraMap k0 Ω (th l) * algebraMap HH Ω (u z l)) /
        algebraMap HH Ω (u z a) := by
  have hua : algebraMap HH Ω (u z a) ≠ 0 := (map_ne_zero _).mpr (h.2.2.2.1 z a)
  have hθ := congrArg (algebraMap HH Ω) (h.2.2.2.2.2.2.2.2.2.2 z)
  rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hθ
  rw [eq_div_iff hua]
  have e : ∑ l ∈ Finset.univ.erase a, algebraMap k0 Ω (th l) * algebraMap HH Ω (u z l) =
      ∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l * u z l) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hth l (Finset.ne_of_mem_erase hl), map_mul]
  rw [e]
  rw [map_mul] at hθ
  linear_combination hθ

open scoped Classical in
theorem traceEqSumVisiblePoints_thm {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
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
    (g : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))) :
    ((algebraMap (RatFunc k0)
      (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))
        (Algebra.trace (RatFunc k0) _ g) : Ω)) =
      ∑ y' ∈ Finset.univ.filter (fun y' => sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j))
        (fun j => algebraMap HH Ω (u y' j))), σ y' g := by

  classical
  have hk0 : CharZero k0 := charZero_of_injective_ringHom c.injective
  let F := IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))
  let vF : Fin (d + 1) → F := fun j =>
    ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩
  refine trace_eq_sum_over_visible_points (fun j => algebraMap HH Ω (u y j)) (algebraMap HH Ω (extensionVar K d HH a)) hX
    (fun y' j => algebraMap HH Ω (u y' j)) ?_ _ ?_ ?_ σ ?_ ?_ g
  · intro y1 y2 he
    apply h.2.1
    funext j
    exact (algebraMap HH Ω).injective (congrFun he j)
  · intro τ hτ
    refine t2a_emb hK h Ω k0 a c hc th hth y τ fun z hz => ?_
    have hz' : z = algebraMap (RatFunc k0) F RatFunc.X := Subtype.ext (hz.trans hX.symm)
    rw [hz', hτ]
  · intro τ y' hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro P
    have e1 : eval₂ (algebraMap k0 Ω) (fun j => algebraMap HH Ω (u y j)) P =
        (F.val : F →+* Ω) (eval₂ (algebraMap k0 F) vF P) := by
      rw [map_mvPolynomial_eval_comp, AlgHom.comp_algebraMap]
      rfl
    have e2 : eval₂ (algebraMap k0 Ω) (fun j => algebraMap HH Ω (u y' j)) P =
        (τ : F →+* Ω) (eval₂ (algebraMap k0 F) vF P) := by
      rw [map_mvPolynomial_eval_comp, AlgHom.comp_algebraMap]
      congr 1
      funext j
      exact (hτ j).symm
    rw [e1, e2, map_eq_zero_iff _ (RingHom.injective _), map_eq_zero_iff _ (RingHom.injective _)]
  · intro y' hy' j
    exact hσ y' (by simpa using hy') j
  · intro y' hy'
    have hs : sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j))
        (fun j => algebraMap HH Ω (u y' j)) := by simpa using hy'
    have hXF : algebraMap (RatFunc k0) F RatFunc.X =
        -(∑ l ∈ Finset.univ.erase a, algebraMap k0 F (th l) * vF l) / vF a := by
      apply Subtype.ext
      rw [hX, theta_eq_neg_sum_div_coord h Ω k0 a th hth y]
      simp [vF]
    rw [hXF, map_div₀, map_neg, map_sum, theta_eq_neg_sum_div_coord h Ω k0 a th hth y']
    simp only [map_mul]
    rw [show σ y' (vF a) = algebraMap HH Ω (u y' a) from hσ y' hs a]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show σ y' (vF l) = algebraMap HH Ω (u y' l) from hσ y' hs l, AlgHom.commutes]

theorem traceEqSumVisiblePoints_check : traceEqSumVisiblePoints = type_of% @traceEqSumVisiblePoints_thm := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
