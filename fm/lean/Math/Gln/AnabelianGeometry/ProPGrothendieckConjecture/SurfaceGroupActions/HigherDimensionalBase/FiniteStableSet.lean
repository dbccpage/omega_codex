import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.RingAction

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω}

theorem algEquiv_fixes_adjoin_coordinates (s : Ω ≃ₐ[k] Ω) (h : ∀ i, s (t i) = t i) (c : Algebra.adjoin k (Set.range t)) : s c = c := by
  have : Set.EqOn (s : Ω →ₐ[k] Ω) (AlgHom.id k Ω) (Algebra.adjoin k (Set.range t)) :=
    AlgHom.eqOn_adjoin_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact this c.2

theorem exists_finset_stable_coordinateClosureAction (β : CoordinateIntegralClosure k t) : ∃ O : Finset (CoordinateIntegralClosure k t), β ∈ O ∧
    ∀ (s : Ω ≃ₐ[k] Ω) (h : ∀ i, s (t i) = t i), ∀ a ∈ O, coordinateClosureAction s h a ∈ O := by
  obtain ⟨p, hp, hβ⟩ : IsIntegral (Algebra.adjoin k (Set.range t)) β.1 := β.2
  have fin : (Subtype.val ⁻¹' (p.rootSet Ω) : Set (CoordinateIntegralClosure k t)).Finite :=
    (p.rootSet_finite Ω).preimage Subtype.val_injective.injOn
  refine ⟨fin.toFinset, ?_, fun s h a ha => ?_⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Polynomial.mem_rootSet]
    exact ⟨hp.ne_zero, hβ⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Polynomial.mem_rootSet] at ha ⊢
    refine ⟨ha.1, ?_⟩
    let s' : Ω →ₐ[Algebra.adjoin k (Set.range t)] Ω := { (s : Ω →+* Ω) with commutes' := algEquiv_fixes_adjoin_coordinates s h }
    have := Polynomial.aeval_algHom_apply s' a.1 p
    rw [ha.2, map_zero] at this
    exact this

theorem exists_stabiliser_separating_elements (β : CoordinateIntegralClosure k t) : ∃ (n : ℕ) (e b : Fin n → CoordinateIntegralClosure k t), ∑ l, e l * b l ≠ 0 ∧
    {y | ∃ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) ∧ s β = y}.Finite ∧
    ∀ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) → (s β = β → ∀ l, s (e l) = e l) ∧ (s β ≠ β → ∑ l, (e l).1 * s (b l) = 0) := by
  obtain ⟨O, hβ, hO⟩ := exists_finset_stable_coordinateClosureAction β
  let g : Polynomial (CoordinateIntegralClosure k t) := ∏ a ∈ O.erase β, (Polynomial.X - Polynomial.C a)
  have ev : ∀ x, ∑ l : Fin (g.natDegree + 1), g.coeff l * x ^ (l : ℕ) = ∏ a ∈ O.erase β, (x - a) := fun x => by
    rw [Fin.sum_univ_eq_sum_range (fun l => g.coeff l * x ^ l), ← Polynomial.eval_eq_sum_range]
    simp [g, Polynomial.eval_prod]
  refine ⟨g.natDegree + 1, fun l => g.coeff l, fun l => β ^ (l : ℕ), ?_, ?_, fun s h => ⟨fun hs l => ?_, fun hs => ?_⟩⟩
  · rw [ev, Finset.prod_ne_zero_iff]
    exact fun a ha => sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm
  · refine (O.finite_toSet.image Subtype.val).subset ?_
    rintro _ ⟨s, h, rfl⟩
    exact ⟨coordinateClosureAction s h β, hO s h β hβ, rfl⟩
  · have hb : coordinateClosureAction s h β = β := Subtype.ext hs
    have hg : g.map (coordinateClosureAction s h : CoordinateIntegralClosure k t →+* CoordinateIntegralClosure k t) = g := by
      simp only [g, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hm : ∀ a ∈ O.erase β, coordinateClosureAction s h a ∈ O.erase β := fun a ha =>
        Finset.mem_erase.2 ⟨fun e => Finset.ne_of_mem_erase ha ((coordinateClosureAction s h).injective (e.trans hb.symm)),
          hO s h a (Finset.mem_of_mem_erase ha)⟩
      refine Finset.prod_nbij (coordinateClosureAction s h) hm (coordinateClosureAction s h).injective.injOn ?_ (fun _ _ => rfl)
      exact Finset.surjOn_of_injOn_of_card_le _ hm (coordinateClosureAction s h).injective.injOn le_rfl
    have := congrArg (fun q => (Polynomial.coeff q l).1) hg
    simp only [Polynomial.coeff_map] at this
    exact this
  · have := ev (coordinateClosureAction s h β)
    rw [Finset.prod_eq_zero (i := coordinateClosureAction s h β) (Finset.mem_erase.2 ⟨fun e => hs (congrArg Subtype.val e), hO s h β hβ⟩) (sub_self _)] at this
    have := congrArg (CoordinateIntegralClosure k t).val this
    simpa [coe_coordinateClosureAction] using this

theorem exists_stabiliser_separating_elements_of_denominator (ht : AlgebraicIndependent k t) (z : Ω) (hz : ∃ f : MvPolynomial (Fin d) k, f ≠ 0 ∧ MvPolynomial.aeval t f * z ∈ CoordinateIntegralClosure k t) :
    ∃ (n : ℕ) (e b : Fin n → CoordinateIntegralClosure k t), ∑ l, e l * b l ≠ 0 ∧
    {y | ∃ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) ∧ s z = y}.Finite ∧
    ∀ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) → (s z = z → ∀ l, s (e l) = e l) ∧ (s z ≠ z → ∑ l, (e l).1 * s (b l) = 0) := by
  obtain ⟨f, hf, hz⟩ := hz
  have c0 : MvPolynomial.aeval t f ≠ 0 := fun e => hf (ht (by simpa using e))
  have fx : ∀ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) → s (MvPolynomial.aeval t f * z) = MvPolynomial.aeval t f * s z := fun s h => by
    rw [map_mul]
    congr 1
    exact algEquiv_fixes_adjoin_coordinates s h ⟨_, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨f, rfl⟩⟩
  obtain ⟨n, e, b, h1, h2, h3⟩ := exists_stabiliser_separating_elements (⟨_, hz⟩ : CoordinateIntegralClosure k t)
  refine ⟨n, e, b, h1, ?_, fun s h => ⟨fun hs => (h3 s h).1 ?_, fun hs => (h3 s h).2 ?_⟩⟩
  · refine (h2.preimage (mul_right_injective₀ c0).injOn).subset ?_
    rintro _ ⟨s, h, rfl⟩
    exact ⟨s, h, fx s h⟩
  · show s _ = _ * z
    rw [fx s h, hs]
  · show s _ ≠ _ * z
    rw [fx s h]
    exact fun e => hs (mul_left_cancel₀ c0 e)

theorem cosetSeparatingElements_of_rationalPointProperties : RationalPointProperties → CosetSeparatingElements := by
  intro H k _ _ _ _ d Ω _ _ _ t ht S
  have H5 := (H k d Ω t ht).2.2.2.2.1
  choose n e b h1 h2 h3 using fun z => exists_stabiliser_separating_elements_of_denominator ht.1 z (H5 z)
  let G := {s : Ω ≃ₐ[k] Ω | ∀ i, s (t i) = t i}
  let φ : (Ω ≃ₐ[k] Ω) → S → Ω := fun s z => s z
  have fin : (φ '' G).Finite := (Set.Finite.pi' fun z : S => h2 z).subset (by
    rintro _ ⟨s, h, rfl⟩ z
    exact ⟨s, h, rfl⟩)
  obtain ⟨T, hT, hf, hφ⟩ := Set.Finite.exists_subset_finite_image_eq fin subset_rfl
  refine ⟨∀ z : S, Fin (n z), inferInstance, fun l => ∏ z : S, e z (l z), fun l => ∏ z : S, b z (l z), hf.toFinset, ?_,
    fun s hs => hT (hf.mem_toFinset.1 hs), fun s h => ⟨fun hs l => ?_, fun ⟨z, hz, hs⟩ => ?_, ?_⟩⟩
  · simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (z : S) (j : Fin (n z)) => e z j * b z j), Finset.prod_ne_zero_iff]
    exact fun z _ => h1 z
  · simp only [SubmonoidClass.coe_finsetProd, map_prod]
    exact Finset.prod_congr rfl fun z _ => (h3 z s h).1 (hs z z.2) _
  · simp only [SubmonoidClass.coe_finsetProd, map_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (z : S) (j : Fin (n z)) => (e z j).1 * s (b z j))]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨z, hz⟩) ((h3 z s h).2 hs)
  · obtain ⟨s', hs', e'⟩ : φ s ∈ φ '' T := hφ ▸ ⟨s, h, rfl⟩
    exact ⟨s', hf.mem_toFinset.2 hs', fun z hz => (congrFun e' ⟨z, hz⟩).symm⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
