import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries

theorem derivation_kills_solution {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L] (d : Derivation k F F) (x : F)
    (t : F →ₐ[k] F⟦X⟧) {g n m : ℕ} (ψ : Option (Fin g) → F →ₐ[k] L) (v : Fin (m + 1) → F) (l : Fin (m + 1) → L)
    (hd : ∀ a r, d (coeff r (t a)) = (r + 1) * coeff (r + 1) (t a))
    (T' : IntermediateField k L) (hψ : ∀ i a, ψ i a ∈ T') (hl : ∀ a, l a ∈ T')
    (hH : ∀ (φ : F →ₐ[k] T') (δ : Derivation k T' T') a, δ (φ a) = φ (d a) * δ (φ x))
    (l0 : l 0 = 1) (e0 : CoefficientAlongGraph t (ψ none) l v 0 = 0) (e1 : ∀ i, ∀ r < n, CoefficientAlongGraph t (ψ (some i)) l v r = 0)
    (rig : ∀ (μ : Fin (m + 1) → L) (ν : Fin g → L), μ 0 = 0 → CoefficientAlongGraph t (ψ none) μ v 0 = 0 →
      (∀ i, ∀ r < n, CoefficientAlongGraph t (ψ (some i)) μ v r + ν i * (r + 1) * CoefficientAlongGraph t (ψ (some i)) l v (r + 1) = 0) → μ = 0 ∧ ν = 0)
    (δ : Derivation k T' T') (hδ : ∀ a, δ ⟨ψ none a, hψ none a⟩ = 0) :
    (∀ a, δ ⟨l a, hl a⟩ = 0) ∧ ∀ i a, δ ⟨ψ i a, hψ i a⟩ = 0 := by
  let φ : Option (Fin g) → F →ₐ[k] T' := fun i => (ψ i).codRestrict T'.toSubalgebra (hψ i)
  have key : ∀ i r, (((δ (∑ a, (⟨l a, hl a⟩ : T') * φ i (coeff r (t (v a))))) : T') : L)
      = CoefficientAlongGraph t (ψ i) (fun a => ((δ ⟨l a, hl a⟩ : T') : L)) v r
        + ((δ (φ i x) : T') : L) * (r + 1) * CoefficientAlongGraph t (ψ i) l v (r + 1) := by
    intro i r
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [CoefficientAlongGraph]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, hH, hd, map_mul, map_add, map_natCast, map_one]
    simp only [smul_eq_mul, IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_one,
      SubringClass.coe_natCast]
    show l a * (((r : L) + 1) * ψ i (coeff (r + 1) (t (v a))) * ((δ (φ i x) : T') : L))
      + ψ i (coeff r (t (v a))) * ((δ ⟨l a, hl a⟩ : T') : L) = _
    ring
  have zero : ∀ i r, CoefficientAlongGraph t (ψ i) l v r = 0 → (∑ a, (⟨l a, hl a⟩ : T') * φ i (coeff r (t (v a)))) = 0 := by
    intro i r h
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h
  have h1 := rig (fun a => ((δ ⟨l a, hl a⟩ : T') : L)) (fun i => ((δ (φ (some i) x) : T') : L))
    (by
      have : (⟨l 0, hl 0⟩ : T') = 1 := Subtype.ext l0
      show ((δ ⟨l 0, hl 0⟩ : T') : L) = 0
      rw [this, Derivation.map_one_eq_zero]
      rfl)
    (by
      have h2 := key none 0
      rw [zero none 0 e0, map_zero] at h2
      have h3 : δ (φ none x) = 0 := hδ x
      rw [h3] at h2
      simpa using h2.symm)
    (fun i r hr => by
      have h2 := key (some i) r
      rw [zero (some i) r (e1 i r hr), map_zero] at h2
      exact h2.symm)
  refine ⟨fun a => Subtype.ext (congrFun h1.1 a), fun i a => ?_⟩
  cases i with
  | none => exact hδ a
  | some i =>
    have h2 : δ (φ (some i) x) = 0 := Subtype.ext (congrFun h1.2 i)
    have h3 := hH (φ (some i)) δ a
    rw [h2, mul_zero] at h3
    exact h3
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
