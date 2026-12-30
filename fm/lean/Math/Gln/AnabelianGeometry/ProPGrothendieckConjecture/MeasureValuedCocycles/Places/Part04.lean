import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
open scoped Pointwise

private theorem is_abs {A B H : Type} [CommRing A] [CommRing B] [Algebra A B] [Group H] [MulSemiringAction H B] [SMulCommClass H A B]
    [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H] [TopologicalSpace B] [DiscreteTopology B]
    [ContinuousSMul H B] [Algebra.IsInvariant A B H] (Q : Ideal B) [Q.IsPrime] (e : B ≃+* B)
    (he : ∀ a, e (algebraMap A B a) - algebraMap A B a ∈ Q) : ∃ h : H, ∀ x, e (h • x) - x ∈ Q := by
  obtain ⟨h₁, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := H) Q (Q.comap e) (by
    ext a
    simp only [Ideal.under, Ideal.mem_comap]
    exact ⟨fun h => by simpa using add_mem (he a) h, fun h => by simpa using sub_mem h (he a)⟩)
  let e' : B ≃+* B := (MulSemiringAction.toRingEquiv H B h₁).trans e
  have h1 : ∀ x, e' x ∈ Q ↔ x ∈ Q := fun x => by
    change h₁ • x ∈ Q.comap e ↔ _
    rw [hh, Ideal.smul_mem_pointwise_smul_iff]
  have h2 : Q = Q.map (e' : B →+* B) := by
    ext x
    obtain ⟨y, rfl⟩ := e'.surjective x
    rw [h1]
    exact (Ideal.apply_mem_of_equiv_iff (f := e')).symm
  let σ : (B ⧸ Q) ≃ₐ[A ⧸ Q.under A] (B ⧸ Q) := AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv Q Q e' h2) (by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk Q (e (h₁ • algebraMap A B a)) = Ideal.Quotient.mk Q (algebraMap A B a)
    rw [smul_algebraMap, Ideal.Quotient.eq]
    exact he a)
  obtain ⟨h₂, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) (Q.under A) Q σ
  refine ⟨h₁ * (h₂ : H)⁻¹, fun x => ?_⟩
  have := DFunLike.congr_fun hs (Ideal.Quotient.mk Q ((h₂ : H)⁻¹ • x))
  change Ideal.Quotient.mk Q ((h₂ : H) • (h₂ : H)⁻¹ • x) = Ideal.Quotient.mk Q (e (h₁ • (h₂ : H)⁻¹ • x)) at this
  rw [smul_inv_smul] at this
  rw [mul_smul, ← Ideal.Quotient.eq, this]

theorem thIS : FiniteSubextensionProperty := by
  intro K Ω _ _ _ _ _ L _ _ w hw
  haveI : IsGalois K Ω := ⟨⟩
  have key : ∀ (g : Ω ≃ₐ[K] Ω) (a : 𝓞 L), algebraMap (𝓞 L) (𝓞 Ω) (AlgEquiv.restrictNormalHom L g • a) = g • algebraMap (𝓞 L) (𝓞 Ω) a := by
    intro g a
    apply RingOfIntegers.ext
    exact AlgEquiv.restrictNormal_commutes g L (a : L)
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩ a
    change algebraMap (𝓞 L) (𝓞 Ω) (_ - a) ∈ w
    rw [map_sub, key]
    exact hg _
  · intro σ hσ
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) (F := K) Ω σ
    letI : TopologicalSpace (𝓞 Ω) := ⊥
    haveI : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
    haveI : SMulCommClass (Ω ≃ₐ[L] Ω) (𝓞 L) (𝓞 Ω) := ⟨fun h a x => by
      apply RingOfIntegers.ext
      change h (algebraMap L Ω a * x) = algebraMap L Ω a * h x
      rw [map_mul, h.commutes]⟩
    haveI : ContinuousSMul (Ω ≃ₐ[L] Ω) (𝓞 Ω) := by
      rw [continuousSMul_iff_stabilizer_isOpen]
      intro x
      convert stabilizer_isOpen_of_isIntegral (K := L) (x : Ω) using 2
      ext h
      simp only [MulAction.mem_stabilizer_iff]
      exact ⟨fun H => congrArg (fun y : 𝓞 Ω => (y : Ω)) H, fun H => RingOfIntegers.ext H⟩
    haveI : Algebra.IsInvariant (𝓞 L) (𝓞 Ω) (Ω ≃ₐ[L] Ω) := ⟨fun x hx => by
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (x : Ω)).2 fun h => congrArg (fun y : 𝓞 Ω => (y : Ω)) (hx h)
      have : IsIntegral ℤ y := by
        rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap L Ω).injective, hy]
        exact x.isIntegral_coe
      exact ⟨⟨y, this⟩, RingOfIntegers.ext hy⟩⟩
    obtain ⟨h, hh⟩ := is_abs (A := 𝓞 L) (H := Ω ≃ₐ[L] Ω) w (MulSemiringAction.toRingEquiv _ (𝓞 Ω) g) (fun a => by
      have := hσ a
      change algebraMap (𝓞 L) (𝓞 Ω) (_ - a) ∈ w at this
      rw [map_sub, key] at this
      exact this)
    refine ⟨g * h.restrictScalars K, fun x => hh x, ?_⟩
    rw [map_mul]
    convert mul_one _
    ext a
    exact (AlgEquiv.restrictNormal_commutes (h.restrictScalars K) L a).trans (h.commutes a)
end ProPGrothendieck.MeasureValuedCocycles
