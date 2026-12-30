import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.Differentials

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
noncomputable section
open Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {E : IntermediateField ℂ_[p] CC}

theorem isDerivationAlong_aeval_chain_rule {K1 : Type} [Field K1] [Algebra K1 E] (u v : E)
    (hK : ∀ a : K1, hasRelativeDerivative u (algebraMap K1 E a)) (P : K1[X]) :
    ∃ w' : E, ∀ (φ : E →ₐ[ℂ_[p]] CC) (L : Subfield CC) (D : CC → CC), isDerivationAlong φ L D →
      D (φ (aeval v P)) = φ w' * D (φ u) + φ (aeval v (derivative P)) * D (φ v) := by
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨w', hw⟩ := hK a
    refine ⟨w', fun φ L D h => ?_⟩
    simp only [aeval_C, derivative_C, map_zero, zero_mul, add_zero]
    exact hw φ L D h
  | add P Q hP hQ =>
    obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb⟩ := hQ
    refine ⟨a + b, fun φ L D h => ?_⟩
    rw [map_add, map_add, h.2.1 _ (h.1 _) _ (h.1 _), ha φ L D h, hb φ L D h, derivative_add, map_add,
      map_add, map_add]
    ring
  | monomial n a hP =>
    obtain ⟨w, hw⟩ := hP
    refine ⟨v * w, fun φ L D h => ?_⟩
    have e : C a * X ^ (n + 1) = C a * X ^ n * X := by ring
    have e2 : aeval v (C a * X ^ n * X) = aeval v (C a * X ^ n) * v := by rw [map_mul, aeval_X]
    rw [e, e2, map_mul φ, h.2.2.1 (φ (aeval v (C a * X ^ n))) (h.1 _) (φ v) (h.1 v), hw φ L D h]
    simp only [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X]
    ring

theorem imp_aux {K1 : Type} [Field K1] [CharZero K1] [Algebra K1 E] (u v : E)
    (hK : ∀ a : K1, hasRelativeDerivative u (algebraMap K1 E a)) (hvi : IsIntegral K1 v) : ∃ q : E,
    ∀ (φ : E →ₐ[ℂ_[p]] CC) (L : Subfield CC) (D : CC → CC), isDerivationAlong φ L D → D (φ v) = φ q * D (φ u) := by
  have hsep := (minpoly.irreducible hvi).separable
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval K1 v)
  obtain ⟨w, hw⟩ := isDerivationAlong_aeval_chain_rule u v hK (minpoly K1 v)
  refine ⟨-w / aeval v (derivative (minpoly K1 v)), fun φ L D h => ?_⟩
  have e := hw φ L D h
  rw [minpoly.aeval, map_zero, derivationAlong_zero h] at e
  have hne' : φ (aeval v (derivative (minpoly K1 v))) ≠ 0 := (map_ne_zero φ).mpr hne
  rw [map_div₀, map_neg, div_mul_eq_mul_div, eq_div_iff hne']
  linear_combination -e

variable (p) in
theorem implicitDifferentialTrdegOne_holds : ImplicitDifferentialTrdegOne p := by
  intro CC _ _ E hE u v hu
  classical
  have htr : Transcendental ℂ_[p] u := by
    intro halg
    have hint := halg.isIntegral
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℂ_[p] (minpoly.irreducible hint)
    obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one ℂ_[p] u hdeg
    exact hu a (by rw [← ha]; rfl)
  have hind : AlgebraicIndependent ℂ_[p] ![u] := algebraicIndependent_iff_transcendental.mpr htr
  have hb : IsTranscendenceBasis ℂ_[p] ![u] :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [hE]; simp)
  have := hb.isAlgebraic_field
  obtain ⟨S, hS⟩ := exists_intermediateField_hasRelativeDerivative (CC := CC) u
  have huS : hasRelativeDerivative u u := ⟨1, fun φ L D h => by rw [map_one, one_mul]⟩
  have hK1 : IntermediateField.adjoin ℂ_[p] (Set.range ![u]) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact (hS u).mpr huS
  have hK : ∀ a : IntermediateField.adjoin ℂ_[p] (Set.range ![u]),
      hasRelativeDerivative u (algebraMap (IntermediateField.adjoin ℂ_[p] (Set.range ![u])) E a) :=
    fun a => (hS _).mp (hK1 a.2)
  have hvi : IsIntegral (IntermediateField.adjoin ℂ_[p] (Set.range ![u])) v :=
    (Algebra.IsAlgebraic.isAlgebraic v).isIntegral
  have : CharZero (IntermediateField.adjoin ℂ_[p] (Set.range ![u])) :=
    charZero_of_injective_algebraMap (algebraMap ℂ_[p] _).injective
  obtain ⟨q, hq⟩ := imp_aux u v hK hvi
  exact ⟨q, fun φ L D h1 h2 h3 h4 => hq φ L D ⟨h1, h2, h3, h4⟩⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
