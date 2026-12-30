import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.OrderOfVanishing
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.ReferenceChoice
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ShiftedLocalZetaOrder
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory UnitaryLift UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
variable (ψ 𝔉) in
def DvS (y : ZZ 𝔉) (b0 t0 : ℝ) (p : ℂ → ℂ) (fA fB : ℂ → LocalEvenUnitary n v → FnL n v) : Prop :=
  ∀ 𝒲 ℓ, OrderBoundHypotheses ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
    analyticOrderAt p t0 ≤ analyticOrderAt R t0
theorem exists_localData_bad_place_shifted (t0 : ℝ) (ht0 : 0 ≤ t0) (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉)
    {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False False 1 1 p gen (DvS ψ 𝔉 y b0 t0 p) := by
  obtain ⟨p, lp, p0, G, hG, hsp, H⟩ := loc58S t0 ht0 n1 hI hJ hA hRat hy hy0 lN lK nK
  refine ⟨p, ↑G, lp, p0, hG, hsp, fun h => h.elim, fun g hg a => ?_⟩
  obtain ⟨fA, fB, h1, h2, h3, h5, h6⟩ := H g hg a
  exact ⟨fA, fB, h6, h1, h2, h3, fun h => h.elim, fun h => h.elim, fun 𝒲 ℓ c hF _ W hW => by
    obtain ⟨R, lR, hR⟩ := h5 𝒲 ℓ c hF W hW; exact ⟨R, lR, hR, fun h => h.elim⟩⟩
theorem exists_localData_of_cross_mul_eq_shifted (t0 : ℝ) (hsp : Split v) (hu : IsUnramifiedFamily 𝔉) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉)
    {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0) {KN KD KN' KD' : ZZ 𝔉 → ℂ} (lK : Laurent (residueCardAbove v) KD)
    (nK : NonzeroOnDiagonalLines KD) (lN' : Laurent (residueCardAbove v) KN') (lK' : Laurent (residueCardAbove v) KD') (nK' : NonzeroOnDiagonalLines KD')
    (hK : KD' (fun j => y j + (t0 : ℂ)) ≠ 0) (rel : ∀ z, KN z * KD' z = KN' z * KD z) :
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False True 1 1 p gen (DvS ψ 𝔉 y b0 t0 p) := by
  obtain ⟨p, lp, p0, G, hG, hsp', H⟩ := exists_local_sections_shifted t0 hsp hu hI hJ hA hRat hy lN' lK' nK' hK
  refine ⟨p, ↑G, lp, p0, hG, hsp', fun h => h.elim, fun g hg a => ?_⟩
  obtain ⟨fA, fB, h1, h2, h3, h4, h5, h6⟩ := H g hg a
  exact ⟨fA, fB, h6, h1, h2, h3, fun _ => h4, fun h => h.elim, fun 𝒲 ℓ c hF _ W hW => by
    obtain ⟨R, lR, hR⟩ := h5 𝒲 ℓ c (functionalEquationHypothesis_congr lN' lK lK' nK rel hF) W hW; exact ⟨R, lR, hR, fun h => h.elim⟩⟩
theorem lp_splitUnramifiedCandidates (t0 : ℝ) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (ho : UnitaryLift.Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hsp : Split v)
    (hC : CasselmanShalikaFamilies ψ 𝔉) (hMs : SphericalIntertwiningFactor ψ 𝔉) {χ0 : ZZ 𝔉} (h0 : IsSat 𝔉 χ0)
    (hne : ∀ w i j, yV 𝔉 χ0 (fun j => y j + (t0 : ℂ)) w i * yV 𝔉 χ0 (fun j => y j + (t0 : ℂ)) (cO w) j ≠ 1)
    {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN) (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) {Q : Prop}
    (hrel : Q → ∀ χ, IsSat 𝔉 χ → (∀ j, ‖χ j‖ = 1) → ∀ mn md, IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md → ∀ z,
      KN z * (md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) = mn z * invAsaiLValueAtOne (yV 𝔉 χ z) * KD z) :
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧
      IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False True 1 1 p gen fun fA fB => Q → DvS ψ 𝔉 y b0 t0 p fA fB := by
  by_cases hQ : Q
  · obtain ⟨χ, mn, md, hχ, hn, hM, hmn, hmd⟩ := v2_data ho hu hsp hC hMs h0 hne
    have lI : Laurent (residueCardAbove v) fun z => invAsaiLValueAtOne (yV 𝔉 χ z) := SphericalSections.laurent_iAs (SphericalSections.lyV χ)
    obtain ⟨p, gen, lp, p0, hL⟩ := exists_localData_of_cross_mul_eq_shifted (KN := KN) (KD := KD) (KN' := fun z => invAsaiLValueAtOne (yV 𝔉 χ z)) (KD' := md) t0 hsp hu hI hJ hA
      hRat hy lK nK lI hM.2.1 hM.2.2.2.1 hmd fun z => laurent_mul_left_cancel₂ (q1 v) hM.1 hM.2.2.1 (lN.mul hM.2.1) (lI.mul lK) (fun z => by
        have := hrel hQ χ hχ hn mn md hM z
        linear_combination this + KN z * md z * hmn z) z
    exact ⟨p, gen, lp, p0, hL.mono fun _ _ h _ => h⟩
  · obtain ⟨p, lp, p0, gen, hL⟩ := loc_bad hI hJ hA hRat hy lN lK nK
    exact ⟨p, gen, lp, p0, (hL True).mono fun _ _ _ h => (hQ h).elim⟩
end UnitaryWhittaker.ShiftedLocalZetaOrder
