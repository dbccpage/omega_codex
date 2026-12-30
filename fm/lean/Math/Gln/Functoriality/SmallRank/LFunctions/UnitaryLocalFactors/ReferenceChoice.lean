import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.LaurentPolynomialOrder
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.MonomialShift
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
variable (ψ 𝔉) in
def SectionOrderBound (y : ZZ 𝔉) (b0 : ℝ) (p : ℂ → ℂ) (fA fB : ℂ → LocalEvenUnitary n v → FnL n v) : Prop :=
  ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
    analyticOrderAt p 0 ≤ analyticOrderAt R 0
theorem lp_bad (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False False 1 1 p gen (SectionOrderBound ψ 𝔉 y b0 p) := by
  obtain ⟨p, lp, p0, G, hG, hsp, H⟩ := exists_sections_laurent_zetaIdentity n1 hI hJ hA hRat hy hy0 lN lK nK
  refine ⟨p, ↑G, lp, p0, hG, hsp, fun h => h.elim, fun g hg a => ?_⟩
  obtain ⟨fA, fB, h1, h2, h3, h5, h6⟩ := H g hg a
  exact ⟨fA, fB, h6, h1, h2, h3, fun h => h.elim, fun h => h.elim, fun 𝒲 ℓ c hF _ W hW => by
    obtain ⟨R, lR, hR⟩ := h5 𝒲 ℓ c hF W hW; exact ⟨R, lR, hR, fun h => h.elim⟩⟩
theorem functionalEquationHypothesis_congr {KN KD KN' KD' : ZZ 𝔉 → ℂ} (lN' : Laurent (residueCardAbove v) KN') (lK : Laurent (residueCardAbove v) KD)
    (lK' : Laurent (residueCardAbove v) KD') (nK : NonzeroOnDiagonalLines KD) (rel : ∀ z, KN z * KD' z = KN' z * KD z)
    {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ℓ : LTv n v} {c : ℂ} (h : FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c) : FunctionalEquationHypothesis ψ 𝔉 Λ KN' KD' 𝒲 ℓ c := by
  obtain ⟨h1, h2, h3, h4, h5, a, b, hG, hR⟩ := h
  refine ⟨h1, h2, h3, h4, h5, a, b, hG, fun z => ?_⟩
  have la := hG.1
  have lb := hG.2.1
  have lgN : Laurent (residueCardAbove v) (gN 𝔉 ℓ) := (laurent_epsilon_shift 𝔉 ℓ).mul (liL 𝔉 ℓ)
  refine laurent_mul_left_cancel₂ (q1 v) lK (ne_zero_of_nonzeroOnDiagonalLines nK) ((la.mul lgN).mul lK')
    ((Laurent.const c).mul (lN'.mul (lb.mul (lgD 𝔉 ℓ)))) (fun z => ?_) z
  have := hR z
  linear_combination KD' z * this + c * b z * gD 𝔉 ℓ z * rel z
theorem lp_v2 (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD KN' KD' : ZZ 𝔉 → ℂ} (lK : Laurent (residueCardAbove v) KD)
    (nK : NonzeroOnDiagonalLines KD) (lN' : Laurent (residueCardAbove v) KN') (lK' : Laurent (residueCardAbove v) KD') (nK' : NonzeroOnDiagonalLines KD') (hK : KD' y ≠ 0)
    (rel : ∀ z, KN z * KD' z = KN' z * KD z) :
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False True 1 1 p gen (SectionOrderBound ψ 𝔉 y b0 p) := by
  obtain ⟨p, lp, p0, G, hG, hsp, H⟩ := exists_local_section_bounded_support hI hJ hA hRat hy hy0 lN' lK' nK' hK
  refine ⟨p, ↑G, lp, p0, hG, hsp, fun h => h.elim, fun g hg a => ?_⟩
  obtain ⟨fA, fB, h1, h2, h3, h4, h5, h6⟩ := H g hg a
  exact ⟨fA, fB, h6, h1, h2, h3, fun _ => h4, fun h => h.elim, fun 𝒲 ℓ c hF _ W hW => by
    obtain ⟨R, lR, hR⟩ := h5 𝒲 ℓ c (functionalEquationHypothesis_congr lN' lK lK' nK rel hF) W hW; exact ⟨R, lR, hR, fun h => h.elim⟩⟩
theorem sat_eq {χ χ' : ZZ 𝔉} (h : IsSat 𝔉 χ) (h' : IsSat 𝔉 χ') : χ = χ' := by
  funext ⟨w, i⟩
  exact congrFun (LC.sat_unique (h w) (h' w)) i
theorem v2_data (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hsp : Split v) (hC : CasselmanShalikaFamilies ψ 𝔉) (hMs : SphericalIntertwiningFactor ψ 𝔉) {χ0 y : ZZ 𝔉}
    (h0 : IsSat 𝔉 χ0) (hne : ∀ w i j, yV 𝔉 χ0 y w i * yV 𝔉 χ0 y (cO w) j ≠ 1) :
    ∃ χ mn md, IsSat 𝔉 χ ∧ (∀ j, ‖χ j‖ = 1) ∧ IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md ∧ (∀ z, mn z = invAsaiLValueAtOne (yD (yV 𝔉 χ z))) ∧ md y ≠ 0 := by
  obtain ⟨χ, hχ, hn⟩ := ((hC ho).2 hu).1
  obtain rfl := sat_eq h0 hχ
  obtain ⟨mn, md, l1, l2, m0, nd, hs, hX⟩ := hMs ho hu χ0 hχ hn true
  refine ⟨χ0, mn, md, hχ, hn, ⟨l1, l2, m0, nd, hX⟩, fun z => by simpa [yS] using (hs hsp z).1, ?_⟩
  rw [(hs hsp y).2]
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ e => ?_
  simp only [yS, if_true, yD, conjPlaceOver_conjPlaceOver] at e
  rw [← mul_inv, sub_eq_zero, eq_comm, inv_eq_one, mul_comm] at e
  exact hne _ j i e
theorem exists_laurent_ne_zero_locPk (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hsp : Split v)
    (hC : CasselmanShalikaFamilies ψ 𝔉) (hMs : SphericalIntertwiningFactor ψ 𝔉) {χ0 : ZZ 𝔉} (h0 : IsSat 𝔉 χ0)
    (hne : ∀ w i j, yV 𝔉 χ0 y w i * yV 𝔉 χ0 y (cO w) j ≠ 1) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) {Q : Prop}
    (hrel : Q → ∀ χ, IsSat 𝔉 χ → (∀ j, ‖χ j‖ = 1) → ∀ mn md, IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md → ∀ z,
      KN z * (md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) = mn z * invAsaiLValueAtOne (yV 𝔉 χ z) * KD z) :
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧
      IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False True 1 1 p gen fun fA fB => Q → SectionOrderBound ψ 𝔉 y b0 p fA fB := by
  by_cases hQ : Q
  · obtain ⟨χ, mn, md, hχ, hn, hM, hmn, hmd⟩ := v2_data ho hu hsp hC hMs h0 hne
    have lI : Laurent (residueCardAbove v) fun z => invAsaiLValueAtOne (yV 𝔉 χ z) := SphericalSections.laurent_iAs (SphericalSections.lyV χ)
    obtain ⟨p, gen, lp, p0, hL⟩ := lp_v2 (KN := KN) (KD := KD) (KN' := fun z => invAsaiLValueAtOne (yV 𝔉 χ z)) (KD' := md) hI hJ hA hRat hy
      hy0 lK nK lI hM.2.1 hM.2.2.2.1 hmd fun z => laurent_mul_left_cancel₂ (q1 v) hM.1 hM.2.2.1 (lN.mul hM.2.1) (lI.mul lK) (fun z => by
        have := hrel hQ χ hχ hn mn md hM z
        linear_combination this + KN z * md z * hmn z) z
    exact ⟨p, gen, lp, p0, hL.mono fun _ _ h _ => h⟩
  · obtain ⟨p, lp, p0, gen, hL⟩ := loc_bad hI hJ hA hRat hy lN lK nK
    exact ⟨p, gen, lp, p0, (hL True).mono fun _ _ _ h => (hQ h).elim⟩
end UnitaryLift.Pk
