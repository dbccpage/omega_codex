import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve MoretBaillyTheory.WeierstrassNormalFormTorsion
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.TorsionBasisGaloisMatrices

lemma nat_smul_iff {P : Ideal Zb} {n : ℕ} (g : G) (h : (n : Zb) ∈ g • P) : (n : Zb) ∈ P := by
  have := EllipticTateModule.BigImagePersistence.nat_smul h g⁻¹
  rwa [inv_smul_smul] at this

lemma exists_prime_orbit_representatives {F : Fld} (hF : FiniteDimensional ℚ F) (S : Finset (Ideal Zb)) {l : ℕ} (hl : l.Prime) :
    ∃ S' : Finset (Ideal Zb), (∀ P ∈ S', P ∈ S ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) ∧
      (∀ P ∈ S', ∀ P' ∈ S', Same F P P' → P = P') ∧ (∀ P ∈ S, ∃ g ∈ Gal F, ∃ P' ∈ S', P = g • P') ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ g ∈ Gal F, ∃ P' ∈ S', P = g • P') ∧
      ∃ P ∈ S', (l : Zb) ∈ P := by
  obtain ⟨T, t1, -, t3⟩ := AutomorphyLiftingStatement.reps hF (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l} (by
    rintro P ⟨hP, h⟩
    exact ⟨hP, fun o => o l (Finset.mem_singleton_self _) hl h⟩)
  obtain ⟨S', h1, h2, h3⟩ := MoretBaillyTheory.WeierstrassNormalFormTorsion.reps F (S ∪ T)
  have hl' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ g ∈ Gal F, ∃ P' ∈ S', P = g • P' := by
    intro P hP hlP
    obtain ⟨P₀, hP₀, s, hs, e⟩ := t3 P ⟨hP, hlP⟩
    obtain ⟨g, hg, P', hP', rfl⟩ := h3 P₀ (Finset.mem_union_right _ hP₀)
    exact ⟨s * g, (Gal F).mul_mem hs hg, P', hP', by rw [e, smul_smul]⟩
  refine ⟨S', fun P hP => ?_, h2, fun P hP => h3 P (Finset.mem_union_left _ hP), hl', ?_⟩
  · rcases Finset.mem_union.1 (h1 hP) with h | h
    · exact .inl h
    · exact .inr (t1 P h)
  · obtain ⟨P₀, hP₀, hlP⟩ := AutomorphyLiftingStatement.exists_over hl
    obtain ⟨g, -, P', hP', rfl⟩ := hl' P₀ hP₀ hlP
    exact ⟨P', hP', nat_smul_iff g hlP⟩

lemma basis_rep (torsionBasisReduction_of : T.TorsionBasisReduction) {l : ℕ} [Fact l.Prime] {F : Fld} {W : WeierstrassCurve Qb} (hW : IsEllipticCurveOver F W)
    (hadd : ∀ g ∈ Gal F, ∀ P Q, act W g (P + Q) = act W g P + act W g Q) {e : ℕ → Fin 2 → Pt W}
    {ρ : Rep 2 ℤ_[l]} (hT : Tate F W e ρ) (hρ : IsHom (Gal F) ρ) {β : (Fin 2 → ZMod l) →+ Pt W}
    (hβ : IsTorsionBasis₂ W l β) : ∃ R : Rep 2 (ZMod l), IsHom (Gal F) R ∧ (∀ g, (R g).val.det = (md ρ g).val.det) ∧
      ∀ g ∈ Gal F, Eqv W β 1 g (R g).val := by
  obtain ⟨β₀, hβ₀, hβ₀E⟩ := tate_basis hT hadd
  obtain ⟨Y, hY⟩ := ((torsionBasisReduction_of.1 Qb W l Fact.out hW.ne).2.2 β₀ hβ₀).1 β hβ
  refine ⟨fun g => Y⁻¹ * md ρ g * Y, fun a ha b hb => ?_, fun g => ?_, fun g hg m => ?_⟩
  · have : md ρ (a * b) = md ρ a * md ρ b := by simp [md, hρ a ha b hb]
    simp only [this]; group
  · have h := congrArg Units.val (map_mul Matrix.GeneralLinearGroup.det (Y⁻¹ * md ρ g) Y)
    have h2 := congrArg Units.val (map_mul Matrix.GeneralLinearGroup.det Y⁻¹ (md ρ g))
    have h3 := congrArg Units.val (map_mul Matrix.GeneralLinearGroup.det Y⁻¹ Y)
    simp only [Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply, inv_mul_cancel, Units.val_one,
      Matrix.det_one] at h h2 h3
    show (Y⁻¹.val * (md ρ g).val * Y.val).det = _
    rw [h, h2]
    linear_combination (md ρ g).val.det * h3.symm
  · have h3 := hβ₀E g hg (Y.val *ᵥ m)
    rw [Matrix.one_mulVec, Matrix.one_mulVec] at h3
    rw [Matrix.one_mulVec, Matrix.one_mulVec, hY, hY, ← h3]
    congr 1
    rw [Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mulVec_mulVec]

lemma conj_equiv_at_complexConjugation {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) {F : Fld} {W : WeierstrassCurve Qb}
    {β : (Fin 2 → ZMod l) →+ Pt W} {R r : Rep 2 (ZMod l)} (hR : IsHom (Gal F) R) (hr : IsHom (Gal F) r)
    (hRd : ∀ g ∈ Gal F, (R g).val.det = um l (ez l g)) (hrd : ∀ g ∈ Gal F, (r g).val.det = um l (ez l g))
    {c : G} (hcF : c ∈ Gal F) (hc : IsComplexConjugation₄ c) (hE : Eqv W β 1 c (R c).val) : SEq W β {c} r := by
  have hA : (R c).val * (R c).val = 1 := by
    rw [← Units.val_mul, ← hR c hcF c hcF, cc_sq hc, hom_one hR, Units.val_one]
  have hB : (r c).val * (r c).val = 1 := by
    rw [← Units.val_mul, ← hr c hcF c hcF, cc_sq hc, hom_one hr, Units.val_one]
  have hu := congrArg Units.val (um_ez_eq_neg_one_of_cc l hc)
  have hA' : (R c).val.det = -1 := by rw [hRd c hcF]; exact hu
  have hB' : (r c).val.det = -1 := by rw [hrd c hcF]; exact hu
  obtain ⟨g, hg, hAg⟩ := inv_conj hl hA hA' hB hB'
  refine ⟨g, hg, fun σ hσ => ?_⟩
  rw [Set.mem_singleton_iff] at hσ
  subst hσ
  exact eqv_conj hE hAg

end MoretBaillyTheory.TorsionBasisGaloisMatrices
