import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.DiscRestrictions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.SimpleExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IndexBound

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.KummerTowerAverages AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def fixingSubgroupOfPair {g : ℕ} (G : GaussField₂ p g) (x0 x1 : G.CC) : Subgroup G.De where
  carrier := {σ | σ.1 x0 = x0 ∧ σ.1 x1 = x1}
  mul_mem' := by
    intro σ τ hσ hτ
    exact ⟨by change σ.1 (τ.1 x0) = x0; rw [hτ.1, hσ.1], by change σ.1 (τ.1 x1) = x1; rw [hτ.2, hσ.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    intro σ hσ
    refine ⟨?_, ?_⟩
    · change σ.1.symm x0 = x0
      rw [RingEquiv.symm_apply_eq, hσ.1]
    · change σ.1.symm x1 = x1
      rw [RingEquiv.symm_apply_eq, hσ.2]

theorem exists_finiteExtension_derivations_extend (hFld : EtaBoundByIndex p) (hHy : EtaExistsUnique p) {g : ℕ} (G : GaussField₂ p g) {L : Subfield G.CC} {x0 : G.CC}
    {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin g → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D)
    (x1 : G.CC) (hx1 : isAlgebraicOverSubfield G.FF x1) :
    ∃ (L1 : Subfield G.CC) (D1 : Fin g → G.CC → G.CC), L ≤ L1 ∧ x1 ∈ L1 ∧ (∀ k, isSubfieldDerivation₂ L1 G.C' (D1 k)) ∧
      (∃ M : ℝ, ∀ k, ∀ a ∈ L1, ‖D1 k a‖ ≤ M * ‖a‖) ∧ (∀ k, ∀ a ∈ L, D1 k a = D k a) ∧
      ∀ c : G.CC, (∀ σ : isometricAutFixing L1, σ.1 c = c) → c ∈ L1 := by
  have hx0 : isAlgebraicOverSubfield G.FF x0 := ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩
  have hEv : G.HoldsOnOpenGaussSubgroup (· ∈ fixingSubgroupOfPair G x0 x1) := by
    classical
    refine ⟨{x0, x1}, fun s hs => ?_, fun σ hσ => ⟨hσ x0 (by simp), hσ x1 (by simp)⟩⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hx0
    · rw [Finset.mem_singleton.1 hs]
      exact hx1
  obtain ⟨-, L1, x', F', hL1, -, hfix⟩ := hFld.1 g G _ hEv
  obtain ⟨D1, hD1⟩ := ((hHy g 0 G).2.2 L1 x' F' hL1).1
  change Fin g → G.CC → G.CC at D1
  obtain ⟨hb, -, hde, hcl⟩ := logDerivationsBoundedCommuting_thm p G.CC (G.ext hL1) D1 hD1
  have hFF1 : G.FF ≤ L1 := FF_le_of_genOver₂ G hL1
  have hfixL1 : ∀ c : G.CC, (∀ σ : isometricAutFixing L1, σ.1 c = c) → c ∈ L1 := by
    intro c hc
    exact AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent.mem_of_fixed_by_isometric_aut (p := p) L1 hcl G.norm_p (dense_K (G.ext hL1) L1 hFF1) c
      fun σ h1 h2 => hc ⟨σ, h1, h2⟩
  have hW : ∀ σ : isometricAutFixing L1, σ.1 x0 = x0 ∧ σ.1 x1 = x1 := by
    intro σ
    let σ' : G.De := ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hFF1 ha)⟩
    exact (hfix σ').1 fun a ha => σ.2.2 a ha
  have hx0L1 : x0 ∈ L1 := hfixL1 x0 fun σ => (hW σ).1
  have hLL1 : L ≤ L1 := by
    rw [hL.2.2.2.2]
    exact Subfield.closure_le.2 (Set.union_subset hFF1 (Set.singleton_subset_iff.2 hx0L1))
  refine ⟨L1, D1, hLL1, hfixL1 x1 fun σ => (hW σ).2, fun k => isSubfieldDerivation_of_isLogDerivations G hL1 hD1 k, ?_, ?_, hfixL1⟩
  · refine ⟨‖(G.ext hL1).de‖⁻¹ ^ 3, fun k a ha => ?_⟩
    have h1 := hb k a ha
    rw [norm_mul, norm_pow] at h1
    have hpos : 0 < ‖(G.ext hL1).de‖ ^ 3 := pow_pos (norm_pos_iff.2 hde) 3
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
    exact h1
  · intro k a ha
    have hc := AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound.et_chain (G.ext hL) (G.ext hL1) (RingHom.id G.CC) (fun _ => rfl) (fun c hc => hc)
      (fun b hb => hLL1 hb) hD hD1 k a ha
    simp only [RingHom.id_apply] at hc
    rw [hc]
    have ht : ∀ j, D j a * (D1 k (G.θ j) / G.θ j) = if k = j then D k a else 0 := by
      intro j
      have hy : D1 k (G.θ j) = if k = j then G.θ j else 0 := (hD1 k).2.2.2.2.1 j
      have hθ : G.θ j ≠ 0 := gaussVariable_ne_zero (G.ext hL) j
      rw [hy]
      split_ifs with hkj
      · subst hkj
        rw [div_self hθ, mul_one]
      · rw [zero_div, mul_zero]
    show ∑ j : Fin g, D j a * (D1 k (G.θ j) / G.θ j) = D k a
    rw [Finset.sum_congr rfl fun j _ => ht j]
    simp

end
end AbsoluteGrothendieck.TransportRankOne.Der
