import Gln.Functoriality.AdmissibleClasses.ExactLifts.BaseChangeStatement
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleClasses.E.MonomialBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N (wS CharacterSystemRestriction)
variable {k E : Fld} [NumberField k] [NumberField E]
theorem W_eq (h : k ≤ E) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hD : Dec Q ⊓ Gal k ≤ Gal E) :
    (PolarisedDeformation.pt E Q hQ).W = (PolarisedDeformation.pt k Q hQ).W := by
  have s := (LocalCoefficients.wlf.weil.sub (PolarisedDeformation.pt k Q hQ) (PolarisedDeformation.pt E Q hQ) ⟨h, rfl⟩).1
  rw [s]
  refine le_antisymm inf_le_left fun g hg => ⟨hg, ?_⟩
  exact hD ((LocalCoefficients.wlf.weil.le (PolarisedDeformation.pt k Q hQ)).2 hg)
theorem irreducibleCharacter_descends_of_decomposition_le (h : k ≤ E) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hD : Dec Q ⊓ Gal k ≤ Gal E) {n : ℕ} {θ : G → ℂ}
    (i : IrC (PolarisedDeformation.pt E Q hQ) n θ) : IrC (PolarisedDeformation.pt k Q hQ) n θ := by
  have hW := W_eq h hQ hD
  obtain ⟨σ, sm, ir, e⟩ := i
  let φ : (PolarisedDeformation.pt k Q hQ).W ≃* (PolarisedDeformation.pt E Q hQ).W := MulEquiv.subgroupCongr hW.symm
  refine ⟨σ.comp φ.toMonoidHom, ?_, ⟨ir.1, fun V hV => ir.2 V fun g v hv => ?_⟩, ?_⟩
  · obtain ⟨N, fN, hN⟩ := sm
    refine ⟨N, fN, fun g hg hgN => hN (φ g) ⟨hg.1, ?_⟩ hgN⟩
    exact hD ((LocalCoefficients.wlf.weil.le (PolarisedDeformation.pt k Q hQ)).2 g.2)
  · have := hV (φ.symm g) v hv
    simpa using this
  · rw [← e]
    funext g
    unfold WeilDeligneTheory.ch subgroupExtendByZero₃
    by_cases hg : g ∈ (PolarisedDeformation.pt k Q hQ).W
    · have hg' : g ∈ (PolarisedDeformation.pt E Q hQ).W := hW ▸ hg
      rw [dif_pos hg, dif_pos hg']
      rfl
    · have hg' : g ∉ (PolarisedDeformation.pt E Q hQ).W := hW ▸ hg
      rw [dif_neg hg, dif_neg hg']
theorem supp_W {x : Pt} {n : ℕ} {θ : G → ℂ} (i : IC x n θ) {g : G} (hg : g ∉ x.W) : θ g = 0 :=
  (isWeilCharacter_iff.1 i).not_mem hg
theorem up (I : AutomorphicTensorProduct.In) (h : k ≤ E) (bc : BCw h) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hD : Dec Q ⊓ Gal k ≤ Gal E)
    {p : SupportCharacterPair (PolarisedDeformation.pt k Q hQ)} (hp : Sp (Fam k Q hQ) p) :
    ∃ a b : SupportCharacterPair (PolarisedDeformation.pt E Q hQ), Sp (Fam E Q hQ) a ∧ Sp (Fam E Q hQ) b ∧ a.2 = p.2 + b.2 := by
  have hW := W_eq h hQ hD
  have P0 := LocalLanglandsCorrespondence.M.pg I k Q hQ
  induction hp with
  | base p hp =>
    obtain ⟨T, F, R, rfl⟩ := hp
    obtain ⟨T', uT', W⟩ := bc T R.1
    obtain ⟨F', eF⟩ := LocalLanglandsCorrespondence.tg.res_F LocalLanglandsCorrespondence.M.mr h F
    have R' := LocalLanglandsCorrespondence.realises_restrict_of_weakBaseChange h W uT' R eF
    refine ⟨(sP T' Q hQ, RR F' Q), 0, .base _ ⟨T', F', R', rfl⟩, .zero, ?_⟩
    show RR F' Q = RR F Q + 0
    rw [add_zero, eF Q hQ]
    have ic := (iso.ok_of_sp LocalLanglandsCorrespondence.galA P0 (Sp.base _ ⟨T, F, R, rfl⟩ : Sp (Fam k Q hQ) (sP T Q hQ, RR F Q))).2
    funext g
    by_cases hg : g ∈ (PolarisedDeformation.pt E Q hQ).W
    · simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
    · simp only [restrictConjCharacter, subgroupExtendByZero₃, dif_neg hg]
      exact (supp_W ic (hW ▸ hg)).symm
  | zero => exact ⟨0, 0, .zero, .zero, by simp⟩
  | add p q _ _ ih1 ih2 =>
    obtain ⟨a₁, b₁, s₁, t₁, e₁⟩ := ih1
    obtain ⟨a₂, b₂, s₂, t₂, e₂⟩ := ih2
    refine ⟨a₁ + a₂, b₁ + b₂, .add _ _ s₁ s₂, .add _ _ t₁ t₂, ?_⟩
    simp only [Prod.snd_add, e₁, e₂]
    ring
  | tw p μ c hp ih =>
    obtain ⟨a, b, s, t, e⟩ := ih
    have le : (PolarisedDeformation.pt k Q hQ).IsLocalExtension (PolarisedDeformation.pt E Q hQ) := ⟨h, rfl⟩
    have cμ : Continuous (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP (PolarisedDeformation.pt k Q hQ) (PolarisedDeformation.pt E Q hQ) h)) := c.comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP le)
    refine ⟨twP _ a, twP _ b, .tw _ _ cμ s, .tw _ _ cμ t, ?_⟩
    have ic := (iso.ok_of_sp LocalLanglandsCorrespondence.galA P0 hp).2
    have R := ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt k Q hQ) 0 0 0 0).2.2.2.2.2.2.2 (PolarisedDeformation.pt E Q hQ) le).2.1 μ h
    simp only [twP, e, add_mul]
    congr 1
    funext g
    by_cases hg : g ∈ (PolarisedDeformation.pt E Q hQ).W
    · have := congrFun R g
      simp only [restrictConjCharacter, subgroupExtendByZero₃, dif_pos hg] at this
      simp only [Pi.mul_apply, ← this]
      simp
    · simp only [Pi.mul_apply, supp_W ic (hW ▸ hg), zero_mul]
  | canc p q _ _ ok ih1 ih2 =>
    obtain ⟨a₁, b₁, s₁, t₁, e₁⟩ := ih1
    obtain ⟨a₂, b₂, s₂, t₂, e₂⟩ := ih2
    refine ⟨a₁ + b₂, a₂ + b₁, .add _ _ s₁ t₂, .add _ _ s₂ t₁, ?_⟩
    simp only [Prod.snd_add] at e₁ ⊢
    rw [e₁, e₂]
    ring
theorem span_up (I : AutomorphicTensorProduct.In) (h : k ≤ E) (bc : BCw h) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hD : Dec Q ⊓ Gal k ≤ Gal E)
    (hS : Span (Fam k Q hQ)) : Span (Fam E Q hQ) := by
  intro n θ i
  obtain ⟨p, q, sp, sq, e⟩ := hS n θ (irreducibleCharacter_descends_of_decomposition_le h hQ hD i)
  obtain ⟨a, b, sa, sb, ea⟩ := up I h bc hQ hD sp
  obtain ⟨c, d, sc, sd, ec⟩ := up I h bc hQ hD sq
  refine ⟨a + d, c + b, .add _ _ sa sd, .add _ _ sc sb, ?_⟩
  simp only [Prod.snd_add]
  rw [ea, ec, e]
  ring
end AdmissibleClasses.E.MonomialBaseChange
