import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.TotallyRealComposita
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtension
section
namespace AdmissibleField
theorem checkFields : CheckFields := SolubleGaloisTower.checkFields
theorem checkKernel : CheckKernel := SolubleGaloisTower.checkKernel
theorem checkMore : SolubleConjugationFieldExamples := SolubleGaloisTower.checkMore
end AdmissibleField
end
section
open NumberField RamanujanSelberg SolubleTowers
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
namespace AdmissibleHypotheses

theorem adm_tr (F : Type) [Field F] [NumberField F] (r : IsTotallyReal F) : Admissible F := checkFields.1 F (.inl r)

theorem radical (h : TransfersOverAdmissibleFields) : Radical :=
  fun F _ _ _ N ρ cρ i H => (h F (adm_tr F inferInstance)).2.2.2.2.2.2 N ρ cρ i (checkKernel F N ρ cρ (.inr ⟨inferInstance, .inr H⟩))

theorem nonNormal (h : TransfersOverAdmissibleFields) : NonNormal := fun K _ _ a =>
  ⟨fun K' _ _ _ s => (h K a).2.1 K' (checkFields.2.1 K K' s a), fun f f' t => by
    obtain ⟨S, h1, h2, h3⟩ := (h K a).1 f f'
    exact ⟨S, h1, (h3 (.inl t)).1, h2, (h3 (.inl t)).2⟩, (h K a).2.2.2.2.2.1,
    fun N ρ cρ i H => (h K a).2.2.2.2.2.2 N ρ cρ i (checkKernel K N ρ cρ (.inl ⟨a, H⟩))⟩

theorem mixed (h : TransfersOverAdmissibleFields) : MixedTransfers :=
  fun F F' K K' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s s' =>
    (h K (checkFields.2.2.1 F K s)).2.1 K' (checkFields.2.1 _ K' s' (checkMore.2 F' K K' (checkFields.2.2.1 F K s)))

theorem strong (h : TransfersOverAdmissibleFields) : StrongInside :=
  fun F K M _ _ _ _ _ _ _ _ _ _ _ _ s r N ρ cρ i ⟨ι, H⟩ =>
    (h K (checkFields.2.2.1 F K s)).2.2.2.2.2.2 N ρ cρ i ⟨M, _, inferInstance, _, ι, checkMore.1 F M r, H⟩

theorem irred_of {F L : Type} [Field F] [Field L] [Algebra F L] {N : ℕ} (ρ : Gal(L/F) →* GL (Fin N) ℂ) (n : 0 < N)
    (h : ∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, Matrix.mulVec (ρ σ).val y ∈ W) → W = ⊥ ∨ W = ⊤) :
    (ArtinSatoTate.rep ρ).IsIrreducible := by
  haveI : Nonempty (Fin N) := ⟨⟨0, n⟩⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e)
  · rcases h W.toSubmodule (fun σ y hy => W.apply_mem_toSubmodule σ hy) with e | e
    · exact .inl (Subrepresentation.toSubmodule_injective e)
    · exact .inr (Subrepresentation.toSubmodule_injective e)

theorem theoremC (h : TransfersOverAdmissibleFields) : TotallyRealFunctorialityTheorem :=
  fun F _ _ r => have H := h F (adm_tr F r)
  ⟨H.1, H.2.2.2.1, H.2.2.2.2.2.1, fun N ρ cρ n i s =>
      (H.2.2.2.2.2.2 N ρ cρ (irred_of ρ n i) (checkKernel F N ρ cρ (.inr ⟨r, .inl s⟩))).1,
    fun K _ _ _ => ⟨fun L _ _ _ _ _ _ s f n => (h K (checkFields.2.1 F K
        ⟨L, _, inferInstance, _, inferInstance, s, ⟨IsScalarTower.toAlgHom F K L⟩⟩ (adm_tr F r))).2.2.1 f
        (.inl (n.trans (by norm_num))),
      fun a => H.2.1 K (checkFields.1 K a)⟩⟩
end AdmissibleHypotheses

theorem contains (h : TransfersOverAdmissibleFields) : RamanujanSelberg.TotallyRealFunctorialityTheorem ∧ SolubleTowers.NonNormal ∧ SolubleTowers.Radical ∧ SolubleTowers.MixedTransfers ∧ SolubleTowers.StrongInside :=
  ⟨AdmissibleHypotheses.theoremC h, AdmissibleHypotheses.nonNormal h, AdmissibleHypotheses.radical h, AdmissibleHypotheses.mixed h, AdmissibleHypotheses.strong h⟩
end AdmissibleField
end
end
