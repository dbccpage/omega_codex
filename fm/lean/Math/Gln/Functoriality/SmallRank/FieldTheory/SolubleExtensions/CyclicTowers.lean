import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.SolubleCyclicTower
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem tw_trans {a b c : Fld} (h : Tw b c) (g : Tw a b) : Tw a c := by
  induction h with
  | refl => exact g
  | step k' k'' d s σ η C _ hd ih => exact Tw.step _ k' k'' d s σ η C ih hd

theorem tw_of {K M : Fld} [NumberField M] (S : SolStep K M) : Tw K M := by
  have fin : ∀ X : Fld, X ≤ M → NumberField X := fun X h =>
    { to_finiteDimensional := .of_injective (IntermediateField.inclusion h).toLinearMap
        (IntermediateField.inclusion h).injective }
  refine TotallyRealAndCMFunctoriality.towerUp (Q := fun X => Tw X M) _ K rfl S (fun d F₁ F₂ _ b p q => ?_) (Tw.refl M)
  have n₂ := fin F₂ b
  have n₁ := fin F₁ (p.2.1.trans b)
  obtain ⟨hd, le, ξ, s, h1, h2, h3, h4⟩ := p
  obtain ⟨σ, η, C⟩ := AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity F₁ F₂ d ξ s hd le h1 h2 h3 h4
  exact tw_trans q (Tw.step F₁ F₁ F₂ d s σ η C (Tw.refl F₁) hd)

end UnitaryConverseTheorem.SolubleBaseChangeInduction.SolubleCyclicTower
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La AutomorphicTensorProduct TotallyRealFunctoriality.QuadraticStepLifting

theorem fieldX : FieldX := by
  intro F K L _ _ _ h hKL S B
  have fdL : FiniteDimensional ℚ L := S.2.1
  have nL := nf L
  obtain ⟨B₀, hB₀⟩ := ex_B₀ F L
  obtain ⟨Q, hQ, q, tr, p₁, n₁, p₂, n₂, r₁, u₁, u₂, r₂⟩ := TotallyRealFunctoriality.v4 F (B ∪ B₀) (.inl inferInstance)
  obtain ⟨L₂, nL₂, s, σ, CL, GkL⟩ := ex_L Q fun x => (q x).2
  obtain ⟨P₁, hP₁, g₁, e₁, gI₁, gF₁, gn₁⟩ := wit Q.C₁ r₁
  obtain ⟨P₂, hP₂, g₂, e₂, gI₂, gF₂, gn₂⟩ := wit CL r₂
  have gK₁ : g₁ ∈ Gal K := Gal_anti hKL (hB₀ p₁ (fun m => n₁ (Finset.mem_union_right _ m)) P₁ hP₁ e₁ gI₁)
  have gK₂ : g₂ ∈ Gal K := Gal_anti hKL (hB₀ p₂ (fun m => n₂ (Finset.mem_union_right _ m)) P₂ hP₂ e₂ gI₂)
  have gE₂ : g₂ ∈ Gal Q.E := BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn Q.C₁.le ((TotallyRealFunctoriality.V4.unr_iff Q.C₁ p₂).1 u₂) e₂ ⟨gI₂, gF₂⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Fld, E' = K ⊔ Q.E := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fld, L' = K ⊔ L₂ := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k' : Fld, k' = K ⊔ Q.k := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fld, M = Q.k ⊔ L := ⟨_, rfl⟩
  have fE : FiniteDimensional ℚ E' := hE' ▸ inferInstance
  have fL : FiniteDimensional ℚ L' := hL' ▸ inferInstance
  have fk : FiniteDimensional ℚ k' := hk' ▸ inferInstance
  have fM : FiniteDimensional ℚ M := hM ▸ inferInstance
  have nE := nf E'
  have nL' := nf L'
  have nk := nf k'
  have nM := nf M
  have GE : Gal E' = Gal Q.E ⊓ Gal K := by rw [hE', Gal_sup, inf_comm]
  have G₂ : Gal L' = Gal L₂ ⊓ Gal K := by rw [hL', Gal_sup, inf_comm]
  have Gk : Gal k' = Gal Q.k ⊓ Gal K := by rw [hk', Gal_sup, inf_comm]
  have lK : K ≤ E' := hE' ▸ le_sup_left
  have lKL : K ≤ L' := hL' ▸ le_sup_left
  have lEE : Q.E ≤ E' := hE' ▸ le_sup_right
  have lkk : Q.k ≤ k' := hk' ▸ le_sup_right
  have lE : E' ≤ k' := by
    rw [hE', hk']; exact sup_le_sup_left Q.C₂.le K
  have lkM : k' ≤ M := by
    rw [hk', hM, sup_comm]; exact sup_le_sup_left hKL _
  obtain ⟨τ₁, C₁⟩ := cyc_up Q.C₁ h GE lK gK₁ gn₁
  obtain ⟨τ₂, C₂⟩ := cyc_up CL h G₂ lKL gK₂ gn₂
  have GkL' : Gal k' = Gal L' ⊓ Gal E' := by
    rw [Gk, GkL, G₂, GE]; ext g; simp only [Subgroup.mem_inf]; tauto
  have gE' : g₂ ∈ Gal E' := by rw [GE]; exact ⟨gE₂, gK₂⟩
  obtain ⟨τ, C₃⟩ := TotallyRealFunctoriality.V4.exists_cycExt_two_of_disjoint (L := k') C₂ C₁ GkL' lE gE' (fun m => gn₂ (by rw [G₂] at m; exact m.1))
  have Sk : SolStep Q.k M := by
    have := solStep_sup (K := Q.k) inferInstance S
    rwa [sup_eq_left.2 Q.le, ← hM] at this
  refine ⟨Q.k, E', k', M, inferInstance, inferInstance, nE, nk, nM, g₁, τ₁, _, C₁, g₂, τ, _, C₃, Q.base,
    CMBaseChange.isTotallyComplex_of_isCMField_le lEE, SolubleCyclicTower.tw_of (TotallyRealAndCMFunctoriality.solStep_mid lkk lkM Sk), SolubleCyclicTower.tw_of Sk, WeilDeligneTheory.SolStep.galOver Sk,
    fun w hw => ?_, fun y hy => ?_⟩
  · exact spl_up Q.C₁.le h C₁.le (by rw [GE]) (hQ _ (Finset.mem_union_left _ hw)).1 rfl
  · refine spl_up Q.C₂.le lEE C₃.le (fun g m => ?_) ((hQ _ (Finset.mem_union_left _ hy)).2.1 (und lEE y) ?_) rfl
    · rw [Gk]; exact ⟨m.1, (by rw [GE] at m; exact m.2.2)⟩
    · rw [← BaseChangeAndInduction.placeUnder_trans₂ Q.C₁.le lEE y, show Q.C₁.le.trans lEE = h.trans C₁.le from rfl, BaseChangeAndInduction.placeUnder_trans₂ h C₁.le y]

end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
