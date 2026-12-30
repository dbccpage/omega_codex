import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Powers
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Values
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Holomorphic Leaves MeasureTheory Nil

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {δ : ℚ_[p]} {c n : ℕ}

theorem Leaves.exists_algebraic_mem_span (hδ : IsWeilUnit δ) (hn : threshold d < n) {f : (Fin (n + 1) → d → ℚ_[p]) → Qbar}
    (hf : IsFraction p f) (h0 : ∀ᶠ y in conull _, f y ≠ 0)
    (h : ∀ᵐ σ : Embedding, ∃ F, HasLimit σ f F ∧ ∃ ι, IsClassIntegral δ c ι F) : ∃ g, f =ᶠ[conull _] g ∧
      ∀ᵐ σ : Embedding, (fun y => σ (g y)) ∈ Submodule.span ℂ (tensorPower (n + 1) '' {ϑ | IsHalfTheta δ ϑ}) := by
  obtain ⟨F, hF⟩ := skolem.1 h
  have hl : HasLimits p f F := ⟨hf, hF.mono fun σ ⟨h, _, H⟩ => ⟨H.isSection.3.isNil, h⟩⟩
  have hp : IsPureComponent δ f := ⟨hf, h0, hF.mono fun σ ⟨h, _, H⟩ =>
    ⟨_, inferInstance, _, _, isLagrangian_powerMap H.isHalf _, H.isSection.3, H.isSection.4, h⟩⟩
  have hδ0 : δ ≠ 0 := fun h => by simpa [h] using hδ.quadratic
  have hd := hp.ratiosDependent hδ
    ((hl.comp (isAffineOnto_linear (-.id) neg_surjective)).eventually_eq hl (hF.mono fun σ ⟨_, _, H⟩ => H.even))
    (fun _ => ((c : Qbar) ^ (n + 1))⁻¹) (fun (a : Fin (n + 1) → d → Fin (p ^ δ.valuation.toNat)) l i => (a l i : ℕ) / δ)
    ((hl.comp (isAffineOnto_linear (δ • .id) (MulAction.surjective₀ hδ0))).eventually_eq
      (.sum fun _ => .mul (.const _ _ _) (hl.translate _)) (hF.mono fun σ ⟨_, _, H⟩ => by simpa using H.apply_smul))
  have hθ : ∀ᵐ σ, ∀ ι : (d → ℚ_[p]) →ₗ[ℚ_[p]] d ⊕ d → ℚ_[p], IsHalf δ ι → IsSection (powerMap ι (n + 1)) (F σ) →
      IsThetaFunction (powerMap ι (n + 1)) (F σ) := by
    filter_upwards [ae_isThetaFunction hp hd, hF] with σ h ⟨hσ, _, H⟩ ι hι hs
    exact h _ _ _ (isLagrangian_powerMap hι _).card_eq hs hσ H.even
  obtain ⟨g, hg, e⟩ := hl.exists_algebraic h0 ((hθ.and hF).mono fun σ ⟨h, _, ι, H⟩ =>
    hasAdditionFormula_of_isThetaFunction (h ι H.isHalf H.isSection))
  refine ⟨g, hg, ?_⟩
  filter_upwards [e, hθ, hF] with σ e h ⟨_, _, H⟩
  rw [funext e]
  exact H.mem_span hn h

variable (d)

theorem eventually_independentPowers (δ : ℚ_[p]) : ∀ᶠ n in atTop, IndependentPowers d δ n := by
  rw [← map_add_atTop_eq_nat 1]
  exact (eventually_gt_atTop (threshold d)).mono fun _ => independentPowers

theorem eventually_finiteLeaves (hδ : IsWeilUnit δ) (c : ℕ) : ∀ᶠ n in atTop, FiniteLeaves d δ c n := by
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [eventually_gt_atTop (threshold d)] with n hn φ hφ hI
  obtain ⟨r, f, hf, h0, e, h⟩ := hφ.exists_components
  choose g hg hs using fun i => exists_algebraic_mem_span hδ hn (hf i) (h0 i) ((hI.and h).mono
    fun σ ⟨hI, ω, _, hω, hl⟩ => ⟨_, hl i, exists_isClassIntegral n.succ_pos hI ((hω _).2 ⟨i, rfl⟩)⟩)
  refine ⟨fun y => ∑ i, g i y, ?_, (eventually_all.2 hs).mono fun σ h => ?_⟩
  · filter_upwards [e, eventually_all.2 hg] with y e h
    simp only [e, h]
  · simpa only [map_sum, Finset.sum_fn] using Submodule.sum_mem _ (t := .univ) fun i _ => h i

end MainClauses.AnabelianReciprocity.Forms.Theta
