import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter Matrix ProP.Family ProP.Count ProP.Count.Summand

variable {g a r l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {A : Mat a ℂ} {S : Set ℂ} (R : Summand Ω r) (κ : ℂ ≃+* ℂ_[l])

theorem rep_push (R : Summand A r) (hA : IsVarietyOver S A) (hΩ : IsVarietyOver S Ω) {φ ψ}
    (hφ : IsHom A Ω φ) (hψ : IsHom Ω A ψ) (h : ψ * φ = 1) :
    (R.push hφ hψ h).rep κ =ᶠ[fixing (algebraicOver S)] R.rep κ := by
  filter_upwards [(facts l hΩ).2.2 a A φ hA hφ] with σ hσ
  rw [rep, block_push, Matrix.mul_assoc, hσ, ← Matrix.mul_assoc, ← map_intCast_mul, h]
  simp [rep]

theorem exists_monoidHom (hΩ : IsVarietyOver S Ω) :
    ∃ H : Subgroup (ℂ ≃+* ℂ), (H : Set (ℂ ≃+* ℂ)) ∈ fixing (algebraicOver S) ∧
      ∃ ρ : H →* Mat r ℂ_[l], ∀ σ, ρ σ = R.rep κ σ := by
  obtain ⟨⟨U, hU, hmul⟩, hone, hnat⟩ := facts l hΩ
  have h₁ : tate l Ω 1 = 1 :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (hone.mono_left (pure_one_le_fixing _))
  have hb := R.eventually_block_mul κ (s := fun σ => {tate l Ω σ})
    fun φ hφ => (hnat g Ω φ hΩ hφ).mono fun σ h => by rintro _ rfl; exact h
  obtain ⟨H, hH, hs⟩ := exists_subgroup_subset (inter_mem hU hb)
  refine ⟨H, hH, ⟨⟨fun σ => R.rep κ σ, by simp [rep, h₁]⟩, fun σ σ' => ?_⟩, fun _ => rfl⟩
  exact (congrArg (R.block κ) ((hmul _ (hs σ.2).1).2 _ (hs σ'.2).1)).trans ((hs σ.2).2 _ rfl _)

theorem eventually_isUnit_rep (hΩ : IsVarietyOver S Ω) :
    ∀ᶠ σ in fixing (algebraicOver S), IsUnit (R.rep κ σ) := by
  obtain ⟨H, hH, ρ, hρ⟩ := exists_monoidHom R κ hΩ
  filter_upwards [hH] with σ hσ
  rw [← hρ ⟨σ, hσ⟩]
  exact (Group.isUnit (⟨σ, hσ⟩ : H)).map ρ

theorem exists_isLinked_shift (hΩ : IsVarietyOver ∅ Ω) (τ : ℂ ≃+* ℂ) :
    ∃ n, 0 < n ∧ IsLinked numberGalois (shift τ n (R.rep κ)) (R.rep κ) := by
  obtain ⟨H, hH, ρ, hρ⟩ := exists_monoidHom R κ hΩ
  rw [fixing_algebraicOver_empty] at hH
  obtain ⟨n, hn, hτ⟩ := exists_pow_mem hH τ
  obtain ⟨t, ht⟩ : ∃ t : H, t.val = τ ^ n := ⟨⟨_, hτ⟩, rfl⟩
  refine ⟨n, hn, .of_isUnit ((Group.isUnit t).map ρ) ?_⟩
  filter_upwards [hH] with σ hσ
  lift σ to H using hσ
  rw [shift, ← ht, ← H.coe_inv, ← H.coe_mul, ← H.coe_mul, ← hρ, ← hρ, ← ρ.map_mul, ← ρ.map_mul, mul_assoc,
    mul_inv_cancel_left]

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
