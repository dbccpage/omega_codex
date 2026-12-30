import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CompanionIsometry.HomDimension
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TensorDualHomDimension
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.EL LocalCorrespondence
open LocalCorrespondence (lf WD)

theorem open_deg {x : LocalCorrespondence.LF} (ν : x.W →* ℂˣ) (h : IsOpen {w | ν w = 1}) : IsOpen {w | ν w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} := by
  exact h.union ((isOpen_discrete {d : Multiplicative ℤ | d.toAdd ≠ 0}).preimage (continuous_snd.comp continuous_subtype_val))

theorem main (hB : WDb) (hLLC : LocalCorrespondence.LLC) (hG : Glob) (hO : Ops) (hM : MonoFun) (h22 : ParameterEqOfGammaFactorEq) : MonomialFactorComparison := by
  have hA : WDa := ArtinGalois.EL.weilRepFirstReduction_holds hLLC
  intro a ε r hL F _ φ ψ hn hdφ hdψ hg v
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf v)
  refine (hA (lf v)).2.2.2.2 _ _ (φ.fin v) (ψ.fin v) fun l U hU => ?_
  obtain ⟨-, U₀, -, hfin, z, hz⟩ := (hB (lf v)).2.2.2.2.1 l U hU
  have hν := ArtinGaloisProofs.e_e22.open_nrm (lf v) z
  set ν := ArtinGaloisProofs.e_e22.nrmHom (lf v) z with hνdef
  rw [hom_congr hA _ U _ (trace_eq_unramified_twist hz), hom_congr hA _ U _ (trace_eq_unramified_twist hz), ← mult_tensor_dual_eq_hom M _ _ ν hν, ← mult_tensor_dual_eq_hom M _ _ ν hν]
  obtain ⟨m, m', ρ, ρ', A, A', hρ, hρ', hAρ, hAρ', e⟩ := hG F v l (WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne U₀) (dual_fin U₀ hfin)
  have hEx := (hO.1 a ε r hL F F).1
  have hK := (hO.2.1 a ε r hL F F).2.2.1
  have det : ∀ {k : ℕ} {σ : DworkFamily.St.AbsGaloisRat → GL (Fin k) ℂ} {B : Fam F}, ArtinGalois.Aut.ArtinRep F σ → OfArtin F σ B → HasAutomorphicDeterminant r B :=
    fun hσ hB' => (hM.1 a ε r hL F _ ((hM.2.2 a ε r hL F _ _ hσ).2 _ hB').1).2.1
  have step : ∀ {k : ℕ} {σ : DworkFamily.St.AbsGaloisRat → GL (Fin k) ℂ} {B : Fam F}, ArtinGalois.Aut.ArtinRep F σ → OfArtin F σ B →
      ∃ p q : Fam F, (p.fin v).tr = (φ.fin v).tr * (B.fin v).tr ∧ (q.fin v).tr = (ψ.fin v).tr * (B.fin v).tr ∧
        mult (p.fin v) ν = mult (q.fin v) ν := by
    intro k σ B hσ hB'
    obtain ⟨p, hp⟩ := (hEx φ B).1
    obtain ⟨q, hq⟩ := (hEx ψ B).1
    have hpq : ArtinGalois.Par.Near p q := hn.mono fun u hu => by
      rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor (hp.1 u), ArtinGaloisProofs.e_ranks.trace_of_isTensor (hq.1 u), hu]
    refine ⟨p, q, ArtinGaloisProofs.e_ranks.trace_of_isTensor (hp.1 v), ArtinGaloisProofs.e_ranks.trace_of_isTensor (hq.1 v), ?_⟩
    exact ((h22 a ε r hL F p q hpq ((hK φ B p hp).1 hdφ (det hσ hB')) ((hK ψ B q hq).1 hdψ (det hσ hB'))
      (hg k σ B p q hσ hB' hp hq)).1 v).2.1 ν hν
  obtain ⟨p, q, hp, hq, h1⟩ := step hρ hAρ
  obtain ⟨p', q', hp', hq', h2⟩ := step hρ' hAρ'
  obtain ⟨c, -, hc⟩ := (hB (lf v)).1 ν (open_deg ν hν)
  simp only [(hB (lf v)).2.1 _ _ c ν hc] at h1 h2 ⊢
  have s1 := hom_add hA (td M (φ.fin v) U₀) (p'.fin v) (p.fin v) c (by
    rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor (isTen_dual_td M (φ.fin v) U₀), hp, hp', ← mul_add, e])
  have s2 := hom_add hA (td M (ψ.fin v) U₀) (q'.fin v) (q.fin v) c (by
    rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor (isTen_dual_td M (ψ.fin v) U₀), hq, hq', ← mul_add, e])
  omega

end ArtinGaloisProofs.TensorDualHomDimension
end
