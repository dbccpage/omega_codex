import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top

theorem s_order (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_order k := by
  intro m v t ht0 hlt
  obtain ⟨ρ, hρ⟩ := s_LocalZetaFunction_St_chr k v
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have htR : ‖t‖ * (ρ / ‖t‖) = ρ := by field_simp
  have hb := (s_LocalZetaFunction_St_ball k v m _ ρ t _ hρ hlt.le (div_pos hρ.pos htn)).1
  by_cases h : ∃ e₀ : ℤ, ∀ e < e₀, restrictToDetValuation e (TruncatedTraceCharacter (n := m) (fun x : v.adicCompletion k => RankinSelbergDefinitions.psi (RankinSelbergDefinitions.ev v x)) {x | ‖x‖ ≤ ρ / ‖t‖}) = 0
  swap
  · refine ⟨0, fun f S o l φ _ hc hv _ _ => ?_⟩
    obtain ⟨μ, _, -⟩ := hc.fin v hv
    exact absurd (s_LocalZetaFunction_St_ser k v m μ _ (MonoidHom.id _) 0 t 0 ht0 (fun _ _ _ => rfl) (by simp) _ hb).1 h
  obtain ⟨e₀, he₀⟩ := h
  refine ⟨(-e₀).toNat, ?_⟩
  rintro f S o l φ rfl hc hv hCl hL
  obtain ⟨μ, _, c, hG, hO⟩ := hc.fin v hv
  obtain ⟨hcf, -⟩ := id hCl
  obtain ⟨C, hC⟩ := hcf.bdd
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h; push Not at h; exact hcf.ne (funext h)
  obtain ⟨R, hR, hge⟩ := ((hG.2 φ hCl).and (eventually_ge_atTop (ρ / ‖t‖))).exists
  by_contra hlt'
  have h1 := s_LocalZetaFunction_St_stR k v f.n μ _ (finitePlaceEmbedding v) φ _ ρ t C _ R hρ ht0 hlt hL hC htR.ge
    (htR.ge.trans (mul_le_mul_of_nonneg_left hge htn.le)) (-(o v : ℤ)) g
  rw [he₀ _ (by omega)] at h1
  have h2 := h1.trans (hR (-(o v : ℤ)) g)
  simp only [LocalMatrixIntegral, Pi.zero_apply, mul_zero, MeasureTheory.integral_zero] at h2
  exact mul_ne_zero hO.1 hg h2.symm

end GeneralLinearForms.OneLevel
