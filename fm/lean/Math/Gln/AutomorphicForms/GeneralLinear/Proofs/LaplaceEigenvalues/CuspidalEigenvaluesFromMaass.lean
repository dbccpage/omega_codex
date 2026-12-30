import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalEigenvaluesFromMaass
open GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.RealPlaceAdelicEmbedding → ClassicalMaassForms.St_fS → CuspidalEigenfunctionAdelicLift → SphericalCuspFormFromEigenfunction → RationalEigenformInfinitesimalCharacter → St_cl → St_back → St_Lap := by
  intro hb hgl hfS had heg hiq hcl hbk n N c φ hL
  have hn := hL.1
  have hN := hL.2.1
  have : AdeleTopologyProperties ℚ := hb.adl ℚ
  let τ : ℚ →+* ℂ := algebraMap ℚ ℂ
  obtain ⟨e, _⟩ := hgl ℚ τ
  obtain ⟨M, Φ, hMd, hpv, hA, hLa, hne⟩ := had n N c φ τ e hL
  obtain ⟨ψ, hcusp, hzi, hlev, hsat, hrot, hlap⟩ := heg n τ e M c Φ hn hMd hA hLa hne
  obtain ⟨S, hS⟩ := hfS N hN
  have hE : Eigen (⟨n, hn, ψ, hcusp⟩ : Form ℚ) := by
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => ?_)
    by_contra h
    exact hv (hsat v (by rw [hpv v]; exact (hS v).2 (by simpa using h)))
  obtain ⟨l, hl⟩ := hiq τ e ⟨n, hn, ψ, hcusp⟩ M hE hMd hlev hlap.1
  obtain ⟨N', φ', hM'⟩ := hbk n τ e ψ M l hn hcusp hzi hlev hrot hl
  exact ⟨N', l, φ', hM', hcl n _ _ ψ l c hl hlap hcusp.ne⟩

end GeneralLinearForms.Proofs₂.CuspidalEigenvaluesFromMaass
