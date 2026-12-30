import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BiquadraticField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ChoiceOfPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)

theorem rationalPotentialAutomorphy_holds : RationalPotentialAutomorphy := by
  intro ov H ind L _ _ Θ hE γ h
  refine ⟨4, ∅, fun P _ => ?_⟩
  obtain ⟨k, _, _, bi, d4, sp⟩ := s_field P
  refine ⟨k, _, _, d4, sp, ?_⟩
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨cov, loc, conv⟩ := H k
  have pre := Descent.s_pre L Θ hE
  obtain ⟨n, hn⟩ := (pre.level ℚ).some.tm LanglandsGroupStatements.s_uni γ h
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · refine (Descent.was k).congr (fun _ => 0) _ ⟨∅, 0, by simp, fun _ _ => rfl⟩ (((Descent.degs k).up _ hn).mono fun v hv => ?_)
    simp [res, Multiset.card_eq_zero.1 hv.1]
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨Λ⟩ := ((pre.restrict k γ h).absolute hA).1
  obtain ⟨m, hm, conv⟩ := conv n n0
  obtain ⟨ℓ, ⟨p, dg, cov⟩, big, pl⟩ := ((Nat.frequently_atTop_iff_infinite.2 (cov bi m (by omega))).and_eventually
    ((eventually_ge_atTop 256).and (s_places k))).exists
  obtain ⟨T, S₀, u₀, u, δ, ϖ, hT, c, un, sub, h₀, hu, ne, un₀, typ⟩ := pl p
  obtain ⟨S, hS, a, nrm, eq, gr⟩ := ov k (ind k) L Θ Z N hE hA Λ γ n S₀ h n0 (hn.mono fun _ => And.left)
  have up {v : Pl k} (hv : v ∈ S₀ \ T) : v ∈ S \ T := Finset.sdiff_subset_sdiff hS le_rfl hv
  let D : Data k n := ⟨S, T, u₀, u, δ, ϖ, ℓ, a, ⟨big, c, hT, fun v hv => ⟨dg v ((hT v).1 hv), un v hv⟩⟩,
    ⟨sub.trans hS, up h₀, up hu, ne, un₀.1, fun D hD v hv => un₀.2 D hD v fun c => hv (hS c)⟩, typ, nrm⟩
  refine (Descent.was k).congr _ _ (conv D fun θ hθ => (gr m (by omega) θ hθ).mono ?_) (S.eventually_cofinite_notMem.mono eq)
  rintro j ⟨C, hC⟩
  refine ⟨C, fun α hα φ hφ φ0 => ?_⟩
  obtain ⟨cf, β, eig, rt, g⟩ := loc m (by omega) α φ hφ φ0
  choose g hg using g
  obtain ⟨ρ, irr, hρ⟩ := cov α hα L Θ Z N hE hA Λ
  exact ⟨β, g, hg, hC ⟨m, _, φ, cf⟩ β rfl eig rt ⟨ρ, irr, (hρ.and (Arcs.LocalZetaIntegralTheory.sat_ae hφ)).mono fun v hv u hu =>
    (hv.1 u hu).trans (LanglandsGroupStatements.FunctorialLifts₂.sat_eq hv.2).symm⟩⟩

end GeneralLinearForms.Steinberg
