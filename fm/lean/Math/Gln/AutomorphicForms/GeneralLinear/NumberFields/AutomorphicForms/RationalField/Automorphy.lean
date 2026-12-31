import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.SelfDualStandardCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.AtFixedPrime

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Steinberg

theorem res_rat (γ : Sys ℚ) : res ℚ γ = γ := funext fun v => by
  have := Decomp.le_rank (k := ℚ) {v} v fun w hw => Finset.mem_singleton.1 hw ▸ HeightOneSpectrum.ext (Ideal.ext fun x => Iff.rfl)
  have p := Decomp.pos (k := ℚ) v
  rw [Finset.sum_singleton, Module.finrank_self] at this
  rw [res, Nat.eq_one_of_mul_eq_one_left (this.antisymm (Nat.mul_pos p.1 p.2))]
  simp only [pow_one, Multiset.map_id']
  exact congrArg γ (HeightOneSpectrum.ext (Ideal.ext fun x => Iff.rfl))

theorem automorphyOverRat_of_twisted (tw : St_twisted) : AutomorphyOverRat := by
  intro L _ _ Θ hE γ h
  have := s_Ra_adelesLocallyCompact ℚ
  have pre := Descent.s_pre L Θ hE
  obtain ⟨n, hn⟩ := (pre.level ℚ).some.tm LanglandsGroupStatements.s_uni γ h
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · exact (Descent.was ℚ).congr (fun _ => 0) _ ⟨∅, 0, by simp, fun _ _ => rfl⟩ (hn.mono fun v hv => (Multiset.card_eq_zero.1 hv.1).symm)
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨Λ⟩ := (h.absolute hA).1
  obtain ⟨m, hm, conv⟩ := converse ℚ n n0
  obtain ⟨ℓ, ⟨p, l4, pr⟩, big, pl⟩ := ((Nat.frequently_atTop_iff_infinite.2 (infinite_prim (m := m) (by omega))).and_eventually
    ((eventually_ge_atTop 256).and (s_places ℚ))).exists
  obtain ⟨T, S₀, u₀, u, δ, ϖ, hT, c, un, sub, h₀, hu, ne, un₀, typ⟩ := pl p
  obtain ⟨S, hS, a, nrm, eq, gr⟩ := B.overK ℚ (weakInduction_of_hasInduction (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ))) L Θ Z N hE hA Λ γ n S₀ h n0 (hn.mono fun _ => And.left)
  have up {v : Pl ℚ} (hv : v ∈ S₀ \ T) : v ∈ S \ T := Finset.sdiff_subset_sdiff hS le_rfl hv
  let D : Data ℚ n := ⟨S, T, u₀, u, δ, ϖ, ℓ, a, ⟨big, c, hT, fun v hv => ⟨congrArg Nat.cast
      (LanglandsGroupTheory.Forms.pnorm_of_mem (p := ⟨ℓ, p⟩) (Maass.Legs.mem_primesAbove.2 ((hT v).1 hv))), un v hv⟩⟩,
    ⟨sub.trans hS, up h₀, up hu, ne, un₀.1, fun D hD v hv => un₀.2 D hD v fun c => hv (hS c)⟩, typ, nrm⟩
  rw [res_rat] at eq
  refine (Descent.was ℚ).congr _ _ (conv D fun θ hθ => (gr m (by omega) θ hθ).mono ?_) (S.eventually_cofinite_notMem.mono eq)
  rintro j ⟨C, hC⟩
  refine ⟨C, fun α hα φ hφ φ0 => ?_⟩
  obtain ⟨cf, β, eig, rt, g⟩ := Arcs.t_local m (by omega) α φ hφ φ0
  choose g hg using g
  obtain ⟨d, ρ, hρ, irr⟩ := (isIrreducibleCover_of_testOn tw (s_jacquetLanglandsAt s_dual) (by omega) p l4 pr hα L Θ Z N hE hA).2 Λ
  obtain ⟨v, -, ⟨x, hx⟩, hv⟩ := ((Descent.degs ℚ).inf.and_eventually hρ).exists
  obtain rfl : d = m := by
    have := congrArg Multiset.card (hv x hx)
    rwa [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin, sysOf, Multiset.card_map, Finset.card_val, Finset.card_fin] at this
  exact ⟨β, g, hg, hC ⟨d, _, φ, cf⟩ β rfl eig rt ⟨ρ, ⟨show 0 < d by omega, fun M hM => irr 1 one_pos M fun g => hM _⟩,
    (hρ.and (Arcs.LocalZetaIntegralTheory.sat_ae hφ)).mono fun v hv u hu => (hv.1.2 u hu).trans (LanglandsGroupStatements.FunctorialLifts₂.sat_eq hv.2).symm⟩⟩

theorem potential (aut : AutomorphyOverRat) : Descent.Potential := fun L _ _ Θ hE γ h => ⟨1, ∅, fun _ _ => ⟨ℚ, _, _, by simp, fun v _ w hw => by
  have := Decomp.le_rank (k := ℚ) {w} v (by simp [hw])
  have p := Decomp.pos (k := ℚ) w
  rw [Finset.sum_singleton, Module.finrank_self] at this
  constructor <;> nlinarith [p.1, p.2], (res_rat γ).symm ▸ aut L Θ hE γ h⟩⟩

end GeneralLinearForms.NoTransfers
