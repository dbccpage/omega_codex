import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.UnitaryPowers

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem artinEverywhereOfWeakTransfers_holds : ArtinEverywhereOfWeakTransfers := by
  intro art fr fac cr F t K _ _ f hE hI
  have c6 := fun (E : Type) [Field E] [NumberField E] [Algebra K E] => (((endAll F.toFrame3 K).2 t).2.2 E).2
  have hf : Par f (eventually_cofinite.1 hE).toFinset (FunctorialLifts₂.sat f) := fun v hv =>
    FunctorialLifts₂.HasSatakeParameterAt.sat (by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h))
  obtain ⟨r, fin, hr⟩ := art F K (t ℚ K).1 (t ℚ K).2 f _ _ hf hI
  refine ⟨r, fin, fun v a ha => ?_⟩
  have hv : v ∉ (eventually_cofinite.1 hE).toFinset := fun h => (Set.Finite.mem_toFinset _).1 h ⟨a, ha⟩
  rw [← FunctorialLifts₂.sat_eq ha]
  obtain ⟨N, hN, rN⟩ := ArtinRepresentations₂.exists_pow r.toMonoidHom fin
  have n2 := cross_two v
  have c1 : 1 < (Ideal.absNorm v.asIdeal ^ N) ^ N := Nat.one_lt_pow hN.ne' (Nat.one_lt_pow hN.ne' n2)
  obtain ⟨M, _, _, _, _, s, ⟨ζ, hζ⟩, sN, h1, h2⟩ := fac K f.n r fin ((Ideal.absNorm v.asIdeal ^ N) ^ N - 1) (by omega)
  replace sN := sN N rN
  have A := fr K M
  have C := cr K M c6 f _ _ hf f.n s ((hr.and h2).mono fun _ h => h.2 _ h.1)
  refine h1 v _ ?_
  rintro Q rfl
  obtain ⟨j, hj⟩ := Nat.sub_one_dvd_pow_sub_one (Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ N) N
  have one : ∀ g, IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) g → (s g).val.charpoly.roots = FunctorialLifts₂.sat f (Q.under (𝓞 K)) := fun g hg => by
    simpa using C Q 1 N g (ζ ^ j) hv one_pos hN (sN g) (by rw [pow_one]; exact hζ.pow (by omega) (hj.trans (mul_comm _ _))) (by rwa [pow_one])
  refine fun g => ⟨fun hg => ?_, one g⟩
  obtain ⟨σ, hσ⟩ := A.ex Q
  have h := A.mul Q _ _ g _ one_pos hg (A.pow Q _ σ N (by omega) hσ)
  rw [one_mul] at h
  have e := C Q N N _ ζ hv hN hN (sN _) hζ h
  rw [map_mul, map_pow, sN, mul_one, ← one σ hσ] at e
  rw [← pow_one (s g), ArtinRepresentations₂.pow_eq_one_iff _ one_pos, e]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  rw [pow_one]
  exact (ArtinRepresentations₂.pow_eq_one_iff _ hN).1 (sN σ) w hw

end GeneralLinearForms.LanglandsGroupStatements
