import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ GeneralLinearForms.Main.Top

theorem s_lifts : St_lifts := by
  intro st ct K _ _ R Λ hX L ev hR au s f hf m r
  have t := st K R Λ
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have nz : ∀ {d} (U : unitaryGroup (Fin d) ℂ), 0 ∉ U.val.charpoly.roots := fun U h => by simpa using s_uni _ U 0 h
  choose! u hu using (FunctorialLifts₂.lifts (dirichletMeanRulesImplication_holds s_chr K) (s_chr K) ev au s f hf).1
  replace hu : ∀ᶠ v in cofinite, SatAt f v (u v) := (eventually_all.2 hf).mono hu
  have par : ∀ i, ∃ ρ : Param Λ.H (f i).n, ∀ᶠ v in cofinite, ∀ g, Λ.IsFrob v g → (ρ g).val.charpoly.roots = (u v i).val.charpoly.roots := fun i => by
    obtain ⟨S, -, h⟩ := exists_par_cus_charpoly_roots hu i
    obtain ⟨d, ρ, hρ⟩ := Λ.absolute _ (hR S _ h)
    obtain ⟨v, ⟨g, hg⟩, e⟩ := (Λ.ex.and hρ).exists
    obtain rfl : d = (f i).n := by rw [← uni_card (ρ g), e g hg, uni_card]
    exact ⟨ρ, hρ⟩
  choose ρ hρ using par
  choose ψ tψ eψ using fun i => t.par _ (ρ i) _ (hρ i)
  obtain ⟨φ, tφ, eφ⟩ := t.par m (r.comp ⟨⟨⟨fun g i => ρ i g, funext fun i => map_one _⟩, fun a b => funext fun i => map_mul _ a b⟩, continuous_pi fun i => (ρ i).continuous⟩)
    (fun v => (r (u v)).val.charpoly.roots) ((eventually_all.2 hρ).mono fun v hv g hg => lift_roots r fun i => hv i g hg)
  have wa := au s f m r u hu
  obtain ⟨Y, hY, full⟩ := L.full _ wa
  have rk : Y.rank = m := by
    obtain ⟨v, c, hc, e⟩ := hY.2.exists
    rw [← uni_card (r (u v)), show (r (u v)).val.charpoly.roots = _ from e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hc i).1]
  refine ⟨Y, rk, hY.1, fun v U hU => ?_⟩
  obtain ⟨X, G⟩ := hX v
  have one : ∀ j, X.E j 1 = 1 := fun j => by
    obtain ⟨g, hg⟩ := (s_chr K).one
    have a : ∀ w, (⟨1, fun _ => g, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters w (ch 1 w) := fun w => ⟨fun _ => ch 1 w, fun _ => hg w (by simp), by simp⟩
    obtain ⟨w, e⟩ := L.sat _ _ ⟨fun _ => rfl, .of_forall a⟩
    rw [G _ _ t.one w, e v _ (a v)]
    simp [FunctorialLifts₂.ps, ch]
  suffices e : lr (fun v => (r (u v)).val.charpoly.roots) v = (r U).val.charpoly.roots by
    have := (full v).2
    rw [e] at this
    exact this ((uni_card _).trans rk.symm) (s_uni _ _)
  refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => ?_) (nz _)) fun j hj => ?_
  · obtain ⟨_, _, -, -, P⟩ := L.ex _ wa v
    simpa [h] using P 0
  lift j to ℕ+ using hj
  have z := X.zero j (φ - (r U ^ (j : ℕ)).val.trace • 1) fun g hg => by
    have : (r fun i => ρ i g).val.charpoly.roots = (r (U ^ (j : ℕ))).val.charpoly.roots := lift_roots r fun i =>
      vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (nz _) (nz _)) fun e he => by
        lift e to ℕ+ using he
        rw [uni_pow, uni_pow, ← map_pow, ← eψ, ct K R Λ v X G L ev.2.2.1 _ _ _ _ (hu.mono fun _ h => h i) (tψ i) (hU i) _ _ (X.pow j e g hg), FunctorialLifts₂.ps, uni_pow,
          Pi.pow_apply, ← pow_mul, PNat.mul_coe]
    rw [ContinuousMap.sub_apply, eφ, ← map_pow, trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, ← this]
    exact sub_eq_zero.2 (mul_one _).symm
  rw [map_sub, map_smul, one, G _ _ tφ wa, smul_eq_mul, mul_one] at z
  rw [uni_pow]
  exact sub_eq_zero.1 z

end GeneralLinearForms.Local
