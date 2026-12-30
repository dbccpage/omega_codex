import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg
open QuaternionForms (WeilGroup)
open scoped Classical

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

theorem s_base (M : Model) (r : M.Rules) (n : M.EmbeddingsMatchPlaces) (well : M.Well) (good : M.Good) : M.Base := fun K E _ _ _ _ _ γ wa ok gE => by
  obtain ⟨φ, tφ⟩ := (M.aut K γ).1 ⟨wa, ok⟩
  obtain ⟨d, c, gd⟩ : ∃ d, Automorphic.IsChar d φ ∧ (GoodField E ∨ d = 1) :=
    gE.elim (fun g => tφ.1.imp fun _ c => ⟨c, .inl g⟩) fun o => ⟨1, (r K).2.2.1.rank φ γ tφ o, .inr rfl⟩
  obtain ⟨y, hy⟩ := ((r K).2.2.2 ⟨2, Nat.prime_two⟩).1.ex (((M.e _).comp (M.ε E)).comp (algebraMap K E))
  have hy : ∀ a, M.gal y (M.ε K a) = M.ε E (algebraMap K E a) := fun a => (M.e _).injective (hy a)
  have m : ∀ u ∈ M.H E, y⁻¹ * u * y ∈ M.H K := fun u hu => (M.mem K _).2 fun a => by
    simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem E u).1 hu]
    simp [← hy]
  have c' : Automorphic.IsChar d fun u : M.H E => φ ⟨_, m u u.2⟩ := c.comp (((MulAut.conj y).symm.toMonoidHom.comp (M.H E).subtype).codRestrict _ fun u => m u u.2)
    (Continuous.subtype_mk (show Continuous fun u : M.H E => y⁻¹ * u * y by fun_prop) _)
  obtain ⟨δ, tδ⟩ := M.sys E ⟨_, c'.continuous⟩ d c' gd
  have sub : ∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), CompletionLanglandsSubgroup t ≤ CompletionLanglandsSubgroup (t.comp (algebraMap K E)) := fun p t g hg => Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.1 hg _
  have key : ∀ δ, M.Tr ⟨_, c'.continuous⟩ δ → ∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, M.fam t δ g = M.fam (t.comp (algebraMap K E)) γ g := fun δ tδ p t g hg => by
    obtain ⟨x, hx⟩ := ((r E).2.2.2 p).1.ex t
    have h := (((r E).2.2.2 p).1.mem x t g hx).2 hg
    rw [well E _ _ tδ, well K _ _ tφ, ((r E).2.2.2 p).1.eq x t _ g hx tδ.1.choose_spec.map_conj, ((r K).2.2.2 p).1.eq (x * y) _ _ g (fun a => by simpa [hy] using hx _) c.map_conj,
      show (x * y)⁻¹ * M.j p g * (x * y) = y⁻¹ * (x⁻¹ * M.j p g * x) * y by group]
    simp only [Automorphic.Curve.extend, h, m _ h, dite_true, ContinuousMap.coe_mk]
  suffices e : δ =ᶠ[cofinite] res E γ from have t := ((r E).2.2.1.congr _ _ _ tδ).2 e; ⟨(M.aut E _).2 ⟨_, t⟩, key _ t⟩
  obtain ⟨wa', ok'⟩ := (M.aut E δ).2 ⟨_, tδ⟩
  obtain ⟨Y, hY, -⟩ := (r K).1.full γ wa
  obtain ⟨Y', hY', -⟩ := (r E).1.full δ wa'
  obtain ⟨_, u⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr K).tm γ wa
  obtain ⟨_, u'⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr E).tm δ wa'
  obtain ⟨T, hT⟩ := (numberFieldPlaces_aux_holds K E).1 (eventually_cofinite.1 (hY.2.and u)).toFinset
  filter_upwards [hY'.2, u', T.eventually_cofinite_notMem] with w s' ⟨_, n'⟩ hw
  rw [hT, Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hw
  obtain ⟨p, t, ht⟩ := (n E).1 w
  obtain ⟨g, hg, dg⟩ := (((n E).2 p t).2 w ht).1.2
  have f : primeDegreeK w = primeDegreeK (w.under (𝓞 K)) * w.asIdeal.inertiaDeg (𝓞 K) := by
    have := ((numberFieldPlaces_aux_holds K E).2.2 w).2
    rw [q, q, ← Nat.cast_pow, Nat.cast_inj] at this
    rw [primeDegreeK, this, ArithmeticFunction.cardFactors_pow, mul_comm, primeDegreeK]
  refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => by simpa using n' 0 h) fun h => ?_) fun j _ => ?_
  · obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
    simpa [eq_zero_of_pow_eq_zero e] using hw.2.2 z hz
  · have dj : WeilGroup.deg (g ^ j).1 = primeDegreeK w * j := by simp [← dg, WeilGroup.deg, mul_comm]
    have := (good E Y' δ hY' ok' p t w _ ht s' _ (pow_mem hg j) j dj).symm.trans <| (key δ tδ p t _ (pow_mem hg j)).trans <|
      good K Y γ hY ok p _ _ _ (fun a => ht (algebraMap _ _ a)) hw.1 _ (sub p t (pow_mem hg j)) (w.asIdeal.inertiaDeg (𝓞 K) * j) (by rw [dj, f]; push_cast; ring)
    simpa [FunctorialLifts₂.ps, res, pow_mul] using this

end GeneralLinearForms.GoodFieldModel
