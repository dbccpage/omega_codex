import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.InducedSystems

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open GeneralLinearForms.Descent (degs allFieldsUnramifiedCharacterRules_holds was unr fl)
open Module (finrank)
variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem normNegPow_eq_under_pow_inertiaDeg (w : Pl K) (s : ℂ) : qs w s = qs (w.under (𝓞 k)) s ^ w.asIdeal.inertiaDeg (𝓞 k) := by
  rw [qs, qs, ((numberFieldPlaces_aux_holds k K).2.2 w).2, q, ← cpow_nat_mul, ofReal_pow, ofReal_natCast, natCast_cpow_natCast_mul]

theorem s_lift [IsGalois k K] (p : (finrank k K).Prime) : St_lift k K := by
  rintro all ⟨⟨S₁, e, h1, h2⟩, eta, spl, dich⟩ fo
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  have := Fact.mk p
  have : IsCyclic Gal(K/k) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank k K)
  have A := s_lr K (unr K)
  obtain ⟨u, su, eu⟩ := (spl.and_eventually eta).exists
  obtain ⟨u', hu⟩ := (numberFieldPlaces_aux_holds k K).2.1 u
  refine ⟨u, S₁.image (·.under (𝓞 ℚ)), fun P s S S' o o' m hm τ ⟨uS, _, α, φ, y, W, par⟩ => ?_⟩
  have s1 : S₁ ⊆ S := fun v hv => (o v).2 (s (Finset.mem_image_of_mem _ hv))
  have dn := fun w (hw : w ∉ S') c => hw ((over_of o o' w).2 c)
  obtain ⟨α', φ', W', H⟩ := all k K m hm u u' α φ hu W su (eu su)
  let f : Form K := ⟨m, by omega, φ', Arcs.LocalZetaIntegralTheory.cusp_of W'.1 W'.2.1⟩
  have ei : Eigen f := (Arcs.LocalZetaIntegralTheory.sat_ae W'.1).mono fun v h => ⟨_, h⟩
  have hτ : IsCuspidalSystemOfRank S m fun v => (τ v).map (· * qs v (y * I)) := ⟨⟨m, by omega, φ, Arcs.LocalZetaIntegralTheory.cusp_of W.1 W.2.1⟩, rfl, par⟩
  have sat : ∀ w ∉ S', Splits K (w.under (𝓞 k)) → Sat w φ' ((τ _).map (· * qs (w.under (𝓞 k)) (y * I))) := fun w hw sp => by
    obtain ⟨a, ha⟩ := Proofs₂.SatakeSymmetricPolynomials.exf _ _ (par _ (dn w hw)).1
    exact ha ▸ Arcs.LocalZetaIntegralTheory.sat_of (((H w _ rfl sp).2 fun c => dn w hw (c ▸ uS)).1 a (Main.SatakeParameterComparison.hasSatake (ha ▸ par _ (dn w hw))))
  have F := fo P S (eventually_cofinite.1 ei).toFinset e _ (FunctorialLifts₂.sat f) m hm o ⟨fun i => (h1 i).mono s1, fun v hv => h2 v fun c => hv (s1 c)⟩ hτ
    ⟨f, rfl, fun v hv => FunctorialLifts₂.HasSatakeParameterAt.sat (by_contra fun c => hv (by simpa [FunctorialLifts₂.HasSatakeParameterAt] using c))⟩ ((ev_notMem S').mono fun w hw sp => FunctorialLifts₂.sat_eq (g := f) (sat w hw sp))
  obtain ⟨wa, at'⟩ := A.sat _ _ (has_one ei)
  obtain ⟨Z, hZ, full⟩ := A.full _ wa
  obtain ⟨⟨_, pos, ψ, cu⟩, rfl, b, one⟩ := single ei hZ
  have E := s_ClassicalMaassForms_St_Etw K _ (-y) ψ
  refine ⟨⟨_, pos, _, E.2.2.2.1 cu⟩, rfl, fun w hw => ?_⟩
  have c := res_card (γ := fun v => (τ v).map (· * qs v (y * I))) (hτ.card _ (dn w hw))
  have key : lr (FunctorialLifts₂.sat f) w = res K (fun v => (τ v).map (· * qs v (y * I))) w := by
    rcases dich (w.under (𝓞 k)) with sp | one
    · rw [at' w _ ((LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨fun _ => _, fun _ => sat w hw sp, (Fin.sum_univ_one _).symm⟩), res, (sp w rfl).2]
      simp
    · have f0 := ((numberFieldPlaces_aux_holds k K).2.2 w).1
      have := F _ (dn w hw)
      simp only [ind, one.eq_singleton_of_mem (x := w) rfl, finsum_mem_singleton] at this
      ext z
      obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z f0
      rw [← Proofs₂.ExactTransfers_c1F.cnt _ f0 _ _ (zero_lr wa w), this, Proofs₂.ExactTransfers_c1F.cnt _ f0 _ _ fun z => by simpa using c.2 0 z]
  convert E.2.2.2.2.2.2 w _ (one w _ ((full w).2 (key ▸ c.1.trans b.symm) (key ▸ c.2))) using 1
  simp only [key, res, Multiset.map_map, Function.comp_def, mul_pow, ← normNegPow_eq_under_pow_inertiaDeg k K w, mul_assoc]
  rw [qs, ← cpow_add _ _ (ofReal_ne_zero.2 (by linarith [(numberFieldPlaces_residueCard_holds K).1 w]))]
  simp

end GeneralLinearForms.Cyclic
