import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InducedFrobeniusLemmas

open NumberField Filter Complex RamanujanSelberg Matrix
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem list_range (a : Multiset ℂ) : (Multiset.range a.card).map (a.toList.getD · 1) = a := by
  rw [← a.length_toList, Multiset.range, Multiset.map_coe]
  refine (congrArg _ (List.ext_getElem (by simp) fun i _ h => by simp [List.getElem?_eq_getElem h])).trans a.coe_toList

theorem converseBoundOverNumberField_of_steps (one : One) (gr : GrowsK) (np : NoPoleLargerDimension) : ConverseBoundOverNumberField := by
  intro K _ _ wi L _ _ Θ Z N hE hA Λ γ n S₀ hγ n1 hn
  obtain ⟨X, A, an⟩ := one L Z Θ N hE hA
  obtain ⟨⟨Λ₀⟩, h⟩ := hγ.absolute hA
  obtain ⟨d, σ, hσ⟩ := h Λ₀
  have un : ∀ᶠ w in cofinite, (γ w).card = d ∧ ∀ z ∈ γ w, ‖z‖ = 1 :=
    (Λ₀.eventually_exists.and hσ).mono fun w ⟨⟨u, hu⟩, h⟩ => h u hu ▸ ⟨uni_card _, s_uni _ _⟩
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain rfl : d = n := let ⟨_, a, b⟩ := (un.and hn).exists; a.1.symm.trans b
  obtain ⟨φ, cφ, -, mφ⟩ := ind_frob Λ₀ σ hσ
  rw [Module.finrank_self, one_mul] at cφ
  obtain ⟨P₀, gr⟩ := gr Z _ X A an d (star φ) n1 cφ.star
  obtain ⟨e, he⟩ := places
  have dg := s_deg (dirichletMeanRulesImplication_holds s_chr) K
  have good := eventually_cofinite.1 (un.and (e.injective.tendsto_cofinite.eventually mφ))
  let P := P₀ ∪ (good.toFinset.image e ∪ S₀.image fun v => e (v.under (𝓞 ℚ)))
  have gd (w) (h : e w ∉ P) : ((γ w).card = d ∧ ∀ z ∈ γ w, ‖z‖ = 1) ∧ ∀ j : ℕ+, φ (frob N (e w) ^ (j : ℕ)) = sm γ (e w) j :=
    by_contra fun n => h (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (good.mem_toFinset.2 n))))
  have fin := eventually_cofinite.1 (dg.5 _ (e.injective.tendsto_cofinite.eventually P.eventually_cofinite_notMem))
  have mem (v) : v ∈ fin.toFinset ↔ e (v.under (𝓞 ℚ)) ∈ P := fin.mem_toFinset.trans not_not
  let a (i : ℕ) (v : Pl K) : ℂ := if e (v.under (𝓞 ℚ)) ∈ P then 0 else (γ (v.under (𝓞 ℚ))).toList.getD i 1 ^ v.asIdeal.inertiaDeg (𝓞 ℚ)
  have nm (i v) : ‖a i v‖ = if e (v.under (𝓞 ℚ)) ∈ P then 0 else 1 := by
    simp only [a]
    split_ifs with h
    · simp
    · rw [norm_pow, List.getD_eq_getElem?_getD]
      rcases t : (γ (v.under (𝓞 ℚ))).toList[i]? with _ | z
      · simp
      · simp [(gd _ h).1.2 z (Multiset.mem_toList.1 (List.mem_of_getElem? t))]
  have rs (v) (h : e (v.under (𝓞 ℚ)) ∉ P) : (Multiset.range d).map (a · v) = res K γ v := by
    rw [res, ← list_range (γ _), Multiset.map_map, (gd _ h).1.1]
    simp only [a, ite_eq_right h, Function.comp]
  refine ⟨fin.toFinset, fun v hv => (mem v).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))), a,
    fun i v => by simp only [nm, mem], fun v hv => rs v (mt (mem v).2 hv), fun m hm ϑ hϑ => ?_⟩
  refine (gr K P (fun i v => conj (a i v)) Finset.subset_union_left (fun p v hp => ?_) (Module.finrank ℚ K * m) ϑ hϑ).mono fun k ⟨C, hC⟩ => ⟨C, ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective p
    obtain rfl := (dg.2 _ w (he w).1 v).1 hp
    refine ⟨fun i => by rw [norm_conj, nm], fun h j => ?_⟩
    have t := (gd _ h).2 ⟨primeDegreeK v * j, mul_pos ((dg.1 v).1 ▸ Ideal.inertiaDeg_pos _ _) j.pos⟩
    have r := congrArg (ps j) (rs v h)
    rw [(he _).2, PNat.mk_coe] at t
    rw [ContinuousMap.star_apply, t, star_def]
    simp only [← map_pow, ← map_sum]
    congr 1
    simp only [FunctorialLifts₂.ps, res, Multiset.map_map, Function.comp, ← pow_mul, ← (dg.1 v).1] at r
    exact r
  · rintro f β rfl ef hr ⟨ρ, s, hρ⟩
    have aK := s_lr K (GeneralLinearForms.main.1.2 K).1
    obtain ⟨wa, rfl⟩ := hasRoots aK f β ef hr
    obtain ⟨ψ, cψ, eψ, mψ⟩ := ind_frob Λ ρ hρ
    obtain ⟨w, l⟩ := LocalRootsTwistInduction.induce aK (s_lr ℚ (GeneralLinearForms.main.1.2 ℚ).1) wi _ wa
    refine hC _ ψ _ (mul_pos Module.finrank_pos f.pos) le_rfl cψ (fun v => (hr v).1) (fun p j => ?_) ?_
    · rw [an.exact cψ w (mψ.mono fun p h j => (h j).trans (LocalRootsTwistInduction.localSum_induced_eq ..).symm), l, LocalRootsTwistInduction.localSum_induced_eq]
    · simp only [ContinuousMap.mul_apply, eψ]; exact np L Θ Z N K Λ d _ _ ρ cφ.star s hm

end GeneralLinearForms.B
