import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.Doubling.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DegreeOneExponentProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → NumberFieldPlaces.St_real → NumberFieldPlaces.St_sqrt → NumberFieldPlaces.St_chrT → AdelicAnalysis.AdelesLocallyCompact → TwistsAndConjugates.St_tw → SatakeUniqueness.SatakeParametersUnique₂ → WhittakerRays.St_o0 → WhittakerRays.St_o1 → WhittakerRays.St_half → WhittakerRays.TotallyRealWhittakerExponentBound →
    WhittakerExponentBound.SqrtPrimeExtensionExists → WhittakerExponentBound.St_pS → WhittakerExponentBound.QuadraticLiftPoleOrders → WhittakerExponentBound.ExponentHeightBoundDegreeOne := by
  intro hq hup hreal hsqrt hchrT hadl htw _ h0 h1 hhalf ht1F hpK hpS hqcmp F0 k _ _ _ _ v hdeg f δ α hb hr
  obtain ⟨K, iF, iN, iA, w, p, δ', hUnr, hPK⟩ := hpK k v hdeg
  have iR : IsTotallyReal K := hreal k K
  have iAd : AdeleTopologyProperties K := hadl K
  have hα : α ≠ 0 := hr.1
  have hE : Eigen f := hb.mono fun u ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨Y, hY⟩ := ((F0 k).1 K hPK.deg).1 f hE
  have hfb : {u | ¬ ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ}.Finite := hb
  have hfY : {w' : Pl K | ¬ ∀ a, Sat (w'.under (𝓞 k)) f.φ a → Y.HasIsobaricSatakeParameters w' (a.map (· ^ w'.asIdeal.inertiaDeg (𝓞 k)))}.Finite := hY
  obtain ⟨M, T, T', hT, hT', hcop, hvT, hwT', hBk, hBK, hOver, h2p⟩ := hpS k K v w p δ' hfb.toFinset hfY.toFinset hPK
  set S : Finset (Pl k) := insert v T with hS
  set S' : Finset (Pl K) := insert w T' with hS'
  have hex : ∀ u, ∃ a : Multiset ℂ, u ∉ S → Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ := by
    intro u
    by_cases h : ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (hBk (hfb.mem_toFinset.2 h)) h'⟩
  choose β hβ using hex
  have hPf : Par f S β := fun u hu => (hβ u hu).1
  obtain ⟨χκ, hχκ⟩ := (hchrT k).1 (p : 𝓞 k) S h2p
  haveI : Infinite (Pl k) := (hq k).2.1
  obtain ⟨u₀, hu₀⟩ := Infinite.exists_notMem_finset S
  have hχn : χκ.n = 1 := by have := (hχκ u₀ hu₀).1; simpa [ch] using this.symm
  obtain ⟨f', hf'⟩ := htw k f χκ hχn
  have hproperBaseChange : Par f' S (tw β (leg (p : 𝓞 k))) := fun u hu => hf' u _ _ (hPf u hu) (hχκ u hu)
  have hQL : QuadLaw K (leg (p : 𝓞 k)) S := hsqrt k K (p : 𝓞 k) δ' hPK.deg hPK.sq hPK.ns S h2p
  have hYS : ∀ w' ∉ S', Y.HasIsobaricSatakeParameters w' (res K β w') := fun w' hw' => by
    have h1' : w' ∉ hfY.toFinset := fun h => hw' (hBK h)
    have h2' := not_not.1 (fun h => h1' (hfY.mem_toFinset.2 h))
    exact h2' _ (hPf _ fun h => hw' ((hOver w').2 h))
  have hE' : Eigen f' := by
    have : {u | ¬ ∃ c, Sat u f'.φ c} ⊆ (S : Set (Pl k)) := fun u hu => by
      by_contra h; exact hu ⟨_, hproperBaseChange u h⟩
    exact S.finite_toSet.subset this
  have hEY : ∀ i, Eigen (Y.f i) := fun i => by
    have : {u | ¬ ∃ c, Sat u (Y.f i).φ c} ⊆ (S' : Set (Pl K)) := fun u hu => by
      by_contra h
      obtain ⟨b, hb1, _⟩ := hYS u h
      exact hu ⟨b i, hb1 i⟩
    exact S'.finite_toSet.subset this
  obtain ⟨o, ho⟩ := h0 k v f hE
  obtain ⟨o₁, ho₁⟩ := h0 k v f' hE'
  choose o' ho' using fun i => h0 K w (Y.f i) (hEY i)
  have hsum := hqcmp k K v w p δ' M T T' f f' Y β (leg (p : 𝓞 k)) o o₁ o' hPK hT hT' hcop hvT hwT' hOver hQL hPf hproperBaseChange hYS ho ho₁ ho' α hα
  have hpos : 0 < o α := ((h1 k v f o hE ho α hα).1).2 hr
  have hnn : 0 ≤ o₁ α := by
    by_contra hneg
    have := (h1 k v f' o₁ hE' ho₁ α hα).2 (not_le.1 hneg)
    have h3 := hhalf k v f α hr
    linarith
  have hpos' : 0 < ∑ i, o' i (α * (q w ^ Y.x i : ℝ)) := by rw [hsum]; omega
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ)) (by simpa using hpos')
  have hq0 : ∀ u : Pl K, 0 < q u := fun u => by have := (hq K).1 u; linarith
  have hq0k : ∀ u : Pl k, 0 < q u := fun u => by have := (hq k).1 u; linarith
  have hqx : ((q w ^ Y.x i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (hq0 w) _).ne'
  have hRay : Ray w (Y.f i) (α * (q w ^ Y.x i : ℝ)) := ((h1 K w (Y.f i) (o' i) (hEY i) (ho' i) _ (mul_ne_zero hα hqx)).1).1 hi
  have hBi : Bdd (Y.f i) (δ + Y.x i) := by
    have : {u | ¬ ∃ a', Sat u (Y.f i).φ a' ∧ ∀ z ∈ a', ‖z‖ ≤ q u ^ (δ + Y.x i)} ⊆ (S' : Set (Pl K)) := fun u hu => by
      by_contra h
      apply hu
      obtain ⟨b, hb1, hb2⟩ := hYS u h
      refine ⟨b i, hb1 i, fun z hz => ?_⟩
      have hmem : z * ((q u ^ (-Y.x i) : ℝ) : ℂ) ∈ res K β u := by
        rw [hb2]
        exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩
      unfold res at hmem
      obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 hmem
      have hund : u.under (𝓞 k) ∉ S := fun h' => h ((hOver u).2 h')
      have hyb := (hβ _ hund).2 y hy
      have hqu := ((hup k K).2.2 u).2
      have h1' : ‖z‖ * q u ^ (-Y.x i) ≤ q u ^ δ := by
        have := congrArg norm hxy
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hq0 u).le _)] at this
        rw [← this, hqu, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hq0k _).le, mul_comm _ δ, Real.rpow_mul (hq0k _).le]
        exact Real.rpow_le_rpow (norm_nonneg _) hyb (Nat.cast_nonneg _)
      rw [Real.rpow_neg (hq0 u).le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (hq0 u) _)] at h1'
      rw [Real.rpow_add (hq0 u)]
      exact h1'
    exact S'.finite_toSet.subset this
  have hdegK : 1 < Module.finrank ℚ K := by
    have := Module.finrank_mul_finrank ℚ k K
    rw [hdeg, hPK.deg] at this; omega
  have hfinal := ht1F K w (fun S₂ hS₂ => (F0 K).2 (fun 𝒯 ht _ => ht K (Or.inl iR)) S₂ hS₂) hdegK (Y.f i) _ _ hBi hRay
  rw [DoublingInequality.ht_mul w _ _ hα hqx, DoublingInequality.ht_q hq] at hfinal
  have hqq : q w = q v := by unfold q; rw [hPK.nw, hPK.nv]
  have : ht w α = ht v α := by unfold ht; rw [hqq]
  linarith

end GeneralLinearForms.Proofs₂.DegreeOneExponentProof
