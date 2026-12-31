import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.Induction.InducedParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_t1I
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → AdelicAnalysis.AdelesLocallyCompact → WhittakerRays.St_o0 → WhittakerRays.St_o1 → WhittakerRays.St_half → WhittakerExponentBound.St_cS → WhittakerExponentBound.InducedParametersPoleOrders → TemperedEverywhere.ExponentBoundOfWeakInduction := by
  intro hq hup hadl h0 h1 hhalf hcS hccmp k K _ _ _ _ _ FA hT1 _ w f δ α hb hr
  have iAd : AdeleTopologyProperties k := hadl k
  have hα : α ≠ 0 := hr.1
  have hE : Eigen f := hb.mono fun u ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨p, hp, hpw⟩ := AuxiliaryChoice.prime_under w
  have hfb : {u | ¬ ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ}.Finite := hb
  have hex : ∀ u, ∃ a : Multiset ℂ, u ∉ hfb.toFinset → Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ := by
    intro u
    by_cases h : ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (hfb.mem_toFinset.2 h) h'⟩
  choose β hβ0 using hex
  obtain ⟨Y, hY⟩ := FA f hfb.toFinset β fun u hu => (hβ0 u hu).1
  have hYf : {v | ¬ Y.HasIsobaricSatakeParameters v ((WhittakerExponentBound.ind K β : Sys k) v)}.Finite := hY
  obtain ⟨M, N, V, T, V', T', fd, fd', hV, hV', hT, hT', hcop, hBk, hBK, hOver, hN, hdk, hdK, hSk, hSK⟩ := hcS k K p hYf.toFinset hfb.toFinset hp
  have hwV : w ∈ V' := (hV'.2.1 w).2 hpw
  have hβ : ∀ u, u ∉ V' ∪ T' → Sat u f.φ (β u) ∧ ∀ z ∈ β u, ‖z‖ ≤ q u ^ δ := fun u hu => hβ0 u fun h => hu (hBK h)
  have hPf : Par f (V' ∪ T') β := fun u hu => (hβ u hu).1
  have hYS : ∀ v ∉ V ∪ T, Y.HasIsobaricSatakeParameters v ((WhittakerExponentBound.ind K β : Sys k) v) := fun v hv => by
    by_contra h
    exact hv (hBk (hYf.mem_toFinset.2 h))
  have hEY : ∀ i, Eigen (Y.f i) := fun i => by
    have : {u | ¬ ∃ c, Sat u (Y.f i).φ c} ⊆ ((V ∪ T : Finset (Pl k)) : Set (Pl k)) := fun u hu => by
      by_contra h
      obtain ⟨b, hb1, _⟩ := hYS u h
      exact hu ⟨b i, hb1 i⟩
    exact (V ∪ T).finite_toSet.subset this
  choose o ho using fun w' => h0 K w' f hE
  choose o' ho' using fun i u => h0 k u (Y.f i) (hEY i)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq α (hV'.2.2 w hwV).1
  have hz0 : z ≠ 0 := fun h => hα (by rw [← hz, h, zero_pow (hV'.2.2 w hwV).1.ne'])
  have hsum := hccmp k K p M V T V' T' fd fd' f β Y o o' hV hV' hT hT' hcop hOver hPf hYS (fun w' _ => ho w') (fun i u _ => ho' i u) z hz0
  have hhw : ht w α = Real.log ‖z‖ / Real.log p := by rw [← hz]; exact InducedParameterHeights.ht_pow hV' w hwV z
  have hlt := hhalf K w f α hr
  have hpos : 0 < ∑ w' ∈ V', o w' (z ^ fd' w') := by
    refine Finset.sum_pos' (fun w' hw' => ?_) ⟨w, hwV, ?_⟩
    · by_contra hneg
      have := (h1 K w' f (o w') hE (ho w') _ (pow_ne_zero _ hz0)).2 (not_le.1 hneg)
      rw [InducedParameterHeights.ht_pow hV' w' hw' z] at this
      linarith
    · rw [hz]; exact ((h1 K w f (o w) hE (ho w) α hα).1).2 hr
  rw [← hsum] at hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ)) (by simpa using hpos)
  obtain ⟨u, huV, hu⟩ := Finset.exists_lt_of_sum_lt (s := V) (f := fun _ => (0 : ℤ)) (by simpa using hi)
  have hq0 : ∀ u : Pl K, 0 < q u := fun u => by have := (hq K).1 u; linarith
  have hq0k : ∀ u : Pl k, 0 < q u := fun u => by have := (hq k).1 u; linarith
  have hqx : ((q u ^ Y.x i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (hq0k u) _).ne'
  have hzu : z ^ fd u ≠ 0 := pow_ne_zero _ hz0
  have hRay : Ray u (Y.f i) (z ^ fd u * (q u ^ Y.x i : ℝ)) := ((h1 k u (Y.f i) (o' i u) (hEY i) (ho' i u) _ (mul_ne_zero hzu hqx)).1).1 hu
  have hBi : Bdd (Y.f i) (δ + Y.x i) := by
    have : {u | ¬ ∃ a', Sat u (Y.f i).φ a' ∧ ∀ z ∈ a', ‖z‖ ≤ q u ^ (δ + Y.x i)} ⊆ ((V ∪ T : Finset (Pl k)) : Set (Pl k)) := fun u hu => by
      by_contra h
      apply hu
      obtain ⟨b, hb1, hb2⟩ := hYS u h
      refine ⟨b i, hb1 i, fun x hx => ?_⟩
      have hmem : x * ((q u ^ (-Y.x i) : ℝ) : ℂ) ∈ (WhittakerExponentBound.ind K β : Sys k) u := by
        rw [hb2]
        exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hx⟩
      obtain ⟨w', hw', hy⟩ := InducedParameterHeights.mem_ind hup β u _ hmem
      have hw'S : w' ∉ V' ∪ T' := fun h' => h (Finset.mem_coe.2 (hw' ▸ (hOver w').1 h'))
      have hyb := (hβ _ hw'S).2 _ hy
      obtain ⟨hf0, hqu⟩ := (hup k K).2.2 w'
      rw [hw'] at hqu
      have h1' : ‖x‖ * q u ^ (-Y.x i) ≤ q u ^ δ := by
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hq0k u).le _), hqu, ← Real.rpow_natCast (q u), ← Real.rpow_mul (hq0k _).le,
          mul_comm _ δ, Real.rpow_mul (hq0k _).le, Real.rpow_natCast] at hyb
        exact (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hq0k u).le _)) (Real.rpow_nonneg (hq0k u).le _) hf0.ne').1 hyb
      rw [Real.rpow_neg (hq0k u).le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (hq0k u) _)] at h1'
      rw [Real.rpow_add (hq0k u)]
      exact h1'
    exact (V ∪ T).finite_toSet.subset this
  have hfinal := hT1 u (Y.f i) _ _ hBi hRay
  rw [DoublingInequality.ht_mul u _ _ hzu hqx, DoublingInequality.ht_q hq, InducedParameterHeights.ht_pow hV u huV z] at hfinal
  linarith

end GeneralLinearForms.Proofs₂.TemperedEverywhere_t1I
