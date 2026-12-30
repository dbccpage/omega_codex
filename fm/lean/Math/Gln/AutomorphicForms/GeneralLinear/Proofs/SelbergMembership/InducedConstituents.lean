import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.Products
import Gln.AutomorphicForms.GeneralLinear.Proofs.LiftsWithoutProducts.WeakLifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_all
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership GeneralLinearForms.Proofs₂.SelbergMembership_prod

theorem bind_sum {ι : Type} (s : Finset ι) (b : ι → Multiset ℂ) (g : ℂ → Multiset ℂ) : (∑ i ∈ s, b i).bind g = ∑ i ∈ s, (b i).bind g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.add_bind, ih]

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem abv (p : Pl K → Prop) (h : ∀ᶠ w in cofinite, p w) : ∀ᶠ v : Pl k in cofinite, ∀ w : Pl K, w.under (𝓞 k) = v → p w := by
  have hf : {w | ¬ p w}.Finite := h
  refine (hf.image fun w => w.under (𝓞 k)).subset fun v hv => ?_
  by_contra hn
  exact hv fun w hw => not_not.1 fun h => hn ⟨w, h, hw⟩

theorem unr (ov : RecurrencesAndSeparation.PlacesOverLevelProperties) : ∀ᶠ w : Pl K in cofinite, w.asIdeal.ramificationIdx (𝓞 k) = 1 := by
  obtain ⟨S, hS⟩ := ov.1 K (6 * discr K).natAbs (by simp [discr_ne_zero]) (by rw [Int.dvd_natAbs])
  exact S.eventually_cofinite_notMem.mono fun w hw => WeakLiftsWithoutProducts.e1 k K _ S hS w hw

theorem fam (up : NumberFieldPlaces.St_up) (fib : GodementJacquet.St_fib) (ov : RecurrencesAndSeparation.PlacesOverLevelProperties) (h1 : C1 k K) (Y : RealIsobaricSum K) (yU : Y.Unitary) (yT : ∀ j, (Y.f j).IsTemperedAtAlmostAllPlaces) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Form k), ∑ p, (g p).n = Y.rank * Module.finrank k K ∧ (∀ p, (g p).IsTemperedAtAlmostAllPlaces) ∧ ∀ (v : Pl k) (b : Sys K),
      (∀ w : Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ Y.HasIsobaricSatakeParameters w (b w)) → ∃ c : ι → Multiset ℂ, (∀ p, Sat v (g p).φ (c p)) ∧ ∑ p, c p = GodementJacquet.ind k b v := by
  choose S sR sU sS _ using fun j => h1 (Y.f j)
  refine ⟨Σ j, Fin (S j).r, inferInstance, fun p => (S p.1).f p.2, ?_, fun p => mem_t _ (sU p.1) ?_ p.2, fun v b hb => ?_⟩
  · rw [Fintype.sum_sigma, RealIsobaricSum.rank, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => sR j
  · filter_upwards [abv (k := k) _ ((unr (k := k) ov).and (yT p.1))] with v hv
    choose e b hb h using hv
    choose! b' hb' using fun w hw => (⟨b w hw, hb w hw, h w hw⟩ : ∃ a, Sat w (Y.f p.1).φ a ∧ ∀ z ∈ a, ‖z‖ = 1)
    refine ⟨_, sS p.1 v b' fun w hw => ⟨e w hw, (hb' w hw).1⟩, fun z hz => ?_⟩
    obtain ⟨T, hT, -, -, e⟩ := fib k K v
    have hz' : z ∈ GodementJacquet.ind k b' v := hz
    rw [e b'] at hz'
    obtain ⟨w, hw, hz'⟩ := Multiset.mem_sum.1 hz'
    obtain ⟨y, hy, hz'⟩ := Multiset.mem_bind.1 hz'
    have f0 := ((up k K).2.2 w).1
    have h2 := (hb' w ((hT w).1 hw)).2 y hy
    rw [← (mem_nthRoots f0).1 hz', norm_pow] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne').1 h2
  · choose! d hd using fun w hw => (sat_iff_exists_sum_of_unitary Y yU w (b w)).1 (hb w hw).2
    choose c hc using fun j => (sat_iff_exists_sum_of_unitary _ (sU j) v _).1 (sS j v (fun w => d w j) fun w hw => ⟨(hb w hw).1, (hd w hw).1 j⟩)
    refine ⟨fun p => c p.1 p.2, fun p => (hc p.1).1 p.2, ?_⟩
    obtain ⟨T, hT, -, -, e⟩ := fib k K v
    have h2 : ∀ j, ∑ i, c j i = ∑ w ∈ T, (d w j).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 k))) := fun j => (hc j).2.symm.trans (e fun w => d w j)
    rw [Fintype.sum_sigma, e b]
    simp only [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w hw => by rw [(hd w ((hT w).1 hw)).2, bind_sum]

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_up → GodementJacquet.St_fib → RecurrencesAndSeparation.PlacesOverLevelProperties → SatakeUniqueness.SatakeParametersUnique₂ → ExactTransfers.WeakTransfersAreExact → SelbergMembership.St_prod → SelbergMembership.St_one → SelbergMembership.St_mul → SelbergMembership.St_cls → SelbergMembership.St_all := by
  intro adl up fib ov sU c16 prod one mul cls k K _ _ _ _ _ _ t1 tI hp hev hi r f hf
  have := adl k
  obtain ⟨Y, yR, yU, yT, yS⟩ := prod K hp hev r f hf
  obtain ⟨ι, _, g, gR, gT, gS⟩ := fam up fib ov (c16 k K hi).1 Y yU yT
  have h1 : ∀ p, ∃ (u : ℝ) (β : Sys k) (F : ℂ → ℂ), (u ≠ 0 → (g p).n = 1 ∧ ∀ v a, Sat v (g p).φ a → a = {qs v (u * I)}) ∧
      (u = 0 → (∀ v a, Sat v (g p).φ a → β v = a) ∧ IsSelbergEulerProduct (Module.finrank ℚ k * (g p).n) β F) := fun p => by
    have hfin : {v | ¬ ∃ a, Sat v (g p).φ a}.Finite := (gT p).mono fun v ⟨a, h, _⟩ => (⟨a, h⟩ : ∃ a, Sat v (g p).φ a)
    choose! a ha using fun v (h : ∃ a, Sat v (g p).φ a) => h
    have hn : ∀ v b, Sat v (g p).φ b → v ∉ hfin.toFinset ∧ a v = b := fun v b h => ⟨fun h' => hfin.mem_toFinset.1 h' ⟨b, h⟩, sU k _ v _ _ (ha v ⟨b, h⟩) h⟩
    rcases one k (g p) hfin.toFinset a (fun v hv => ha v (not_not.1 fun h => hv (hfin.mem_toFinset.2 h)))
      (fun v z hz => t1 v _ 0 z ((gT p).mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) hz) (tI _ (gT p)) with ⟨u, u0, e, h⟩ | ⟨β, F, e, h⟩
    · exact ⟨u, 0, 0, fun _ => ⟨e, fun v b hb => (hn v b hb).2 ▸ h v (hn v b hb).1⟩, fun h => absurd h u0⟩
    · exact ⟨0, β, F, fun h => absurd rfl h, fun _ => ⟨fun v b hb => (hn v b hb).2 ▸ e v (hn v b hb).1, h⟩⟩
  choose u β F u1 u0 using h1
  have hE := mul k ι (Finset.univ.filter fun p => u p = 0) _ β F fun p hp => (u0 p (Finset.mem_filter.1 hp).2).2
  obtain ⟨c, hc⟩ := cls k _ _ _ hE
  refine ⟨(Finset.univ.filter fun p => ¬ u p = 0).val.map u, c, _, _, fun h => ?_, ?_, hE.2.2.2.1, hE.2.2.1, fun v a ha => ?_⟩
  · obtain ⟨p, h1, h2⟩ := Multiset.mem_map.1 h
    exact (Finset.mem_filter.1 h1).2 h2
  · convert hc using 1
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.cast_inj, ← Finset.mul_sum, ← mul_add, ← Module.finrank_mul_finrank ℚ k K, mul_assoc, ← yR, mul_comm _ Y.rank, ← gR,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => u p = 0), Multiset.card_map, Finset.card_val, Finset.card_eq_sum_ones]
    rw [Finset.sum_congr rfl fun p hp => (u1 p (Finset.mem_filter.1 hp).2).1]
  · obtain ⟨d, d1, d2⟩ := gS v (fun w => (List.ofFn fun i => a i w).foldr ten {1}) fun w hw => ⟨(ha w hw).1, yS w _ (ha w hw).2⟩
    refine Eq.trans ?_ d2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => u p = 0), Finset.sum_congr rfl fun p hp => (u1 p (Finset.mem_filter.1 hp).2).2 v _ (d1 p)]
    congr 1
    · exact Finset.sum_congr rfl fun p hp => (u0 p (Finset.mem_filter.1 hp).2).1 v _ (d1 p)
    · rw [Multiset.map_map, Finset.sum, ← Multiset.bind_singleton]
      rfl

end GeneralLinearForms.Proofs₂.SelbergMembership_all
