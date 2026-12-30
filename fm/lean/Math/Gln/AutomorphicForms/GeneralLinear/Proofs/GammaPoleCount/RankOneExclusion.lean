import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.NoRankOneMember

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_th
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount GeneralLinearForms.Proofs₂.GammaPoleCount_main GeneralLinearForms.Proofs₂.VanishingOrderOfProducts

theorem half (hq : NumberFieldPlaces.St_q1) (hok : RankinSelbergIntegrals.St_ok0) (hpf : PairGroupings.CuspidalPairFactorData) (htw : ArchimedeanParameters.TwistedFormSatakeParameters) (hns : WhittakerExponentBound.TemperedWeakProductHasNoShifts) (hcj : TwistsAndConjugates.ConjugateFormExists) (huR : ConverseTheoremPreliminaries.SymmetricRealParameterUniqueness) (tf : ConverseTheoremPreliminaries.ParameterListTensorRules) (tz : GammaPoleCount.TrivialZerosOfPartialLFunction)
    {F K : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] {A A' μ' Φ π P T η κ}
    (E : Env (F := F) (K := K) A A' μ' Φ π P T η κ) (S : Finset (Pl F)) (hG : IsGoodRamificationSet K T S) (Θ φ : Form F) (t e : Sys F) (y : ℝ) (ht : Par Θ S t) (he : Par φ S e)
    (hΘ : Θ.IsTemperedAtAlmostAllPlaces) (hh : ∀ τ, ∀ x ∈ P Θ τ, x.2.re = 0) (hn : Θ.n < φ.n) :
    HasContinuationWithZeroOrders S (fun u => ten (ArchimedeanConverse.dbl κ (fun u => (t u).map (· * ((q u ^ y : ℝ) : ℂ))) u) (e u)) fun s => ∑ τ, ArchimedeanConverse.pc (tR (shR (P Θ τ) y) (P φ τ)) s := by
  obtain ⟨hTS, N, S', hN, -⟩ := hG
  have h0 := E.pp.p0
  have := (hq F).2.1
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨Y, g, hg, hs⟩ := prodF E.f0.1 hns N S hN.1 hN.2.2.2.1 Θ φ t e ht he hΘ
  have hex : ∀ τ, tR (P Θ τ) (P φ τ) = ∑ i, P (Y.f i) τ := fun τ => by
    have hPd : ArchimedeanConverse.IsProductDecomposition₄ S Θ φ t e (Finset.univ.val.map fun i => ((0 : ℝ), Y.f i, g i)) := by
      refine ⟨ht, he, ?_, fun v hv => ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
        exact hg i
      · rw [hs v hv]
        unfold shiftedSatakeUnion; rw [Multiset.bind_map]; simp; rfl
    refine huR _ _ ((tf.r _ _ 0).2.2.2.2.2.1 (syP h0 _ τ (eig ht)) (syP h0 _ τ (eig he))) ?_ ?_ fun x hx => ?_
    · unfold ConverseTheoremPreliminaries.IsSignSymmetricList
      rw [multiset_map_finset_sum₂₉]
      exact Finset.sum_congr rfl fun i _ => syP h0 _ τ (eig (hg i))
    · rw [← E.ad τ S Θ φ t e _ hPd]
      unfold lsm; rw [Multiset.bind_map]; simp [shR]; rfl
    · rcases Multiset.mem_add.1 hx with h | h
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_tR.1 h
        simpa [hh τ a ha] using (h0.re φ τ (eig he)).2.1 b hb
      · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h
        exact (h0.re _ τ (eig (hg i))).2.1 x hi
  have hr := rank hq hok hpf htw hcj S Θ φ t e ht he hn Y.f g hg hs
  choose H dH hE hO using fun i => tz F K A A' μ' Φ π P T η κ E S (Y.f i) (g i) hTS (hg i) fun u =>
    ⟨fun h => hr i (by rw [← (hg i v₀ hv₀).1, h v₀ hv₀]; simp), fun h => hr i (by rw [← (hg i v₀ hv₀).1, ← Multiset.card_map (· * κ v₀), h v₀ hv₀]; simp)⟩
  have dS : ∀ i, Differentiable ℂ fun s => H i (s - y) := fun i => (dH i).comp (by fun_prop)
  refine ⟨fun s => ∏ i, H i (s - y), (Differentiable.fun_finsetProd fun i _ => dS i).differentiableOn, ⟨2 + y, fun s hs' => ?_⟩, fun s _ => ?_⟩
  · have h1 := euler_prod S _ _ hE (s - y) (by simp; linarith)
    convert h1 using 3 with v
    beta_reduce
    rw [← eul_sh v.1 ((hq F).1 _)]
    congr 1
    have e1 : ∑ i, ArchimedeanConverse.dbl κ (g i) v.1 = ten (t v.1) (e v.1) + (ten (t v.1) (e v.1)).map (· * κ v.1) := by
      simp only [ArchimedeanConverse.dbl, Finset.sum_add_distrib, hs v.1 v.2, multiset_map_finset_sum₂₉]
    simp only [e1]
    simp only [ArchimedeanConverse.dbl, multisetTensor_add_left, multisetTensor_map_mul_left, Multiset.map_add]
    simp only [Multiset.map_map, Function.comp_def, mul_right_comm]
  · rw [(order_prod Finset.univ (fun i s => H i (s - y)) s fun i _ => (dS i).analyticAt s).2]
    simp only [(tf.r _ _ 0).2.2.2.2.2.2.1, poleCount_shift, hex, poleCount_finset_sum]
    rw [Finset.sum_comm, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => (hO i (s - y)).trans (le_of_eq ?_)
    exact (analyticOrderAt_comp_of_deriv_ne_zero (f := H i) (g := fun s => s - y) (by fun_prop) (by simp)).symm

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → PairGroupings.CuspidalPairFactorData → ArchimedeanParameters.TwistedFormSatakeParameters → WhittakerExponentBound.TemperedWeakProductHasNoShifts → TwistsAndConjugates.ConjugateFormExists → RankinSelbergIntegrals.St_herm → ConverseTheoremPreliminaries.SymmetricRealParameterUniqueness → ConverseTheoremPreliminaries.ParameterListTensorRules → GammaPoleCount.TrivialZerosOfPartialLFunction → GammaPoleCount.St_th := by
  intro hq hok hpf htw hns hcj hh huR tf tz F K _ _ _ _ _ _ _ _ _ _ _ A A' μ' Φ π P T η κ E S Θ φ t e y hG ht he hΘ h0 hn
  refine ⟨half hq hok hpf htw hns hcj huR tf tz E S hG Θ φ t e y ht he hΘ h0 hn, ?_⟩
  obtain ⟨Θ', c1, c2, c3, c4⟩ := dual hq hcj hh E.pp.p0 Θ S t ht
  obtain ⟨φ', p1, p2, -, p4⟩ := dual hq hcj hh E.pp.p0 φ S e he
  have := half hq hok hpf htw hns hcj huR tf tz E S hG Θ' φ' _ _ (-y) c2 p2 (c3 hΘ) (fun τ x hx => by
    rw [c4] at hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    simp [h0 τ z hz]) (by rw [c1, p1]; exact hn)
  have e1 : ∀ τ, tR (shR (P Θ' τ) (-y)) (P φ' τ) = dualParameter (tR (shR (P Θ τ) y) (P φ τ)) := fun τ => by
    rw [dualParameter_tensor, c4, p4]
    congr 1
    simp only [shR, dualParameter, Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun x _ => ?_
    congr 1
    push_cast; ring
  simp only [e1] at this
  refine OH_congr_of_eq_outside (fun v hv => ?_) this
  have hκ : (κ v)⁻¹ = κ v := by rcases E.ql v (fun h => hv (hG.1 h)) with e | e <;> simp [e.1]
  have hy : ((q v ^ (-y) : ℝ) : ℂ) = ((q v ^ y : ℝ) : ℂ)⁻¹ := by
    rw [Real.rpow_neg (by have := (hq F).1 v; linarith), Complex.ofReal_inv]
  simp only [ArchimedeanConverse.dbl, Multiset.map_add, Multiset.map_map, Function.comp_def, mul_inv, hκ, hy]

end GeneralLinearForms.Proofs₂.GammaPoleCount_th
