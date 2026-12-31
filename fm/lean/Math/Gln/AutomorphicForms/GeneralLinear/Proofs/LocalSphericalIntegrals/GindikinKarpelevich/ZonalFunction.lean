import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GindikinKarpelevich.SectionMeans

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool} {θ : ℤ}

theorem cont_gen {X U G : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace G] [Mul G] [ContinuousMul G]
    (a : U → G) (b : X → G) (w : G) (ha : Continuous a) (hb : Continuous b) : Continuous fun p : X × U => a p.2 * (w * b p.1) := by
  fun_prop

theorem cont_sub {X G : Type} [TopologicalSpace X] [TopologicalSpace G] (s : Set X) (a : X → G) (ha : Continuous a) :
    Continuous fun u : s => a u.1 := ha.comp continuous_subtype_val

theorem gindikin_karpelevich_mean_levi [MeasurableSpace (KO v n)] [BorelSpace (KO v n)] [SecondCountableTopology (KO v n)] (ν : Measure (KO v n))
    [IsProbabilityMeasure ν] (hc : AdelicAnalysis.St_cmp) (hM : AllLeviEmbeddingProperties) (hW : AllWeylElementProperties) (hN : St_nn) (hA : St_act) (hC : St_cont) (hμ : LocalHaarMeasureProperties)
    (hK : LocalSphericalDataStatement) (hI : IwasawaDecompositionLocal) (hS : St_sec) {ε Y : ℂ} (hε : ε ≠ 0) (hY : Y ≠ 0)
    {ωB : GL (Fin n) (kv v) → ℂ} {FB : SpinorGL (kv v) n → ℂ} (hFB : IsSec d θ ε Y ωB FB)
    (hH : Integrable (fun x : RadicalRoot d n → kv v => FB (ww _ n * nn x)) (localProductMeasure v _)) :
    Integrable (fun x : RadicalRoot d n → kv v => ∫ u, FB (lv u.1 * (ww _ n * nn x)) ∂ν) (localProductMeasure v _) ∧
      ∫ x : RadicalRoot d n → kv v, ∫ u, FB (lv u.1 * (ww _ n * nn x)) ∂ν ∂localProductMeasure v _ = ∫ x : RadicalRoot d n → kv v, FB (ww _ n * nn x) ∂localProductMeasure v _ := by
  have : ProperSpace (kv v) := (hμ k v).1
  have : (normalizedLocalHaarMeasure v).IsAddHaarMeasure := (hμ k v).2.1
  have : SigmaFinite (localProductMeasure v (RadicalRoot d n)) := by unfold localProductMeasure; infer_instance
  have hmem : ∀ x : RadicalRoot d n → kv v, ww _ n * nn x ∈ SpinorNormaliser (kv v) n d := fun x =>
    mul_mem ((hW (kv v) n).mem d _) ((hN (kv v) n d).mem x).1
  refine fubini_integral_integral_eq_of_measurePreserving (localProductMeasure v _) ν (fun x u => FB (lv u.1 * (ww _ n * nn x))) (fun x => FB (ww _ n * nn x)) hH ?_ (fun u => act (transposeInverse₃ u.1))
    (fun u => (act_mp hM hN hA hC hμ hK _ (transposeInverse_mem_integralGL₂ hc u.1 u.2)).1) (fun u => (act_mp hM hN hA hC hμ hK _ (transposeInverse_mem_integralGL₂ hc u.1 u.2)).2)
    (fun x u => ?_)
  · have hcF : ContinuousOn FB (SpinorNormaliser (kv v) n d) :=
      (hS k v n d θ ε Y hε hY).2 FB fun g hg κ hκ hk => sec_right hI hK hFB g hg κ hκ hk
    have hφ : Continuous (fun p : (RadicalRoot d n → kv v) × KO v n => lv p.2.1 * (ww _ n * nn p.1)) :=
      cont_gen (fun u : KO v n => lv u.1) nn (ww _ n) (cont_sub _ _ (hC (kv v) n d).1) (hC (kv v) n d).2.1
    have h2 : Continuous (fun p : (RadicalRoot d n → kv v) × KO v n => FB (lv p.2.1 * (ww _ n * nn p.1))) :=
      hcF.comp_continuous hφ fun p => mul_mem ((hM (kv v) n).mem d p.2.1 1).1 (hmem p.1)
    exact h2.aestronglyMeasurable
  · have hk := kap hM hK d θ (transposeInverse₃ u.1) (transposeInverse_mem_integralGL₂ hc u.1 u.2)
    show FB (lv u.1 * (ww _ n * nn x)) = FB (ww _ n * nn (act (transposeInverse₃ u.1) x))
    rw [key hM hW hN]
    exact sec_right hI hK hFB _ (hmem _) _ hk.1 hk.2

theorem residueCard_cpow_ne_zero₅ (hq : NumberFieldPlaces.St_q1) (s : ℂ) : qs v s ≠ 0 := by
  have q0 : (0 : ℝ) < q v := by linarith [(hq k).1 v]
  have qc : (q v : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  unfold qs
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => qc h.1

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_cmp → SpinorGroup.AllLeviEmbeddingProperties → SpinorGroup.AllWeylElementProperties → SpinorGroup.St_nn → SpinorGroup.St_act → SpinorGroup.AllParabolicSubgroupProperties → SpinorGroup.St_cont → LocalHaarMeasureProperties → LocalSphericalDataStatement → IwasawaDecompositionLocal →
    BorelVectorSpherical → ZonalFunctionIntegral → St_sec → GindikinKarpelevichBorel → GindikinKarpelevichZonal := by
  intro hq hc hM hW hN hA hP hC hμ hK hI hB hZ hS hG k _ _ v n d ϖ hϖ
  obtain ⟨κ, hκ, hG⟩ := hG k v n d
  refine ⟨κ, hκ, fun a ha hap => ?_⟩
  obtain ⟨z, rfl⟩ := number a n ha
  have hz : ∀ i, z i ≠ 0 := fun i h =>
    hap (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, h⟩))
  obtain ⟨ωB, hBor, hSph⟩ := hB k v n ϖ z hϖ hz
  obtain ⟨mK, bK, ν, hν, hcK, hsK, hZ⟩ := hZ k v n ϖ hϖ
  have h1 : ωB 1 = 1 := by
    have := hBor 1 (fun _ => 1) 1 uni_one (one_mem _)
    rw [diagonal_const_one₃] at this
    simpa [order_one_eq_zero₂] using this
  obtain ⟨_, hZon⟩ := hZ _ ωB hSph h1
  refine ⟨_, hZon, fun θ ε s hθ hε hs => ?_⟩
  have hε0 : ε ≠ 0 := fun h => by rw [h, norm_zero] at hε; exact zero_ne_one hε
  obtain ⟨FB, hFB⟩ := (hS k v n d θ ε (qs v (s + rh d n)) hε0 (residueCard_cpow_ne_zero₅ hq _)).1 ωB hSph.1
  have hzc : ∀ i, z i * (qs v s / ε) ≠ 0 ∧ ‖z i * (qs v s / ε)‖ < 1 := fun i =>
    ⟨mul_ne_zero (hz i) (div_ne_zero (residueCard_cpow_ne_zero₅ hq _) hε0), by
      rw [← mul_div_assoc, norm_div, hε, div_one]
      exact hs (z i) (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)⟩
  have hGB : HasGindikinKarpelevichIntegral d κ θ (Finset.univ.val.map fun i => z i * (qs v s / ε)) FB :=
    hG θ ε (qs v s / ε) z ωB FB hθ hε0 hzc hBor (by rw [← qs_add_rh_eq_mul_sqrt_zpow hq d s ε hε0]; exact hFB)
  have hm := gindikin_karpelevich_mean_levi ν hc hM hW hN hA hC hμ hK hI hS hε0 (residueCard_cpow_ne_zero₅ hq _) hFB hGB.1
  refine ⟨fun g => ∫ u, FB (lv u.1 * g) ∂ν, sec_mean ν hM hN hP hμ hFB, hm.1, ?_⟩
  rw [Multiset.map_map]
  exact hm.2.trans hGB.2

end GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction
