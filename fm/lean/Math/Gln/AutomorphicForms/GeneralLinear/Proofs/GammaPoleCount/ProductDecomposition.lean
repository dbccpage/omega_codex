import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.LinearFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_main
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount
open GeneralLinearForms.Proofs₂.VanishingOrderOfProducts

theorem tensor_comm_multiset (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => mul_comm _ _

theorem tensorMultiset_map_inv (a b : Multiset ℂ) : (ten a b).map (·⁻¹) = ten (a.map (·⁻¹)) (b.map (·⁻¹)) := by
  simp only [ten, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, mul_inv]

theorem card_tensorMultiset₂ (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  simp [ten, Multiset.card_bind, Function.comp_def]

theorem tensorMultiset_sum_left {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (b : Multiset ℂ) : ten (∑ i ∈ s, a i) b = ∑ i ∈ s, ten (a i) b := by
  rw [tensor_comm_multiset, multisetTensor_finset_sum]
  exact Finset.sum_congr rfl fun _ _ => tensor_comm_multiset _ _

theorem ordersOn {J : Type} [Fintype J] (Λ : ℂ → ℂ) (H : J → ℂ → ℂ) (u : J → ℝ) (hΛ : DifferentiableOn ℂ Λ {s | 0 < s.re})
    (hH : ∀ j, DifferentiableOn ℂ (H j) {s | 0 < s.re}) (h : ∀ s : ℂ, 2 < s.re → Λ s = ∏ j, H j s / (s - 1 - u j * I))
    (s₁ : ℂ) (h0 : 0 < s₁.re) (h1 : s₁.re < 1) : ∑ j, analyticOrderAt (H j) s₁ ≤ analyticOrderAt Λ s₁ := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hl : ∀ j, Differentiable ℂ fun s : ℂ => s - 1 - u j * I := fun j => by fun_prop
  set f : ℂ → ℂ := fun s => Λ s * ∏ j, (s - 1 - u j * I) with hf
  set g : ℂ → ℂ := fun s => ∏ j, H j s with hg
  have hfd : DifferentiableOn ℂ f {s | 0 < s.re} := hΛ.mul (Differentiable.fun_finsetProd fun j _ => hl j).differentiableOn
  have hgd : DifferentiableOn ℂ g {s | 0 < s.re} := DifferentiableOn.fun_finsetProd fun j _ => hH j
  have hz0U : (3 : ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0 : ℝ) < (3 : ℂ).re
    norm_num
  have hev : f =ᶠ[𝓝 3] g := by
    have hV : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hzV : (3 : ℂ) ∈ {s : ℂ | 2 < s.re} := by
      show (2 : ℝ) < (3 : ℂ).re
      norm_num
    filter_upwards [hV.mem_nhds hzV] with s hs
    have hs2 : (1 : ℝ) < s.re := lt_trans one_lt_two hs
    simp only [hf, hg]
    rw [h s hs, Finset.prod_div_distrib, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun j _ => lin_ne _ _ hs2.ne'
  have heq := (hfd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hgd.analyticOnNhd hU) hUc hz0U hev
  have hev1 : f =ᶠ[𝓝 s₁] g := by
    filter_upwards [hU.mem_nhds h0] with s hs using heq hs
  have hord := analyticOrderAt_congr hev1
  have hA : ∀ j, AnalyticAt ℂ (H j) s₁ := fun j => (hH j).analyticAt (hU.mem_nhds h0)
  have hL : ∀ j, AnalyticAt ℂ (fun s : ℂ => s - 1 - u j * I) s₁ := fun j => (hl j).analyticAt s₁
  obtain ⟨a1, a2⟩ := order_prod Finset.univ H s₁ fun j _ => hA j
  obtain ⟨b1, b2⟩ := order_prod Finset.univ (fun j (s : ℂ) => s - 1 - u j * I) s₁ fun j _ => hL j
  have b3 : ∑ j, analyticOrderAt (fun s : ℂ => s - 1 - u j * I) s₁ = 0 :=
    Finset.sum_eq_zero fun j _ => ((hL j).analyticOrderAt_eq_zero).2 (lin_ne _ _ h1.ne)
  have e1 : analyticOrderAt f s₁ = analyticOrderAt Λ s₁ := by
    have := analyticOrderAt_mul (hΛ.analyticAt (hU.mem_nhds h0)) b1
    rw [b2, b3, add_zero] at this
    exact this
  rw [← e1, hord, ← a2]

theorem placesOver_of_compatible_placeSets {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {N : ℕ} {S : Finset (Pl F)} {S' : Finset (Pl K)}
    (h : ArePlacesDividing N S S') : Over S S' := by
  intro w
  rw [h.2.2.2.2 w, h.2.2.2.1]
  show _ ↔ algebraMap (𝓞 F) (𝓞 K) (N : 𝓞 F) ∈ w.asIdeal
  rw [map_natCast]

variable {k : Type} [Field k] [NumberField k]

theorem ev_off (S : Finset (Pl k)) : ∀ᶠ v : Pl k in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite

theorem eig {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : Eigen f := (ev_off S).mono fun v hv => ⟨a v, h v hv⟩

theorem syP [IsTotallyReal k] {P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)} (h : ArchimedeanParameterAssignment P) (f : Form k) (τ : k →+* ℂ) (hf : Eigen f) : IsSignSymmetricList (P f τ) := by
  have := (h.re f τ hf).2.2.1
  rwa [ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ)] at this

theorem split (Y : RealIsobaricSum k) (S : Finset (Pl k)) (a : Sys k) (h : ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (a v)) (hx : ∀ i, Y.x i = 0) :
    ∃ b : Fin Y.r → Sys k, (∀ i, Par (Y.f i) S (b i)) ∧ ∀ v ∉ S, a v = ∑ i, b i v := by
  choose β h1 h2 using h
  refine ⟨fun i v => if hv : v ∉ S then β v hv i else 0, fun i v hv => ?_, fun v hv => ?_⟩
  · simp only [hv, not_false_eq_true, dif_pos]; exact h1 v hv i
  · simp only [hv, not_false_eq_true, dif_pos]
    rw [h2 v hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hx i]

theorem reach (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : Reach F := fun _ h _ => h F (Or.inl inferInstance)

theorem lift {F K : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (hL : PrimeBaseChange) (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) Φ π P N (S : Finset (Pl F)) (S' : Finset (Pl K)) (h2 : Module.finrank F K = 2) (hP : ArchimedeanParameters.PP (K := K) A volume Φ π P)
    (hN : ArePlacesDividing N S S') (f : Form F) (a : Sys F) (hf : Par f S a) :
    ∃ (D : RealIsobaricSum K) (α : Fin D.r → Sys K), (∀ i, Par (D.f i) S' (α i)) ∧ (∀ w ∉ S', (a (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = ∑ i, α i w) ∧
      ∀ τ, P f τ = ∑ i, Φ (D.f i) (π τ) := by
  obtain ⟨D, hD⟩ := hL F K N S S' (reach F) (by rw [h2]; exact Nat.prime_two) hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2 f a hf
  have hO := placesOver_of_compatible_placeSets hN
  obtain ⟨hu, hΦ⟩ := hP.lift f D (eig hf) (by
    filter_upwards [ev_off S'] with w hw
    exact ⟨_, hf _ (fun h => hw ((hO w).2 h)), hD w hw⟩)
  obtain ⟨α, h1, h2⟩ := split D S' _ hD hu
  exact ⟨D, α, h1, h2, hΦ⟩

theorem prodF [IsTotallyReal k] (h0 : LiftsAndProducts) (hns : WhittakerExponentBound.TemperedWeakProductHasNoShifts) (N : ℕ) (S : Finset (Pl k))
    (hN : N ≠ 0) (hS : ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) (d e : Form k) (ad ae : Sys k) (hd : Par d S ad) (he : Par e S ae) (ht : d.IsTemperedAtAlmostAllPlaces) :
    ∃ (Y : RealIsobaricSum k) (b : Fin Y.r → Sys k), (∀ i, Par (Y.f i) S (b i)) ∧ ∀ v ∉ S, ten (ad v) (ae v) = ∑ i, b i v := by
  obtain ⟨Y, hY⟩ := (h0 k).2 (reach k) S ⟨N, hN, Or.inl inferInstance, hS⟩ d e ad ae hd he
  have hx := hns k e d Y ht (by
    filter_upwards [ev_off S] with v hv
    exact ⟨_, _, he v hv, hd v hv, tensor_comm_multiset (ad v) (ae v) ▸ hY v hv⟩)
  exact ⟨Y, split Y S _ hY hx⟩

end GeneralLinearForms.Proofs₂.GammaPoleCount_main
