import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.DualForm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_th
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount GeneralLinearForms.Proofs₂.GammaPoleCount_main GeneralLinearForms.Proofs₂.VanishingOrderOfProducts

variable {k : Type} [Field k] [NumberField k]

theorem multiset_map_finset_sum₂₉ {α β ι : Type} (T : Finset ι) (a : ι → Multiset α) (f : α → β) : (∑ i ∈ T, a i).map f = ∑ i ∈ T, (a i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) a T

theorem rank (hq : NumberFieldPlaces.St_q1) (hok : RankinSelbergIntegrals.St_ok0) (hpf : PairGroupings.CuspidalPairFactorData) (htw : ArchimedeanParameters.TwistedFormSatakeParameters) (hcj : TwistsAndConjugates.ConjugateFormExists) (S : Finset (Pl k)) (Θ φ : Form k) (t e : Sys k) (ht : Par Θ S t) (he : Par φ S e) (hn : Θ.n < φ.n)
    {ι : Type} [Fintype ι] (f : ι → Form k) (g : ι → Sys k) (hg : ∀ i, Par (f i) S (g i)) (hs : ∀ v ∉ S, ten (t v) (e v) = ∑ i, g i v) (i₀ : ι) : (f i₀).n ≠ 1 := by
  intro h1
  have := (hq k).2.1
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨χ, hχ⟩ := hcj k (f i₀)
  have hw : ∀ v, ∃ w : ℂ, v ∉ S → (g i₀ v).map conj = {w} := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨w, hw⟩ := Multiset.card_eq_one.1 (show ((g i₀ v).map conj).card = 1 by rw [Multiset.card_map, (hg i₀ v hv).1, h1])
      exact ⟨w, fun _ => hw⟩
  choose w hw using hw
  have pχ : Par χ S (SatakeSystemBackground.ch w) := fun v hv => by
    show Sat v χ.φ {w v}
    rw [← hw v hv]; exact hχ v _ (hg i₀ v hv)
  obtain ⟨φ', p1, p2⟩ := htw k φ χ (by rw [← (pχ v₀ hv₀).1]; simp [SatakeSystemBackground.ch])
  obtain ⟨H₀, d₀, E₀⟩ := exists_holomorphic_partialL_of_rank_lt hq hok hpf Θ φ' S t (fun v => (e v).map (· * w v)) ht (fun v hv => p2 v _ _ (he v hv) (pχ v hv)) (by rw [p1]; exact hn)
  choose H u m hP using fun i => hpf satakeSystemTheory hok k S (g i) (SatakeSystemBackground.ch w) ⟨f i, hg i⟩ ⟨χ, pχ⟩
  have E₁ := euler_congr (γ' := fun v => ten (t v) ((e v).map (· * w v))) (fun v hv => by
    rw [tensor_comm_multiset (t v), multisetTensor_map_mul_left, tensor_comm_multiset (e v), hs v hv, multiset_map_finset_sum₂₉]
    exact Finset.sum_congr rfl fun i _ => by simp only [SatakeSystemBackground.ten, SatakeSystemBackground.ch, Multiset.map_singleton, Multiset.bind_singleton]) (euler_prod S _ _ fun i => (hP i).1.2.2)
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have a1 : DifferentiableOn ℂ (fun s => H₀ s * ∏ i, (s - 1 - u i * I) ^ m i) {s | 0 < s.re} :=
    d₀.mul (Differentiable.fun_finsetProd fun j _ => by fun_prop).differentiableOn
  have a2 : DifferentiableOn ℂ (fun s => ∏ i, H i s) {s | 0 < s.re} := DifferentiableOn.fun_finsetProd fun j _ => (hP j).1.2.1
  have := (a1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (a2.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 3) (by simp) (by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 : ℝ) < (3 : ℂ).re by simp; norm_num)] with z hz
    rw [(E₀ z hz).unique (E₁ z hz)]
    beta_reduce
    rw [Finset.prod_div_distrib, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (lin_ne _ _ (by intro h; rw [h] at hz; norm_num at hz))) (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by simp)
  obtain ⟨m1, u0⟩ := (hP i₀).2.1.2 fun v hv => (hw v hv).symm
  refine Finset.prod_ne_zero_iff.2 (fun i _ => (hP i).2.2 1 (by simp)) (this.symm.trans ?_)
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [m1, u0]))

theorem poleCount_shift (a : ArchimedeanParameterMultiset) (y : ℝ) (s : ℂ) : ArchimedeanConverse.pc (shR a y) s = ArchimedeanConverse.pc a (s - y) := by
  unfold ArchimedeanConverse.pc lR shR
  simp only [Multiset.map_map, Function.comp_def, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  rw [show s + (((|x.1| : ℤ) : ℂ) / 2 + (x.2 - y)) = s - y + (((|x.1| : ℤ) : ℂ) / 2 + x.2) by ring]

theorem poleCount_finset_sum {ι : Type} (T : Finset ι) (a : ι → ArchimedeanParameterMultiset) (s : ℂ) : ArchimedeanConverse.pc (∑ i ∈ T, a i) s = ∑ i ∈ T, ArchimedeanConverse.pc (a i) s := by
  induction T using Finset.induction_on with
  | empty => simp [ArchimedeanConverse.pc, lR]
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [ArchimedeanConverse.pc, lR]

theorem eul_sh (v : Pl k) (hq : 2 ≤ q v) (a : Multiset ℂ) (y : ℝ) (s : ℂ) : eulerFactorPolynomial (a.map (· * ((q v ^ y : ℝ) : ℂ))) (qs v s) = eulerFactorPolynomial a (qs v (s - y)) := by
  have h0 : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q v ≠ 0)
  have : ((q v ^ y : ℝ) : ℂ) * qs v s = qs v (s - y) := by
    unfold qs
    rw [Complex.ofReal_cpow (by linarith), ← Complex.cpow_add _ _ h0]; congr 1; ring
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp_def, mul_assoc, this]

end GeneralLinearForms.Proofs₂.GammaPoleCount_th
