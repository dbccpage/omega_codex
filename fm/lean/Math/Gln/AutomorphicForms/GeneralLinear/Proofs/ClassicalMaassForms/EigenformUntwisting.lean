import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenformUntwisting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms

lemma map_mul_cpow_untwist (x : ℝ) (hx : 0 < x) (u : ℝ) (a : Multiset ℂ) :
    (a.map (· * (x : ℂ) ^ (-(u * I)))).map (· * (x : ℂ) ^ (-(((-u : ℝ) : ℂ) * I))) = a := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id a]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, id]
  rw [mul_assoc, ← cpow_add _ _ hx']
  simp

lemma finite_norm_component_ne_one {k : Type} [Field k] [NumberField k] (hb : AdelicAnalysis.AdeleComponentProperties k) (M : (Ad k)ˣ) :
    {v : Pl k | ‖pv v M.val‖ ≠ 1}.Finite := by
  have h1 := hb.ae M.val
  have h2 := hb.ae (M⁻¹).val
  have h := h1.and h2
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun v hv hc => hv ?_
  obtain ⟨c1, c2⟩ := hc
  have e : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (pv v M.val), norm_nonneg (pv v (M⁻¹).val)]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cusp → NumberFieldPlaces.St_q1 → GodementJacquet.St_orth → St_Etw → TwistFixedByPositiveScalars → GoodSpaceTwist → ExistsKernelOfUnitLevel → GoodSpaceContainsCuspForm → GoodSpaceContainsEigenform := by
  intro hbas _ _ hcusp hq horth hEtw hEtwZ hEgtw hElv0 hEnon k _ _ _ f T a P w hP hw hwP hsat
  obtain ⟨u, hZ⟩ := hEtwZ k f
  obtain ⟨tc, tn, _, _, tcu, _, tsat⟩ := hEtw k f.n u f.φ
  obtain ⟨C, hC⟩ := f.cusp.bdd
  let w' : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup (tw u f.φ) (tc f.cusp.cont) C (fun g => (tn g).trans_le (hC g))
  have hw' : (⇑w' : G k f.n → ℂ) = tw u f.φ := rfl
  obtain ⟨P', hP', hPP⟩ := hEgtw k f.n P u hP
  have hw'P : w' ∈ P' := (hPP w w' (by rw [hw', hw])).2 hwP
  have hCu : IsCuspidalFunction₂ (⇑w' : G k f.n → ℂ) := tcu ((hcusp k f.n f.φ).1 f.cusp)
  have hFx : FxT T (⇑w' : G k f.n → ℂ) := fun v hv => (tsat v _ (hsat v hv)).2.1
  obtain ⟨g₁, hg₁⟩ : ∃ g, f.φ g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact f.cusp.ne (funext hc)
  have hg₁' : w' g₁ ≠ 0 := by
    rw [← norm_ne_zero_iff]
    change ‖tw u f.φ g₁‖ ≠ 0
    rw [tn, norm_ne_zero_iff]; exact hg₁
  obtain ⟨M, α, hMd, hMT, hKer, hcv⟩ := hElv0 k f.n T w' g₁ w'.continuous hFx hg₁'
  obtain ⟨g₀, hg₀P, hVM, hg₀c, hg₀S, hip⟩ := hEnon k f.n P' w' M α f.pos hP' hw'P hCu hZ hMd hKer hcv
  obtain ⟨sc, sn, sinv, scf, _, slev, ssat⟩ := hEtw k f.n (-u) g₀
  rw [neg_neg] at sinv
  obtain ⟨C₀, hC₀⟩ := hg₀c.bdd
  let w₁ : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup (tw (-u) g₀) (sc g₀.continuous) C₀ (fun g => (sn g).trans_le (hC₀ g))
  have hw₁ : (⇑w₁ : G k f.n → ℂ) = tw (-u) g₀ := rfl
  have hw₁P : w₁ ∈ P := (hPP w₁ g₀ (by rw [hw₁, sinv])).1 hg₀P
  let S : Finset (Pl k) := (finite_norm_component_ne_one (hbas k) M).toFinset
  have hS : ∀ v, v ∉ S ↔ ‖pv v M.val‖ = 1 := fun v => by simp [S]
  let b : Pl k → Multiset ℂ := fun v => if h : ‖pv v M.val‖ = 1 then ((hg₀S v h).choose).map (· * (q v : ℂ) ^ (-(((-u : ℝ) : ℂ) * I))) else 0
  have hb : ∀ v, v ∉ S → Sat v (tw (-u) g₀) (b v) := fun v hv => by
    have h := (hS v).1 hv
    simp only [b, dif_pos h]
    exact ssat v _ (hg₀S v h).choose_spec
  refine ⟨w₁, scf hg₀c, S, b, M, u, hw₁P, ?_, hb, ?_, hMd, slev M hVM.2.2, hZ, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvT
    exact ((hS v).2 (hMT v hvT)) hv
  · intro v hv
    have h := hMT v hv
    have e : (a v).map (· * (q v : ℂ) ^ (-(u * I))) = (hg₀S v h).choose := by
      by_contra hne
      exact hip (horth k f.n w' g₀ v _ _ f.pos ⟨w'.continuous, ⟨C, fun g => (tn g).trans_le (hC g)⟩, hCu.1, hZ⟩
        ⟨g₀.continuous, ⟨C₀, hC₀⟩, hVM.1.1, hVM.2.1⟩ (tsat v _ (hsat v hv)) (hg₀S v h).choose_spec hne)
    simp only [b, dif_pos h]
    rw [← e]
    exact map_mul_cpow_untwist (q v) (by linarith [(hq k).1 v]) u (a v)
  · rw [hw₁, sinv]; exact hVM.2.1
  · rw [hw₁, sinv]; exact hip

end GeneralLinearForms.Proofs₂.EigenformUntwisting
