import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.CompactDirections
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma smul_mk (X : Setup K N) (g : FiniteAdelicGeneralLinear₂ K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    g • q = (QuotientGroup.mk (g * q.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

lemma ker_zero_left (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.ker x x' l 0 β = 0 := by
  unfold Setup.ker
  simp

lemma ker_zero_right (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) :
    X.ker x x' l α 0 = 0 := by
  have h := ker_add X x x' l α 0 0
  rw [add_zero] at h
  linear_combination -h

lemma back (X : Setup K N) {n : ℕ} (η : X.ValuedDifferentialForm n) (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N))
    (hsupp : ∀ x ∈ X.cone, ∀ a, η x a ≠ 0 → ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U,
      x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u)
    (hCc : C ⊆ X.cone) (z : X.Z) (hz : z.1 ∈ X.cone) (hne : η z.1 z.2.out ≠ 0) :
    ∃ g : GL (Fin N) K, (X.act g z.1, iK K N g • z.2) ∈ Ray X (dir X '' C) A := by
  obtain ⟨g, r, hr, x0, hx0, a0, ha0, u, hu, hx, ha⟩ := hsupp z.1 hz z.2.out hne
  have h1 : X.act g⁻¹ z.1 = r • x0 := by
    rw [hx, ← ArtinGaloisProofs.z6quo.coneActionLinear_apply, LinearMap.map_smul, ArtinGaloisProofs.z6quo.coneActionLinear_apply, ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel,
      ArtinGaloisProofs.z6quo.act_one]
  refine ⟨g⁻¹, ?_, ?_, ?_⟩
  · show X.act g⁻¹ z.1 ∈ X.cone
    rw [h1]; exact cone_smul X (hCc hx0) hr
  · show dir X (X.act g⁻¹ z.1) ∈ _
    rw [h1, dir_smul X x0 hr]; exact ⟨x0, hx0, rfl⟩
  · show iK K N g⁻¹ • z.2 ∈ _
    refine ⟨a0, Finset.mem_coe.2 ha0, ?_⟩
    rw [smul_mk, ha, QuotientGroup.eq, map_inv]
    have e : a0⁻¹ * ((iK K N g)⁻¹ * (iK K N g * a0 * u)) = u := by group
    rw [e]; exact hu

lemma m_T (hM : ConeModulusInvariance) (hA : AdelicDetProperties) (X : Setup K N) (g : GL (Fin N) K) (z : X.Z) (hz : z.1 ∈ X.cone) :
    X.m (X.act g z.1, iK K N g • z.2) = X.m z := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * z.2.out)
  unfold Setup.m
  show X.detProduct₂ (X.act g z.1) * Setup.adet (iK K N g • z.2).out = X.detProduct₂ z.1 * Setup.adet z.2.out
  rw [smul_mk, hu, (hA K N X).2.1, (hA K N X).2.2 u u.2, mul_one]
  exact (hM K N X g z.1 z.2.out hz).2

lemma wt_mul (l g : GL (Fin N) K) : (|Algebra.norm ℚ (l * g).val.det| ^ N : ℚ) =
    |Algebra.norm ℚ l.val.det| ^ N * |Algebra.norm ℚ g.val.det| ^ N := by
  rw [Units.val_mul, det_mul, map_mul, abs_mul, mul_pow]

lemma wtE (x : ℚ) : ‖((|x| ^ N : ℚ) : ℂ)‖ₑ = ENNReal.ofReal (|(x : ℚ)| ^ N) := by
  rw [← ofReal_norm, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Rat.cast_pow]

lemma term_T (hD : Dens) (hM : ConeModulusInvariance) (hA : AdelicDetProperties) (X : Setup K N) {φ : Setup.Test (K := K) (N := N)}
    (hφ : X.IsTest φ) (η' : X.ValuedDifferentialForm X.q') {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (s : ℂ) (z : X.Z)
    (hz : z.1 ∈ X.cone) (z'' : X.Z) (hz'' : z''.1 ∈ X.cone) (g l : GL (Fin N) K) :
    term X φ η' η s (l * g) (z, z'') = ((|Algebra.norm ℚ g.val.det| ^ N : ℚ) : ℂ) *
      term X φ η' η s l (z, (X.act g z''.1, iK K N g • z''.2)) := by
  have hT : (X.act g z''.1, iK K N g • z''.2).1 ∈ X.cone := ArtinGaloisProofs.z6quo.act_cone X g hz''
  have hA1 := termA hD hM X (φ := φ) (η' := η') hη s z hz z'' hz'' (l * g)
  have hA2 := termA hD hM X (φ := φ) (η' := η') hη s z hz _ hT l
  rw [← hA1, ← hA2, weight_eq, weight_eq]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * z''.2.out)
  have e1 : X.act l (X.act g z''.1) = X.act (l * g) z''.1 := (ArtinGaloisProofs.z6quo.act_mul X l g _).symm
  have e2 : (iK K N g • z''.2).out = iK K N g * z''.2.out * u := by rw [smul_mk, hu]
  have e3 : iK K N l * (iK K N g * z''.2.out * (u : FiniteAdelicGeneralLinear₂ K N)) = (iK K N (l * g) * z''.2.out) * u := by
    rw [map_mul]; group
  dsimp only
  rw [e1, e2, e3, Fz_U hA X hφ η' hη s z _ _ u u.2, wt_mul]
  push_cast
  ring

lemma inv2 (hD : Dens) (hM : ConeModulusInvariance) (hA : AdelicDetProperties) (X : Setup K N) {φ : Setup.Test (K := K) (N := N)}
    (hφ : X.IsTest φ) (η' : X.ValuedDifferentialForm X.q') {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (s : ℂ) (z z'' : X.Z)
    (hz'' : z''.1 ∈ X.cone) (g : GL (Fin N) K) :
    ENNReal.ofReal (|(Algebra.norm ℚ g.val.det : ℚ)| ^ N) * TruncatedTermNormSum X φ η' η s (z, (X.act g z''.1, iK K N g • z''.2)) =
      TruncatedTermNormSum X φ η' η s (z, z'') := by
  by_cases hz : z.1 ∈ X.cone
  · have hT := ArtinGaloisProofs.z6quo.act_cone X g hz''
    rw [compactDirections_Sp_eq X φ η' η s (z, (X.act g z''.1, iK K N g • z''.2)) ⟨hz, hT⟩, compactDirections_Sp_eq X φ η' η s (z, z'') ⟨hz, hz''⟩, ← ENNReal.tsum_mul_left]
    conv_rhs => rw [← (Equiv.mulRight g).tsum_eq]
    refine tsum_congr fun l => ?_
    rw [Equiv.coe_mulRight, term_T hD hM hA X hφ η' hη s z hz z'' hz'' g l, enorm_mul, wtE]
  · rw [compactDirections_Sp_zero X φ η' η s (z, (X.act g z''.1, iK K N g • z''.2)) (fun h => hz h.1),
      compactDirections_Sp_zero X φ η' η s (z, z'') (fun h => hz h.1), mul_zero]

lemma dir_meas (X : Setup K N) : Measurable (dir X) := by
  have h : dir X = fun x : X.H => fun σ a b => ‖x‖⁻¹ * x σ a b := rfl
  rw [h]
  refine CompatibilityTheory.measurable_pi_lambda _ fun σ => CompatibilityTheory.measurable_pi_lambda _ fun a => CompatibilityTheory.measurable_pi_lambda _ fun b => ?_
  exact measurable_norm.inv.mul ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_pi_apply σ)))

lemma ray_meas (X : Setup K N) {C : Set X.H} (hC : IsClosed C) (A : Finset (FiniteAdelicGeneralLinear₂ K N)) :
    MeasurableSet (Ray X C A) := by
  have hS : MeasurableSet (((QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A : Set (FiniteAdelicGeneralLinear₂ K N)))) :=
    MeasurableSpace.measurableSet_top
  exact (measurable_fst (coneMeas_proof X)).inter
    ((hC.measurableSet.preimage ((dir_meas X).comp measurable_fst)).inter (measurable_snd hS))

lemma measurableSet_Mset (X : Setup K N) (hc : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) : MeasurableSet (DeterminantSlab₃ X) :=
  (m_meas X hc) measurableSet_Icc

end ArtinGaloisProofs.ThetaIntegralUnfolding
