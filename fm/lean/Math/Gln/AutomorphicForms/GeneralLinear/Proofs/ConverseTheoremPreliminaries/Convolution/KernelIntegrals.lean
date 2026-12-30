import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.Coefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionRules
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem integrable_kernel_mul_translate₂ {α : G k m → ℝ} {F : G k m → ℂ} (hα : Continuous α) (hc : HasCompactSupport α) (hF : Continuous F) (g : G k m) :
    Integrable (fun y => (α y : ℂ) * F (g * y)) (Measure.haar : Measure (G k m)) := by
  refine Continuous.integrable_of_hasCompactSupport ((continuous_ofReal.comp hα).mul (hF.comp (continuous_const.mul continuous_id))) ?_
  exact (hc.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero).mul_right

theorem continuous_convolution_kernel {α : G k m → ℝ} {F : G k m → ℂ} (hα : Continuous α) (hc : HasCompactSupport α) (hF : Continuous F) :
    Continuous (cv α F) := by
  have e : cv α F = fun g => ∫ y in tsupport α, (α y : ℂ) * F (g * y) ∂Measure.haar := funext fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy]; simp).symm
  rw [e]
  exact continuous_parametric_integral_of_continuous
    ((continuous_ofReal.comp (hα.comp continuous_snd)).mul (hF.comp (continuous_fst.mul continuous_snd))) hc

theorem fubini_average_integral_swap₂ (hb : St_base) {ι : Type} [Fintype ι] (H : (ι → Ad k) → G k m → ℂ) (hH : Continuous H.uncurry) (K : Set (G k m))
    (hK : IsCompact K) (h0 : ∀ x y, y ∉ K → H x y = 0) :
    avg (fun x => ∫ y, H x y ∂(Measure.haar : Measure (G k m))) = ∫ y, avg (fun x => H x y) ∂(Measure.haar : Measure (G k m)) := by
  have := (hb.avg k ι).haar
  obtain ⟨R, hR⟩ := (hb.sa k).2.2.1
  have hKx : IsCompact (Set.univ.pi fun _ : ι => box (k := k) R) := isCompact_univ_pi fun _ => hb.box k R
  have h1 : IntegrableOn H.uncurry ((Set.univ.pi fun _ : ι => box (k := k) R) ×ˢ K) ((muP k ι).prod Measure.haar) :=
    hH.continuousOn.integrableOn_compact (hKx.prod hK)
  have h2 : IntegrableOn H.uncurry ((Set.univ.pi fun _ : ι => D0 k) ×ˢ K) ((muP k ι).prod Measure.haar) :=
    h1.mono_set (Set.prod_mono (Set.pi_mono fun _ _ => hR) subset_rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at h2
  have h3 : IntegrableOn H.uncurry (Set.univ ×ˢ K) (((muP k ι).restrict (Set.univ.pi fun _ : ι => D0 k)).prod Measure.haar) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]; exact h2
  have h4 : Integrable H.uncurry (((muP k ι).restrict (Set.univ.pi fun _ : ι => D0 k)).prod Measure.haar) := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h3
    rintro ⟨x, y⟩ hxy
    refine ⟨Set.mem_univ _, by_contra fun hy => hxy (h0 x y hy)⟩
  unfold avg
  exact integral_integral_swap h4

theorem orbit_finite (hcos : St_cos) {v : Pl k} {i : ℕ} (hi : i ≤ m) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    (MulAction.orbit (KO v m) ((blockScalarDiagonal i ϖ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).Finite := by
  obtain ⟨U, _, hU2⟩ := hcos k v m i ϖ hϖ hi
  rw [← hU2.image_eq]
  apply Set.Finite.image
  apply Set.Finite.subset ((Set.finite_univ (α := Finset (Fin m))).prod
      (Set.finite_iUnion (fun I : Finset (Fin m) => (U I).finite_toSet)))
  rintro ⟨I, u⟩ ⟨_, hu⟩
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨I, hu⟩⟩

omit [AdeleTopologyProperties k] in
theorem hecke_pt (Cm : AdelicGLComponentProperties k m) (v : Pl k) (t : GL (Fin m) (v.adicCompletion k)) (F : G k m → ℂ)
    (hh : ∀ x ∈ KO v m, ∀ g, hecke v t F (g * finitePlaceEmbedding v x) = hecke v t F g) (hF : ∀ x ∈ KO v m, ∀ g, F (g * finitePlaceEmbedding v x) = F g)
    (y : G k m) (hy : gv v y ∈ KO v m) (g : G k m) :
    hecke v t F (g * y) = ∑ᶠ h ∈ MulAction.orbit (KO v m) (t : _ ⧸ KO v m), F (g * finitePlaceEmbedding v h.out * y) := by
  obtain ⟨y', hy'⟩ : ∃ y' : G k m, y' = y * (finitePlaceEmbedding v (gv v y))⁻¹ := ⟨_, rfl⟩
  have e : y = y' * finitePlaceEmbedding v (gv v y) := by rw [hy', inv_mul_cancel_right]
  have hv : gv v y' = 1 := by rw [hy', map_mul, map_inv, (Cm.jF v _).2.1, mul_inv_cancel]
  have comm : ∀ h, y' * finitePlaceEmbedding v h = finitePlaceEmbedding v h * y' := by
    intro h
    refine Cm.ext _ _ ?_ fun w => ?_
    · rw [map_mul, map_mul, (Cm.jF v h).1, mul_one, one_mul]
    · rw [map_mul, map_mul]
      by_cases hw : w = v
      · subst hw; rw [hv, mul_one, one_mul]
      · rw [(Cm.jF v h).2.2 w hw, mul_one, one_mul]
  have e1 : hecke v t F (g * y) = hecke v t F (g * y') := by
    conv_lhs => rw [e, ← mul_assoc]
    exact hh _ hy _
  rw [e1]
  unfold hecke
  refine finsum_congr fun h => finsum_congr fun _ => ?_
  conv_rhs => rw [e, ← mul_assoc, hF _ hy, mul_assoc, ← comm, ← mul_assoc]

end GeneralLinearForms.Proofs₂.KernelConvolutionRules
