import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConvolutionEigenspaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ConvolutionEigenfunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem integrable_kernel_mul_translate {M : (Ad k)ˣ} {α : G k m → ℝ} (hK : KernelsHeckeCharacters.Ker M α) {F : G k m → ℂ} (cF : Continuous F) (g : G k m) : Integrable (fun y => (α y : ℂ) * F (g * y)) (Measure.haar : Measure (G k m)) := by
  refine Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp hK.cont).mul (cF.comp (continuous_const.mul continuous_id))) ?_
  exact HasCompactSupport.mul_right (hK.cpt.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp))

theorem kernelConvolution_add {M : (Ad k)ˣ} {α : G k m → ℝ} (hK : KernelsHeckeCharacters.Ker M α) {F F' : G k m → ℂ} (cF : Continuous F) (cF' : Continuous F') : cv α (F + F') = cv α F + cv α F' := by
  funext g
  show ∫ y, (α y : ℂ) * (F (g * y) + F' (g * y)) ∂Measure.haar = _
  simp only [mul_add]
  exact integral_add (integrable_kernel_mul_translate hK cF g) (integrable_kernel_mul_translate hK cF' g)

theorem kernelConvolution_smul (α : G k m → ℝ) (c : ℂ) (F : G k m → ℂ) : cv α (c • F) = c • cv α F := by
  funext g
  show ∫ y, (α y : ℂ) * (c * F (g * y)) ∂Measure.haar = c * ∫ y, (α y : ℂ) * F (g * y) ∂Measure.haar
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)

theorem kernelConvolution_conj (α : G k m → ℝ) (F : G k m → ℂ) (g : G k m) : cv α (fun x => conj (F x)) g = conj (cv α F g) := by
  unfold cv
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun y => by simp)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SmoothVectors₃.LevelEigenspaceClosed → ReductionTheory.St_sl → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.KernelConvolutionProperties → KernelsHeckeCharacters.GodementBound → KernelsHeckeCharacters.St_sa2 → ConverseTheoremPreliminaries.St_hs → ConvolutionEigenspaceExists := by
  intro hb hc _ _ _ _ _ _ _ _ hsp _ hslz cv1 god sa2 hs k _ _ _ m η S a M α w₀ hm hη hz hcard hM hK hIn hL hne
  have C := hc k m
  have fin := (hslz k m hm).1
  have hMu : IsModulus₂ Set.univ M := ⟨hM.1, hM.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
  obtain ⟨⟨V, clV, hV⟩, -⟩ := hsp k m η S Set.univ a M hcard
  obtain ⟨Cg, hg⟩ := god k m M α hm hK
  have zi : ∀ w : AdelicBoundedContinuous k m, In η S a w → IsPositiveScalarInvariant w := fun w hw x g => by rw [hw.2.1, hz, one_mul]
  have bd : ∀ w : AdelicBoundedContinuous k m, In η S a w → ∀ g, ‖cv α w g‖ ≤ max Cg 0 * ∫ x, ‖w x‖ ∂mu0 k m := fun w hw g => by
    have h1 := hg w w.continuous hw.1 (zi w hw) g
    have iw : Integrable w (mu0 k m) := w.integrable _
    rw [← ofReal_integral_norm_eq_lintegral_enorm iw, ← ofReal_norm_eq_enorm] at h1
    have h2 : ENNReal.ofReal Cg * ENNReal.ofReal (∫ x, ‖w x‖ ∂mu0 k m) ≤ ENNReal.ofReal (max Cg 0 * ∫ x, ‖w x‖ ∂mu0 k m) := by
      rw [ENNReal.ofReal_mul (le_max_right _ _)]
      gcongr
      exact le_max_left _ _
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).1 (h1.trans h2)
  have kv : ∀ v ∉ S, ∀ κ ∈ KO v m, Near Set.univ 0 M (finitePlaceEmbedding v κ : G k m) := fun v hv κ hκ =>
    ⟨by rw [(C.jF v κ).1]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => by
      by_cases e : u = v
      · subst e
        rw [(C.jF u κ).2.1, hM.2.2 u hv]
        refine ⟨hκ, fun a b => ?_⟩
        rw [Matrix.sub_apply, sub_eq_add_neg]
        refine GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.norm_add_le_of_le_adicCompletion (hb k) _ _ ((C.ko u κ).1 hκ a b).1 ?_
        rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
      · rw [(C.jF v κ).2.2 u e]; exact ⟨one_mem _, fun a b => by simp⟩⟩
  have cvV : ∀ w : AdelicBoundedContinuous k m, w ∈ V → ∃ w' : AdelicBoundedContinuous k m, ⇑w' = cv α w ∧ w' ∈ V := fun w hw => by
    obtain ⟨iw, lw⟩ := (hV w).1 hw
    obtain ⟨c1, c2, c3, -, -, c6⟩ := cv1 k m M α w hK w.continuous
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (cv α w) c1 _ (bd w iw), rfl, (hV _).2 ⟨⟨c3 iw.1, fun z g => ?_, fun v hv => ⟨(iw.2.2 v hv).1, fun κ hκ g => c2 _ g (kv v hv κ hκ), fun ϖ hϖ i hi g => ?_⟩⟩, c2⟩⟩
    · show ∫ y, (α y : ℂ) * w (blockScalarDiagonal m z * g * y) ∂Measure.haar = η z * ∫ y, (α y : ℂ) * w (g * y) ∂Measure.haar
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by beta_reduce; rw [mul_assoc, iw.2.1]; ring)
    · show hecke v (blockScalarDiagonal i ϖ) (cv α w) g = _ * cv α w g
      rw [← c6 v ϖ hϖ i hi (iw.2.2 v hv).2.1]
      have : hecke v (blockScalarDiagonal i ϖ) ⇑w = ((√(q v) : ℂ) ^ (i * (m - i)) * (a v).esymm i) • ⇑w := funext fun x => (iw.2.2 v hv).2.2 ϖ hϖ i hi x
      rw [this, kernelConvolution_smul]; rfl
  choose Af hAf hAfV using cvV
  let A : V →ₗ[ℂ] V :=
    { toFun := fun w => ⟨Af w.1 w.2, hAfV w.1 w.2⟩
      map_add' := fun x y => Subtype.ext (DFunLike.coe_injective (by
        show ⇑(Af _ _) = ⇑(Af _ _) + ⇑(Af _ _)
        rw [hAf, hAf, hAf, ← kernelConvolution_add hK x.1.continuous y.1.continuous]; rfl))
      map_smul' := fun c x => Subtype.ext (DFunLike.coe_injective (by
        show ⇑(Af _ _) = c • ⇑(Af _ _)
        rw [hAf, hAf, ← kernelConvolution_smul]; rfl)) }
  have hA : ∀ x : V, ⇑(A x).1 = cv α x.1 := fun x => hAf x.1 x.2
  obtain ⟨hfd, hzero⟩ := hs (G k m) (mu0 k m) V A (max Cg 0) clV
    (fun x => (BoundedContinuousFunction.norm_le (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).2 fun g => by
      rw [hA]; exact bd x.1 ((hV _).1 x.2).1 g)
    (fun x y => by
      obtain ⟨ix, -⟩ := (hV _).1 x.2
      obtain ⟨iy, -⟩ := (hV _).1 y.2
      have := (sa2 k m x.1 (star y.1) hm x.1.continuous ix.1.1 (zi _ ix) (x.1.integrable _) (fun γ g hγ => by
        show conj (y.1 _) = conj (y.1 _); rw [iy.1.1 γ g hγ]) (fun t g => by
        show conj (y.1 _) = conj (y.1 _); rw [zi _ iy t g])).2.2 M α hK
      simp only [hA]
      refine this.trans (integral_congr_ae (.of_forall fun g => ?_))
      beta_reduce
      rw [← kernelConvolution_conj]; rfl)
  let x₀ : V := ⟨w₀, (hV _).2 ⟨hIn, hL⟩⟩
  have n3 : A (A (A x₀)) ≠ 0 := fun e => hne (by
    have := congrArg (fun z : V => ⇑z.1) e
    simp only [hA] at this
    exact this)
  obtain ⟨c, hc0, e, he, hne'⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∃ e ∈ Module.End.eigenspace A c, ∫ x, (A x₀).1 x * conj (e.1 x) ∂mu0 k m ≠ 0 := by
    by_contra h
    push Not at h
    exact n3 (hzero (A x₀) h)
  have e0 : e ≠ 0 := fun z => hne' (by rw [z]; simp)
  have := hfd c hc0
  refine ⟨c, (Module.End.eigenspace A c).map V.subtype, hc0, inferInstance, fun z => e0 ?_, fun w => ⟨?_, fun h => ?_⟩⟩
  · have : V.subtype e ∈ (Module.End.eigenspace A c).map V.subtype := Submodule.mem_map_of_mem he
    rw [z, Submodule.mem_bot] at this
    exact Subtype.ext this
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i1, i2⟩ := (hV _).1 x.2
    refine ⟨i1, i2, ?_⟩
    have := Module.End.mem_eigenspace_iff.1 hx
    show cv α x.1 = c • ⇑x.1
    rw [← hA, this]; rfl
  · refine ⟨⟨w, (hV _).2 ⟨h.1, h.2.1⟩⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext (DFunLike.coe_injective ?_)), rfl⟩
    rw [hA]; exact h.2.2

end GeneralLinearForms.Proofs₂.ConvolutionEigenfunction
