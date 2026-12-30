import Gln.Functoriality.TensorProducts.RelationToCuspForms.InvariantBumps
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.La
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc)
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem ne_of_near {κ h : Fn 𝕜 n} (h0 : h 1 ≠ 0) (hb : ‖RightConvolution₅ κ h 1 - h 1‖ ≤ ‖h 1‖ / 2) : RightConvolution₅ κ h 1 ≠ 0 := fun z => by
  rw [z, zero_sub, norm_neg] at hb
  have := norm_pos_iff.2 h0
  linarith
theorem near_set {h : Fn 𝕜 n} (hc : Continuous h) (h0 : h 1 ≠ 0) :
    {x : G 𝕜 n | ‖h x - h 1‖ ≤ ‖h 1‖ / 2} ∈ 𝓝 (1 : G 𝕜 n) :=
  ((hc.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by have := norm_pos_iff.2 h0; positivity)
theorem lFin_add {p q : MaximalCompactGL 𝕜 n → ℂ} (hp : SymplecticTransfer.E5.IsLeftFinite p) (hq : SymplecticTransfer.E5.IsLeftFinite q) : SymplecticTransfer.E5.IsLeftFinite (p + q) := by
  unfold SymplecticTransfer.E5.IsLeftFinite at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun k0 : MaximalCompactGL 𝕜 n => fun k => p (k0 * k)) ⊔
    Submodule.span ℂ (Set.range fun k0 : MaximalCompactGL 𝕜 n => fun k => q (k0 * k))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k0, rfl⟩
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨k0, rfl⟩) (Submodule.subset_span ⟨k0, rfl⟩)
def ContinuousFunctionSubmodule₄ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Submodule ℂ (Fn 𝕜 n) where
  carrier := {w | Continuous w}
  add_mem' a b := a.add b
  zero_mem' := continuous_const
  smul_mem' c _ a := continuous_const.mul a
def RestrictedRightConvolution {κ : Fn 𝕜 n} (hκ : Cc κ) : ContinuousFunctionSubmodule₄ 𝕜 n →ₗ[ℂ] (MaximalCompactGL 𝕜 n → ℂ) where
  toFun w x := RightConvolution₅ κ w.1 x.1
  map_add' w w' := funext fun x => by
    have i : ∀ v : ContinuousFunctionSubmodule₄ 𝕜 n, Integrable (fun y => κ y * v.1 (x.1 * y)) (μG 𝕜 n) := fun v =>
      (hκ.1.mul (v.2.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hκ.2.mul_right
    simp only [RightConvolution₅, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (i w) (i w')
  map_smul' c w := funext fun x => by
    simp only [RightConvolution₅, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, integral_const_mul]
end FontaineMazurTheory.Z.La
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections La
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc)
open SymplecticTransfer (rt)
theorem leftKFiniteKernelExists_holds : LeftKFiniteKernelExists := by
  intro 𝕜 _ n χ f h₁ h₂ hχ hf hE c₁ c₂ n₁ n₂
  obtain ⟨b, bd, b0, -, bs, b1, bU⟩ := exists_invariant_bump (inter_mem (near_set c₁ n₁) (near_set c₂ n₂))
  set κb : Fn 𝕜 n := fun g => ((b g.val : ℝ) : ℂ) with hκbd
  have hκb : Cc κb := ⟨Complex.continuous_ofReal.comp (bd.continuous.comp Units.continuous_val), bs.comp_left (g := Complex.ofReal) rfl⟩
  have r₁ : RightConvolution₅ κb h₁ 1 ≠ 0 := ne_of_near n₁ (bump_near bd.continuous b0 bs b1 c₁ fun g hg => (bU g hg).1)
  have r₂ : RightConvolution₅ κb h₂ 1 ≠ 0 := ne_of_near n₂ (bump_near bd.continuous b0 bs b1 c₂ fun g hg => (bU g hg).2)
  have cT : ∀ {h : Fn 𝕜 n}, Continuous h → Continuous fun k : MaximalCompactGL 𝕜 n => RightConvolution₅ κb h k := fun hc =>
    (LocalConvolution.rc_cont hκb hc).comp continuous_subtype_val
  have T0 : ∀ {h : Fn 𝕜 n}, RightConvolution₅ κb h 1 ≠ 0 → (fun k : MaximalCompactGL 𝕜 n => RightConvolution₅ κb h k) ≠ 0 := fun r z => r (by
    have := congrFun z 1; simpa using this)
  obtain ⟨α₁, ca₁, la₁, -, i₁⟩ := SymplecticTransfer.E5.exists_leftFinite_peterWeyl_integral_ne_zero WhittakerFunctionals.peterWeylDensity_holds (cT c₁) (T0 r₁)
  obtain ⟨α₂, ca₂, la₂, -, i₂⟩ := SymplecticTransfer.E5.exists_leftFinite_peterWeyl_integral_ne_zero WhittakerFunctionals.peterWeylDensity_holds (cT c₂) (T0 r₂)
  have ic : ∀ {α : MaximalCompactGL 𝕜 n → ℂ} {h : Fn 𝕜 n}, Continuous α → Continuous h →
      Integrable (fun k : MaximalCompactGL 𝕜 n => α k * RightConvolution₅ κb h k) (hK 𝕜 n) := fun ca hc => SymplecticTransfer.E5.int_cont (ca.mul (cT hc))
  obtain ⟨p, cp, lp, ip₁, ip₂⟩ : ∃ p : MaximalCompactGL 𝕜 n → ℂ, Continuous p ∧ SymplecticTransfer.E5.IsLeftFinite p ∧
      ∫ k, p k * RightConvolution₅ κb h₁ k ∂hK 𝕜 n ≠ 0 ∧ ∫ k, p k * RightConvolution₅ κb h₂ k ∂hK 𝕜 n ≠ 0 := by
    by_cases d1 : ∫ k, α₁ k * RightConvolution₅ κb h₂ k ∂hK 𝕜 n = 0
    · by_cases d2 : ∫ k, α₂ k * RightConvolution₅ κb h₁ k ∂hK 𝕜 n = 0
      · refine ⟨α₁ + α₂, ca₁.add ca₂, lFin_add la₁ la₂, ?_, ?_⟩
        · simp only [Pi.add_apply, add_mul]
          rw [integral_add (ic ca₁ c₁) (ic ca₂ c₁), d2, add_zero]; exact i₁
        · simp only [Pi.add_apply, add_mul]
          rw [integral_add (ic ca₁ c₂) (ic ca₂ c₂), d1, zero_add]; exact i₂
      · exact ⟨α₂, ca₂, la₂, d2, i₂⟩
    · exact ⟨α₁, ca₁, la₁, i₁, d1⟩
  set φ₁ := avg p (RightConvolution₅ κb h₁) with hφ₁
  set φ₂ := avg p (RightConvolution₅ κb h₂) with hφ₂
  have cφ₁ : Continuous φ₁ := avg_cont cp (LocalConvolution.rc_cont hκb c₁)
  have cφ₂ : Continuous φ₂ := avg_cont cp (LocalConvolution.rc_cont hκb c₂)
  have v₁ : φ₁ 1 ≠ 0 := by simpa only [hφ₁, avg, one_mul] using ip₁
  have v₂ : φ₂ 1 ≠ 0 := by simpa only [hφ₂, avg, one_mul] using ip₂
  obtain ⟨a, ad, a0, ai, as, a1, aU⟩ := exists_invariant_bump (inter_mem (near_set cφ₁ v₁) (near_set cφ₂ v₂))
  set κa : Fn 𝕜 n := fun g => ((a g.val : ℝ) : ℂ) with hκad
  have hκa : Cc κa := ⟨Complex.continuous_ofReal.comp (ad.continuous.comp Units.continuous_val), as.comp_left (g := Complex.ofReal) rfl⟩
  have s₁ : RightConvolution₅ κa φ₁ 1 ≠ 0 := ne_of_near v₁ (bump_near ad.continuous a0 as a1 cφ₁ fun g hg => (aU g hg).1)
  have s₂ : RightConvolution₅ κa φ₂ 1 ≠ 0 := ne_of_near v₂ (bump_near ad.continuous a0 as a1 cφ₂ fun g hg => (aU g hg).2)
  have hκ₁ := compactlySupported_kernelAverage cp hκb
  have R : ∀ W : Fn 𝕜 n, Continuous W → RightConvolution₅ (LocalConvolution.cv κa (kernelAverage p κb)) W = RightConvolution₅ κa (avg p (RightConvolution₅ κb W)) := fun W hW => funext fun g => by
    rw [← LocalConvolution.rc_rc hκa hκ₁ hW]
    congr 1
    exact funext fun g' => rightConvolution_kernelAverage cp hκb hW g'
  refine ⟨LocalConvolution.cv κa (kernelAverage p κb), LocalConvolution.compactlySupported_convolution hκa hκ₁, by rw [R h₁ c₁]; exact s₁, by rw [R h₂ c₂]; exact s₂, ?_⟩
  rw [R f hf]
  set v := avg p (RightConvolution₅ κb f) with hv
  have cv : Continuous v := avg_cont cp (LocalConvolution.rc_cont hκb hf)
  have Eu : Eqv χ (RightConvolution₅ κa v) := rc_eqv (avg_eqv p (rc_eqv hE))
  have Su : SmoothG (RightConvolution₅ κa v) := rc_smooth (a := fun M => ((a M : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp ad)
    (as.comp_left (g := Complex.ofReal) rfl) cv
  have Vfin := SymplecticTransfer.E5.avg_fin (j := (MaximalCompactGL 𝕜 n).subtype) (f := RightConvolution₅ κb f)
    (fun x => (LocalConvolution.rc_cont hκb hf).comp (continuous_const.mul continuous_subtype_val)) cp lp
  set V := Submodule.span ℂ (Set.range fun k0 : MaximalCompactGL 𝕜 n => rt ((MaximalCompactGL 𝕜 n).subtype k0) v) with hV
  have VC : V ≤ ContinuousFunctionSubmodule₄ 𝕜 n := Submodule.span_le.2 (by
    rintro _ ⟨k0, rfl⟩
    exact cv.comp (continuous_id.mul continuous_const))
  have Fin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : MaximalCompactGL 𝕜 n => fun x : MaximalCompactGL 𝕜 n => RightConvolution₅ κa v (x * k))) := by
    have : FiniteDimensional ℂ V := Vfin
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ((RestrictedRightConvolution hκa).comp (Submodule.inclusion VC)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨rt ((MaximalCompactGL 𝕜 n).subtype k) v, Submodule.subset_span ⟨k, rfl⟩⟩, funext fun x => ?_⟩
    show RightConvolution₅ κa (rt k.1 v) x.1 = RightConvolution₅ κa v (x.1 * k.1)
    rw [rightConvolution_mul_of_conj_invariant (k := k.1) (fun y => by
      show ((a (k.1⁻¹ * y * k.1).val : ℝ) : ℂ) = ((a y.val : ℝ) : ℂ)
      rw [Units.val_mul, Units.val_mul, ai k.1 k.2])]
    rfl
  obtain ⟨f', e1, e2, -, e4⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := 𝕜) n).2.2 χ (RightConvolution₅ κa v) hχ (fun t ht htb k hk => by
    rw [Eu t k htb, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LocalHarmonicAnalysis.Lr.L.tri_K ht htb i]
    simp)
  have ef : RightConvolution₅ κa v = f' := funext fun g => by
    obtain ⟨b', k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
    rw [Eu b' k hb, e1 b' k hb, e2 k hk]
  exact ef ▸ e4 Su (ef ▸ Fin)
end FontaineMazurTheory.Z
