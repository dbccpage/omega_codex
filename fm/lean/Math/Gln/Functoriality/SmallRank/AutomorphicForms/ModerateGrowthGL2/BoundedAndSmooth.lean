import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Smoothness
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT.Bd
open AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (ent hasDerivAt_mul_expG_fderiv)
open RankinSelbergTheory.S1 (tcc tcs bdd_conv)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem conv_mem (D : Dat π) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] (φ : π.1)
    {a} (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) :
    (fun g => ∫ x, a (RankinSelbergTheory.rI x) * φ.1 (g * (x, 1)) ∂ν) ∈ π.1 := by
  let S := tsupport fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => a (RankinSelbergTheory.rI x)
  have hS : IsCompact S := tcs ta
  have := isCompact_iff_compactSpace.1 hS
  let ν' := Measure.comap (Subtype.val : S → RankinSelbergTheory.ArchimedeanGL₃ K n) ν
  have : IsFiniteMeasure ν' := ⟨by
    rw [comap_subtype_coe_apply hS.measurableSet, image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  obtain ⟨ψ, e, -⟩ := D.conv S ν' (fun x => (x.1, 1)) (by fun_prop) (fun x => a (RankinSelbergTheory.rI x.1))
    ((tcc ta).comp continuous_subtype_val) φ
  have : ψ.1 = fun g => ∫ x, a (RankinSelbergTheory.rI x) * φ.1 (g * (x, 1)) ∂ν := by
    rw [e]
    funext g
    rw [integral_subtype_comap hS.measurableSet (fun x => a (RankinSelbergTheory.rI x) * φ.1 (g * (x, 1)))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : a (RankinSelbergTheory.rI x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => a (RankinSelbergTheory.rI x)) hx
      rw [this, zero_mul]
  exact this ▸ ψ.2
theorem exists_bounded_ne_zero₂ (D : Dat π) (hn : 0 < n) (hu : π.Unitary) (φ : π.1) {U : Subgroup (RankinSelbergTheory.GF K n)}
    (hU : IsOpen (U : Set (RankinSelbergTheory.GF K n))) (hf : RankinSelbergTheory.Fix U φ.1) (h0 : φ ≠ 0) : ∃ ψ ∈ BoundedVectors π, ψ ≠ 0 := by
  obtain ⟨g0, hg⟩ : ∃ g, φ.1 g ≠ 0 := by
    by_contra! c
    exact h0 (Subtype.ext (funext c))
  let ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n) := Measure.haar
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  have cf : Continuous fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => φ.1 (g0 * (x, 1)) :=
    (π.cont φ.2).comp (continuous_const.mul (continuous_id.prodMk continuous_const))
  obtain ⟨a, ta, ha⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n) ν
    (f := fun _ : Unit => fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => φ.1 (g0 * (x, 1))) (fun _ => cf) (δ := ‖φ.1 g0‖ / 2)
    (half_pos (norm_pos_iff.2 hg))
  obtain ⟨C, hC⟩ := bdd_conv hn π hu ν φ.2 hU hf ta
  refine ⟨⟨_, conv_mem D ν φ ta⟩, ⟨C, hC⟩, fun e => ?_⟩
  have h2 : ∫ x, a (RankinSelbergTheory.rI x) * φ.1 (g0 * (x, 1)) ∂ν = 0 := congrFun (congrArg Subtype.val e) g0
  have h1 : ‖∫ x, a (RankinSelbergTheory.rI x) * φ.1 (g0 * (x, 1)) ∂ν - φ.1 (g0 * 1)‖ ≤ ‖φ.1 g0‖ / 2 := ha ()
  rw [h2, zero_sub, norm_neg, mul_one] at h1
  linarith [norm_pos_iff.2 hg]
theorem fin_bdd (hn : 0 < n) (hu : π.Unitary) {ψ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) : ∃ C, ∀ g, ‖ψ g‖ ≤ C := by
  obtain ⟨D⟩ := dat π
  have T : Tp K n := tp
  let φ : π.1 := ⟨ψ, hψ.1⟩
  obtain ⟨U, hU, hf⟩ := lev D T (φ := φ) hψ
  have d := dense_boundedVectors_of_ne_zero D (exists_bounded_ne_zero₂ D hn hu φ hU hf fun e => h0 (congrArg Subtype.val e))
  obtain ⟨φ', ⟨C, hC⟩, e⟩ := mem_map_bounded_of_kFinite D T d ((D.fin_iff φ).1 hψ)
  rw [D.inj e] at hC
  exact ⟨C, hC⟩
end
theorem lieDerivative_exists_linear {𝕜 : Type} [RCLike 𝕜] {f : G2 𝕜 → ℂ} (h : SmoothG f) :
    ∃ A : G2 𝕜 → M2 𝕜 →ₗ[ℝ] ℂ, ∀ g X, lieDerivativeAlong (MonoidHom.id _) X f g = A g X := by
  obtain ⟨F, hF, e⟩ := h
  refine ⟨fun g => (fderiv ℝ F (ent g)).toLinearMap ∘ₗ
    { toFun := fun X a b => (g.val * X) a b
      map_add' := fun X Y => funext₂ fun a b => by
        show (g.val * (X + Y)) a b = _
        rw [Matrix.mul_add]; rfl
      map_smul' := fun c X => funext₂ fun a b => by
        show (g.val * (c • X)) a b = _
        rw [Matrix.mul_smul]; rfl }, fun g X => (hasDerivAt_mul_expG_fderiv hF e X g).deriv⟩
end GT.Bd
namespace GT
theorem bdd : Bdd := fun K _ _ π hu ψ hψ h0 =>
  { cont := ((LocalCoefficients.inv K _ π).2.2.1 ψ hψ.1).1
    inv := ((LocalCoefficients.inv K _ π).2.2.1 ψ hψ.1).2
    cen := fun z => by
      obtain ⟨c, hc, -⟩ := LocalCoefficients.cc K 2 π two_pos
      exact ⟨c.χ z, hc ψ hψ.1 z⟩
    bdd := Bd.fin_bdd two_pos hu hψ h0
    cusp := by
      obtain ⟨-, μ, D, hμ, hD, H⟩ := π.2
      exact (H.1.1 ⟨ψ, hψ.1, rfl⟩).2.2.2
    ne := h0 }
theorem smT : SmT := fun K _ _ π 𝕜 _ j P T cj hP hT f hf g => by
  let C : P → G2 𝕜 → ℂ := fun f h => T f.1 (g * j h)
  let d : M2 𝕜 → P → P := fun X f => ⟨AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1, (hP _ f.2).2.2.2 X⟩
  have F : Bd.Fam C d :=
    { cont := fun f => ((LocalCoefficients.inv K _ π).2.2.1 _ (hT _ f.2).1).1.comp (continuous_const.mul cj)
      der := fun f X h => by
        have := (hT _ f.2).2.2 X (g * j h)
        simpa only [C, d, map_mul, mul_assoc] using this
      lin := fun f h => by
        obtain ⟨A, hA⟩ := Bd.lieDerivative_exists_linear (hP _ f.2).1
        have e1 : ∀ X Y, AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (X + Y) f.1 = AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1 + AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) Y f.1 :=
          fun X Y => funext fun g => by simp only [Pi.add_apply, hA, map_add]
        have e2 : ∀ (c : ℝ) X, AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (c • X) f.1 = (c : ℂ) • AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1 :=
          fun c X => funext fun g => by simp only [Pi.smul_apply, hA, map_smul, Complex.real_smul, smul_eq_mul]
        exact ⟨{ toFun := fun X => T (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1) (g * j h)
                 map_add' := fun X Y => by rw [e1, map_add]; rfl
                 map_smul' := fun c X => by
                   rw [e2, map_smul]
                   simp [Complex.real_smul] }, fun X => rfl⟩ }
  exact Bd.smooth F ⟨f, hf⟩
end GT
