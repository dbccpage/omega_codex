import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.PadicGroups.Exponents.RootSums
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ModulusCharacter
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem isMod_any {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {V : Subgroup G} [LocallyCompactSpace V] {t : G} {c : ℝ≥0}
    (h : IsMod V t c) (ν : Measure V) [ν.IsHaarMeasure] {s : Set G} (hs : MeasurableSet s) :
    ν {x | t⁻¹ * x.1 * t ∈ s} = c * ν {x | x.1 ∈ s} := by
  obtain ⟨μ, hμ, h⟩ := h
  obtain ⟨a, -, rfl⟩ := haar_eq_smul ν μ
  simp only [Measure.smul_apply, h s hs, ENNReal.smul_def, smul_eq_mul]; ring
theorem modulus_borel_unipotentRadical (μ : Fin n → ℤ) (ν : Measure (unipotentRadicalSp (n := n) (wtB n) (Fv F v))) [ν.IsHaarMeasure]
    {s : Set (Sp n (Fv F v))} (hs : MeasurableSet s) : ENNReal.ofReal (δinv n v μ) *
      ν {x | (mS (tμ n v μ))⁻¹ * x.1 * mS (tμ n v μ) ∈ s} = ν {x | x.1 ∈ s} := by
  obtain ⟨c, h1, h2⟩ := G2.mod_eq (G1.stMod n v) (G2.rg n) 0 0 μ
  have e : localUnipotentRadicalSp v (G2.rg n) ⊓ parabolicSp v 0 ⊓ leviSp v 0 = unipotentRadicalSp (wtB n) (Fv F v) := by
    have : wtL (G2.rg n) = wtB n := by ext (a | a) <;> simp [wtL, G2.rg, wtB]
    ext g
    simp [G1.mem_parabolicSp, G1.mem_leviSp, localUnipotentRadicalSp, this]
  rw [e] at h1
  rw [isMod_any h1 ν hs, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (LC.δinv_pos μ).le,
    h2, LC.δinv_eq, ← Real.rpow_add (residueCard_pos₃ v)]
  have : G2.ModulusRootSum (G2.rg n) 0 0 μ = ∑ x : Fin n, 4 * ((n : ℤ) - x) * μ x := by
    rw [G2.SM_zero_zero_eq_sum_card fun a => by have := a.2; simp only [G2.rg]; omega]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [if_pos (by have := x.2; simp only [G2.rg]; omega), G2.card_filter_regularWeight_lt,
      show (Finset.univ.filter fun a => G2.rg n a = G2.rg n x) = {x} by ext a; simp [G2.rg, Fin.ext_iff]]
    simp; ring
  rw [this]
  have : ∑ i : Fin n, 2 * ((n : ℝ) - i) * μ i + -((∑ x : Fin n, 4 * ((n : ℤ) - x) * μ x : ℤ) : ℝ) / 2 = 0 := by
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ => by ring
  rw [this]; simp
theorem iwasawa_torus_exponent_unique (a b : Fin n → ℤ) (x) (hx : x ∈ unipotentRadicalSp (wtB n) (Fv F v)) (k) (hk : k ∈ Kv n v)
    (e : mS (tμ n v a) = x * mS (tμ n v b) * k) : a = b := by
  have e' : mS (tμ n v b) * k = x⁻¹ * mS (tμ n v a) := by rw [e]; group
  have h : ∀ i, wtL b i ≤ wtL a i := fun i => by
    have := congrFun (congrFun (congrArg Subtype.val e') i) i
    rw [Submonoid.coe_mul, Submonoid.coe_mul, G1.torusElement_val_eq_diagonal_unif_zpow, G1.torusElement_val_eq_diagonal_unif_zpow, diagonal_mul, mul_diagonal,
      mem_unipotentRadicalSp.1 (inv_mem hx) i i le_rfl, one_apply_eq, one_mul] at this
    have h2 := congrArg norm this
    rw [norm_mul, norm_unif_zpow, norm_unif_zpow] at h2
    have h3 : qv v ^ (-wtL a i) ≤ qv v ^ (-wtL b i) := by
      rw [← h2]; exact mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le (mem_integralSp_iff.1 hk i i)
    have := (zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 h3
    omega
  funext i
  have h1 := h (.inl i); have h2 := h (.inr i)
  simp only [wtL, Sum.elim_inl, Sum.elim_inr] at h1 h2; omega
theorem inIwa (n : ℕ) (v : Pl F) : IwasawaDecompositionMeasure n v := by
  refine ⟨fun f hf hN g => ?_, iwasawa_Siegel, iwasawa_GL⟩
  let ν := haarAny (unipotentRadicalSp (n := n) (wtB n) (Fv F v))
  have : ν.IsMulRightInvariant := rad_right (seq_field _) _ _ inferInstance
  let κ := normalizedHaar (Kv n v) univ
  obtain ⟨c, c0, c1, hc⟩ := iwasawa_integration_formula (haarAny (Sp n (Fv F v))) ν κ (unipotentRadicalSp_closed _) isCompact_integralSp isOpen_Kv
    (fun μ => mS (tμ n v μ)) (fun μ => ENNReal.ofReal (δinv n v μ))
    (fun μ => modulus_borel_unipotentRadical μ ν isOpen_Kv.measurableSet)
    (fun g => let ⟨x, a, μ, k, b, e⟩ := iwasawa_decomposition_symplectic_local g; ⟨μ, x, a, k, b, e⟩) iwasawa_torus_exponent_unique
  let m : Measure (Sp n (Fv F v)) := Measure.sum fun μ : Fin n → ℤ =>
    (δinv n v μ).toNNReal • κ.map fun k => mS (tμ n v μ) * k.1
  have mt : ∀ μ, Measurable fun k : Kv n v => mS (tμ n v μ) * k.1 := fun μ => Continuous.measurable (by fun_prop)
  have lm : ∀ φ : _ → ℝ≥0∞, Measurable φ → ∫⁻ y, φ y ∂m =
      ∑' μ, ENNReal.ofReal (δinv n v μ) * ∫⁻ k, φ (mS (tμ n v μ) * k.1) ∂κ := fun φ hφ => by
    rw [lintegral_sum_measure]
    exact tsum_congr fun μ => by rw [lintegral_smul_measure, lintegral_map hφ (mt μ)]; rfl
  have inv : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → ∫⁻ y, ψ (f (y * g)) ∂m = ∫⁻ y, ψ (f y) ∂m := fun ψ hψ => by
    have h1 := hψ.comp hf.continuous.measurable
    have := quot_inv (haarAny (Sp n (Fv F v))) ν (unipotentRadicalSp_closed _)
      (fun Φ => c * ∑' μ, ENNReal.ofReal (δinv n v μ) * ∫⁻ k, Φ (mS (tμ n v μ) * k.1) ∂κ)
      (fun φ hφ => by simpa only [mul_assoc] using hc φ hφ) _ h1 (fun x hx y => congrArg ψ (hN x hx y)) g
    rw [lm (fun y => ψ (f (y * g))) (h1.comp (measurable_mul_const g)), lm (fun y => ψ (f y)) h1]
    exact (ENNReal.mul_right_inj c0 c1).1 this
  have nr : ∀ f : _ → ℂ, Continuous f → iwasawaLOneNorm n v f = ∫⁻ y, ‖f y‖ₑ ∂m := fun f hf =>
    (lm _ hf.measurable.enorm).symm
  have hg : Continuous (rt g f) := hf.continuous.comp (continuous_mul_const g)
  have e1 : iwasawaLOneNorm n v (rt g f) = iwasawaLOneNorm n v f := by
    rw [nr _ hg, nr _ hf.continuous]; exact inv _ measurable_enorm
  refine ⟨e1, fun h => ?_⟩
  have it : ∀ f : _ → ℂ, Continuous f → iwasawaLOneNorm n v f < ⊤ → iwasawaIntegral n v f = ∫ z, z ∂m.map f := fun f hf h => by
    rw [integral_map (f := fun z => z) hf.measurable.aemeasurable aestronglyMeasurable_id, integral_sum_measure
      ⟨hf.aestronglyMeasurable, (nr f hf).symm.trans_lt h⟩]
    refine tsum_congr fun μ => ?_
    rw [integral_smul_nnreal_measure, integral_map (mt μ).aemeasurable hf.aestronglyMeasurable,
      NNReal.smul_def, Real.coe_toNNReal _ (LC.δinv_pos μ).le, Complex.real_smul]
  rw [it _ hg (e1 ▸ h), it _ hf.continuous h]
  congr 1
  ext s hs
  rw [map_apply hg.measurable hs, map_apply hf.continuous.measurable hs,
    ← lintegral_indicator_one (hg.measurable hs), ← lintegral_indicator_one (hf.continuous.measurable hs)]
  exact inv (s.indicator 1) (measurable_one.indicator hs)
end WhittakerFunctionals
