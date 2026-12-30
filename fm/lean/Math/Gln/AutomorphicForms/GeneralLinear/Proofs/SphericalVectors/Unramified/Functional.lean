import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.InducedVectors
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Translates.UniformLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Unramified.SphericalValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedSphericalFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.SphericalVectors GeneralLinearForms.AdelicAnalysis

theorem regroup {n : ℕ} {ι : Type} (T : Finset ι) (l : ι → Fin n → ℤ) (u : ι → ℂ) (mon : (Fin n → ℤ) → ℂ) (h0 : mon 0 = 1) :
    ∑ y ∈ T, u y * mon (l y) = ∑ y ∈ T with l y = 0, u y + ∑ w ∈ (T.image l).erase 0, (∑ y ∈ T with l y = w, u y) * mon w := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun y => l y = 0)]
  congr 1
  · exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2, h0, mul_one]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := T.filter (fun y => ¬ l y = 0)) (t := (T.image l).erase 0) (g := l) (fun y hy =>
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hy).2, Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).1⟩)]
    refine Finset.sum_congr rfl fun w hw => ?_
    have : (T.filter (fun y => ¬ l y = 0)).filter (fun y => l y = w) = T.filter (fun y => l y = w) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, by rw [b]; exact (Finset.mem_erase.1 hw).1⟩, b⟩
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → LocalZetaFunction.TwistedUnipotentMeanFiniteSum → LocalZetaFunction.WhittakerFunctionalExists → LocalZetaFunction.WhittakerFunctionalUniqueLinear → UnramifiedLocalAdditiveCharacter → St_S → St_cone → SphericalWhittakerConstantTerm := by
  intro hb _ _ hlc hl _ hc _ _ _ _ _ hnu hnr _ hwl _ _ hiwa hnuF hE hL hchr1 hS hcone k _ _ v n c hU
  have hc0 : c ≠ 0 := hU.1
  have h10 : (1 : v.adicCompletion k) ≠ 0 := one_ne_zero
  have hq := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.q_gt v
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.TranslatesUniformLevel.unif v
  obtain ⟨hFy, hS1, -⟩ := hS k v n
  have hch := hchr1 k v c hU
  have hex := fun g => (hiwa k v n ϖ hϖ g).exists
  choose L Y X hY hX hg using hex
  have huq : ∀ g l y x, Uni y → x ∈ KO v n → g = y * dg (fun j => ϖ ^ l j) * x → L g = l := fun g l y x h1 h2 h3 =>
    (hiwa k v n ϖ hϖ g).unique ⟨Y g, X g, hY g, hX g, hg g⟩ ⟨y, x, h1, h2, h3⟩
  obtain ⟨r₀, hr⟩ := hE k v n c 1 hc0 h10
  obtain ⟨J, hJ, hJc⟩ := (hnr k v n).1 r₀
  have := (hlc k v).1
  obtain ⟨ν, hν⟩ := hnu (v.adicCompletion k) n J hJc
  have hJU : ∀ y ∈ J, Uni y := fun y hy => ((hJ y).1 hy).1
  obtain ⟨e, _, heJ, he⟩ := hnuF k v n c 1 J ν hc0 h10 hJU hJc hν
  have hk : ∀ y ∈ J, ∑ i, L (wl n * y) i = 0 ∧ (∀ m : ℕ, ∑ i : Fin n with m ≤ i.val, L (wl n * y) i ≤ 0) ∧ (L (wl n * y) = 0 → psN v c y = 1) :=
    fun y hy => key hb hcone hch hϖ (hJU y hy) (hY _) (hX _) (hg _)
  set C : ℂ := (q v : ℂ) ^ (r₀ * dN n) with hC
  have hC0 : C ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (by linarith : (q v : ℝ) ≠ 0))
  have hOm : ∀ β ∈ Tor n, SphericalWhittakerValue v c β = C * ∑ y ∈ e.support, (e y * HalfModulusTorusWeight v (L (wl n * y))) * ∏ i, β i ^ L (wl n * y) i := by
    intro β hβ
    have hI := hFy.1 β hβ
    obtain ⟨ℓ, h1, _⟩ := hr _ _ hI.1 hI.2
    have hs := (hwl k v n c _ 1 _ hc0 h10 hI).1 1
    simp only [mul_one] at hs
    have hc1 : Continuous (Sph v β) := (hl k v n 1 _ h10 hI.2).continuous
    have e1 : PrincipalSeriesWhittakerFunction v c (Sph v β) 1 = ℓ := (hL k v n c _ _ _ ℓ 0 hc1 hc1 hs).1 ⟨r₀, h1⟩
    unfold SphericalVectors.SphericalWhittakerValue
    rw [e1, ← h1 r₀ le_rfl J ν hJ hν, he _ hI.2]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    show e y * Sph v β (wl n * y) = _
    rw [(congrArg (Sph v β) (hg (wl n * y))).trans (sph_val hb hc hFy hS1 hϖ hβ _ (hY _) (hX _))]
    ring
  let θ : GL (Fin n) (v.adicCompletion k) → ℂ := fun g => if L g = 0 then 1 else 0
  have hθ : HasLevelAlong v (MonoidHom.id _) 1 θ := by
    intro κ hκ g
    have : L (g * κ) = L g := huq _ _ (Y g) (X g * κ) (hY g) (mul_mem (hX g) hκ.1) (by rw [← mul_assoc, ← hg g])
    show θ (g * κ) = θ g
    simp only [θ, this]
  have hsum : ∑ y ∈ e.support with L (wl n * y) = 0, e y = eN v c ν θ (wl n) := by
    rw [he θ hθ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    show _ = e y * θ (wl n * y)
    simp only [θ, mul_ite, mul_one, mul_zero]
  let U : Set (GL (Fin n) (v.adicCompletion k)) := (fun y => wl n * y) ⁻¹' {x | θ x = 1}
  have hUo : IsOpen U := ((hl k v n 1 θ h10 hθ).isOpen_fiber 1).preimage (continuous_const.mul continuous_id)
  have hUm : ∀ y, y ∈ U ↔ L (wl n * y) = 0 := fun y => by
    show θ (wl n * y) = 1 ↔ _
    simp [θ]
  have hint : eN v c ν θ (wl n) = ν.real U • (1 : ℂ) := by
    rw [← integral_indicator_const _ hUo.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hν.ae] with y hy
    by_cases h : L (wl n * y) = 0
    · rw [Set.indicator_of_mem ((hUm y).2 h), (hk y hy).2.2 h]
      simp [θ, h]
    · rw [Set.indicator_of_notMem (fun h' => h ((hUm y).1 h'))]
      simp [θ, h]
  have hw0 : L (wl n * 1) = 0 := huq _ _ 1 (wl n) (fun a b _ => by simp [Matrix.one_apply]) (GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl.wl_mem_KO v) (by
    have : (dg (fun j => ϖ ^ (0 : Fin n → ℤ) j) : GL (Fin n) (v.adicCompletion k)) = 1 := Units.ext (by
      show diagonal _ = 1
      simp)
    rw [this]; simp)
  have hpos := hν.pos U hUo ⟨1, J.one_mem, (hUm 1).2 hw0⟩
  have := hν.prob
  have hne : ν.real U ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hpos.ne', measure_ne_top _ _⟩
  refine ⟨C * ∑ y ∈ e.support with L (wl n * y) = 0, e y, mul_ne_zero hC0 (by rw [hsum, hint]; simpa using hne),
    (e.support.image fun y => L (wl n * y)).erase 0, fun w => C * ∑ y ∈ e.support with L (wl n * y) = w, e y * HalfModulusTorusWeight v (L (wl n * y)), fun β hβ => ?_, fun w hw => ?_⟩
  · rw [hOm β hβ, regroup e.support (fun y => L (wl n * y)) (fun y => e y * HalfModulusTorusWeight v (L (wl n * y))) (fun w => ∏ i, β i ^ w i) (by simp), mul_add]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2, Wt_zero, mul_one]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
  · obtain ⟨w0, hw'⟩ := Finset.mem_erase.1 hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw'
    exact ⟨w0, (hk y (heJ y hy)).1, (hk y (heJ y hy)).2.1⟩

end GeneralLinearForms.Proofs₂.UnramifiedSphericalFunctional
