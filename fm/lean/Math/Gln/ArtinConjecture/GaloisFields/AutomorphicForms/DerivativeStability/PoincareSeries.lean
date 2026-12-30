import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DerivativeStability.Assembly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.RationalPointCounting
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.DerivativeStability
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.AutomorphicKernelBound

section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Γ : Subgroup G}

theorem S_eq (β : G → ℂ) (u g : G) : ∑' a : Γ, β (u⁻¹ * a * g) = LatticeKernelSum Γ (fun y => β y⁻¹) g u := by
  calc ∑' a : Γ, β (u⁻¹ * a * g)
      = ∑' a : Γ, (fun b : Γ => β ((g⁻¹ * ((b : G) * u))⁻¹)) ((Equiv.inv Γ) a) := by
        congr 1; funext a; simp [mul_inv_rev, mul_assoc]
    _ = ∑' b : Γ, β ((g⁻¹ * ((b : G) * u))⁻¹) :=
        Equiv.tsum_eq (Equiv.inv Γ) (fun b : Γ => β ((g⁻¹ * ((b : G) * u))⁻¹))
    _ = LatticeKernelSum Γ (fun y => β y⁻¹) g u := rfl

theorem norm_discreteSum_le_count_mul (hfin : ∀ C : Set G, IsCompact C → {a : Γ | (a : G) ∈ C}.Finite) {β : G → ℂ}
    (hs : HasCompactSupport β) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖β y‖ ≤ C) (g x : G) :
    ‖LatticeKernelSum Γ β g x‖ ≤ cnt Γ (ConjugatedQuotientSet g (tsupport β)) * C := by
  have h1 := pt_bound (F := fun h => β (g⁻¹ * h)) (x := x) (fib_fin hfin g x hs)
    (fun a ha => subset_tsupport _ ha) (m := ENNReal.ofReal C)
    (fun h => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC _))
  have h2 : ‖LatticeKernelSum Γ β g x‖ₑ ≤ (cnt Γ (ConjugatedQuotientSet g (tsupport β)) : ℝ≥0∞) * ENNReal.ofReal C := by
    show ‖∑' a : Γ, β (g⁻¹ * ((a : G) * x))‖ₑ ≤ _
    refine h1.1.trans (h1.2.trans ?_)
    gcongr
    exact_mod_cast fib_card hfin g x hs
  rw [← ofReal_norm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

theorem cnt_mono (hfin : ∀ C : Set G, IsCompact C → {a : Γ | (a : G) ∈ C}.Finite) {C C' : Set G}
    (h : C ⊆ C') (hC' : IsCompact C') : cnt Γ C ≤ cnt Γ C' :=
  Set.ncard_le_ncard (fun a ha => h ha) (hfin _ hC')

theorem Qs_subset_image_conj_mul_inv {V T : Set G} {g : G} (hg : g ∈ V) :
    ConjugatedQuotientSet g T ⊆ (fun p : G × (G × G) => p.1 * (p.2.1 * p.2.2⁻¹) * p.1⁻¹) '' (V ×ˢ (T ×ˢ T)) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨(g, p), ⟨hg, hp⟩, rfl⟩
end gen

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borelU : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩

theorem lcG : LocallyCompactSpace (RamanujanSelberg.G k r) := by
  have i1 : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  have i2a : T2Space (InfiniteAdeleRing k) := inferInstanceAs (T2Space ((v : InfinitePlace k) → v.Completion))
  have i2 : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  exact SymplecticTransfer.gl_closedEmb.locallyCompactSpace

theorem chi_cont (Z : Fix k r) : Continuous (fun u : AdelicUpperUnipotent k r => Z.χ u.1) := by
  unfold Fix.χ
  refine continuous_subtype_val.comp (Z.cont.comp ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hv : Continuous (fun u : AdelicUpperUnipotent k r => ((u.1 : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) :=
    Units.continuous_val.comp continuous_subtype_val
  split_ifs
  · exact hv.matrix_elem i j
  · exact continuous_const

theorem chi_norm (Z : Fix k r) (u : RamanujanSelberg.G k r) : ‖Z.χ u‖ = 1 := Circle.norm_coe _

theorem summable_poincare_terms {h : RamanujanSelberg.G k r → ℂ} (hs : HasCompactSupport h) (u g : RamanujanSelberg.G k r) :
    Summable (fun a : RationalGeneralLinear k r => h (u⁻¹ * a.1 * g)) := by
  have hf := fib_fin (finite_GQ_mem_of_isCompact (k := k) (r := r)) u g hs
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun a ha => image_eq_zero_of_notMem_tsupport fun hm => ha ?_
  rw [hf.mem_toFinset]
  show u⁻¹ * ((a : RamanujanSelberg.G k r) * g) ∈ tsupport h
  rwa [← mul_assoc]

theorem continuous_rationalSum_left {h : RamanujanSelberg.G k r → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) (g : RamanujanSelberg.G k r) :
    Continuous (fun u : RamanujanSelberg.G k r => ∑' a : RationalGeneralLinear k r, h (u⁻¹ * a.1 * g)) := by
  have e : (fun u : RamanujanSelberg.G k r => ∑' a : RationalGeneralLinear k r, h (u⁻¹ * a.1 * g)) = LatticeKernelSum (RationalGeneralLinear k r) (fun y => h y⁻¹) g := by
    funext u; exact S_eq h u g
  rw [e]
  exact continuous_Sf (finite_GQ_mem_of_isCompact (k := k) (r := r)) (hc.comp continuous_inv) (hs.comp_homeomorph (Homeomorph.inv _)) g

theorem continuous_rationalSum_right {h : RamanujanSelberg.G k r → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) (u : RamanujanSelberg.G k r) :
    Continuous (fun g : RamanujanSelberg.G k r => ∑' a : RationalGeneralLinear k r, h (u⁻¹ * a.1 * g)) := by
  have e : (fun g : RamanujanSelberg.G k r => ∑' a : RationalGeneralLinear k r, h (u⁻¹ * a.1 * g)) = LatticeKernelSum (RationalGeneralLinear k r) h u := by
    funext g; simp only [LatticeKernelSum, mul_assoc]
  rw [e]
  exact continuous_Sf (finite_GQ_mem_of_isCompact (k := k) (r := r)) hc hs u

theorem bdU {h : RamanujanSelberg.G k r → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : RamanujanSelberg.G k r,
      ‖∑' a : RationalGeneralLinear k r, h (u⁻¹ * a.1 * g)‖ ≤ cnt (RationalGeneralLinear k r) (ConjugatedQuotientSet g (tsupport (fun y => h y⁻¹))) * C := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  refine ⟨max C 0, le_max_right _ _, fun u g => ?_⟩
  rw [S_eq h u g]
  exact norm_discreteSum_le_count_mul (finite_GQ_mem_of_isCompact (k := k) (r := r)) (hs.comp_homeomorph (Homeomorph.inv _)) (le_max_right _ _)
    (fun y => (hC _).trans (le_max_left _ _)) g u

theorem integrable_rationalSum_mul_character (Z : Fix k r) {h : RamanujanSelberg.G k r → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) (g : RamanujanSelberg.G k r) :
    Integrable (fun u : AdelicUpperUnipotent k r => (∑' a : RationalGeneralLinear k r, h (u.1⁻¹ * a.1 * g)) * Z.χ u.1) (Z.μU.restrict Z.DU) := by
  haveI : IsFiniteMeasure (Z.μU.restrict Z.DU) := isFiniteMeasure_restrict.2 (by rw [Z.one]; exact ENNReal.one_ne_top)
  obtain ⟨C, hC0, hC⟩ := bdU hc hs
  refine Integrable.of_bound ((((continuous_rationalSum_left hc hs g).comp continuous_subtype_val).mul (chi_cont Z)).aestronglyMeasurable)
    (cnt (RationalGeneralLinear k r) (ConjugatedQuotientSet g (tsupport (fun y => h y⁻¹))) * C) (ae_of_all _ fun u => ?_)
  rw [norm_mul, chi_norm, mul_one]
  exact hC _ _

theorem continuous_poincareSeries (Z : Fix k r) {h : RamanujanSelberg.G k r → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) : Continuous (Z.P h) := by
  haveI := lcG (k := k) (r := r)
  haveI : IsFiniteMeasure (Z.μU.restrict Z.DU) := isFiniteMeasure_restrict.2 (by rw [Z.one]; exact ENNReal.one_ne_top)
  have hfin := finite_GQ_mem_of_isCompact (k := k) (r := r)
  set h' : RamanujanSelberg.G k r → ℂ := fun y => h y⁻¹ with hh'
  have hc' : Continuous h' := hc.comp continuous_inv
  have hs' : HasCompactSupport h' := hs.comp_homeomorph (Homeomorph.inv _)
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  obtain ⟨V, hV, hVn⟩ := exists_compact_mem_nhds g0
  have hQ : IsCompact ((fun p : RamanujanSelberg.G k r × (RamanujanSelberg.G k r × RamanujanSelberg.G k r) => p.1 * (p.2.1 * p.2.2⁻¹) * p.1⁻¹) ''
      (V ×ˢ (tsupport h' ×ˢ tsupport h'))) := (hV.prod (hs'.prod hs')).image (by fun_prop)
  set N : ℕ := cnt (RationalGeneralLinear k r) ((fun p : RamanujanSelberg.G k r × (RamanujanSelberg.G k r × RamanujanSelberg.G k r) => p.1 * (p.2.1 * p.2.2⁻¹) * p.1⁻¹) ''
      (V ×ˢ (tsupport h' ×ˢ tsupport h'))) with hN
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * (N + 1)) := by positivity
  have htend : Tendsto (fun g : RamanujanSelberg.G k r => g⁻¹ * g0) (𝓝 g0) (𝓝 1) := by
    have hcont : Continuous (fun g : RamanujanSelberg.G k r => g⁻¹ * g0) := continuous_inv.mul continuous_const
    have := hcont.tendsto g0
    simp only [inv_mul_cancel] at this
    exact this
  have hγ := htend.eventually (eventually_norm_left_translate_sub_lt hc' hs' hε')
  filter_upwards [hVn, hγ] with g hg hg'
  have hg0 : g0 ∈ V := mem_of_mem_nhds hVn
  have key : ∀ u : RamanujanSelberg.G k r, ‖LatticeKernelSum (RationalGeneralLinear k r) h' g u - LatticeKernelSum (RationalGeneralLinear k r) h' g0 u‖ ≤ 2 * N * (ε / (2 * (N + 1))) := by
    intro u
    have hs1 := fib_fin hfin g u hs'
    have hs2 := fib_fin hfin g0 u hs'
    have z1 : ∀ a ∉ hs1.toFinset ∪ hs2.toFinset, h' (g⁻¹ * ((a : RamanujanSelberg.G k r) * u)) = 0 := fun a ha =>
      image_eq_zero_of_notMem_tsupport fun hm => ha (Finset.mem_union_left _ (hs1.mem_toFinset.2 hm))
    have z2 : ∀ a ∉ hs1.toFinset ∪ hs2.toFinset, h' (g0⁻¹ * ((a : RamanujanSelberg.G k r) * u)) = 0 := fun a ha =>
      image_eq_zero_of_notMem_tsupport fun hm => ha (Finset.mem_union_right _ (hs2.mem_toFinset.2 hm))
    have e : LatticeKernelSum (RationalGeneralLinear k r) h' g u - LatticeKernelSum (RationalGeneralLinear k r) h' g0 u = ∑ a ∈ hs1.toFinset ∪ hs2.toFinset,
        (h' (g⁻¹ * ((a : RamanujanSelberg.G k r) * u)) - h' (g0⁻¹ * ((a : RamanujanSelberg.G k r) * u))) := by
      unfold LatticeKernelSum
      rw [tsum_eq_sum z1, tsum_eq_sum z2, ← Finset.sum_sub_distrib]
    rw [e]
    have c1 : hs1.toFinset.card ≤ N := by
      rw [← Set.ncard_eq_toFinset_card _ hs1]
      exact (fib_card hfin g u hs').trans (cnt_mono hfin (Qs_subset_image_conj_mul_inv hg) hQ)
    have c2 : hs2.toFinset.card ≤ N := by
      rw [← Set.ncard_eq_toFinset_card _ hs2]
      exact (fib_card hfin g0 u hs').trans (cnt_mono hfin (Qs_subset_image_conj_mul_inv hg0) hQ)
    have cc : ((hs1.toFinset ∪ hs2.toFinset).card : ℝ) ≤ 2 * N := by
      have := (Finset.card_union_le hs1.toFinset hs2.toFinset).trans (Nat.add_le_add c1 c2)
      have : ((hs1.toFinset ∪ hs2.toFinset).card : ℝ) ≤ ((N + N : ℕ) : ℝ) := by exact_mod_cast this
      linarith [show ((N + N : ℕ) : ℝ) = 2 * N by push_cast; ring]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε / (2 * (N + 1))) fun a _ => ?_).trans ?_)
    · have := hg' (g0⁻¹ * ((a : RamanujanSelberg.G k r) * u))
      rw [show g⁻¹ * g0 * (g0⁻¹ * ((a : RamanujanSelberg.G k r) * u)) = g⁻¹ * ((a : RamanujanSelberg.G k r) * u) by group] at this
      exact this.le
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cc hε'.le
  rw [dist_eq_norm]
  show ‖(∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, h (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU) -
    ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, h (u.1⁻¹ * a.1 * g0)) * Z.χ u.1 ∂Z.μU‖ < ε
  rw [← integral_sub (integrable_rationalSum_mul_character Z hc hs g) (integrable_rationalSum_mul_character Z hc hs g0)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := 2 * N * (ε / (2 * (N + 1))))
    (ae_of_all _ fun u => ?_)) ?_
  · rw [← sub_mul, norm_mul, chi_norm, mul_one, S_eq h u.1 g, S_eq h u.1 g0]
    exact key u.1
  · have hm : (Z.μU.restrict Z.DU).real univ = 1 := by
      simp [Measure.real, Measure.restrict_apply MeasurableSet.univ, Z.one]
    rw [hm, mul_one]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

theorem poincareMeasurableAdditive_holds : ArtinGalois.AutomorphicHeckeAnalysis.PoincareMeasurableAdditive := by
  intro k _ _ _ r Z hr h₁ h₂ hc₁ hs₁ hc₂ hs₂
  refine ⟨(continuous_poincareSeries Z hc₁ hs₁).aestronglyMeasurable, ?_⟩
  funext g
  show ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, (h₁ + h₂) (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU =
    (∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, h₁ (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU) +
      ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, h₂ (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU
  rw [← integral_add (integrable_rationalSum_mul_character Z hc₁ hs₁ g) (integrable_rationalSum_mul_character Z hc₂ hs₂ g)]
  congr 1; funext u
  simp only [Pi.add_apply]
  rw [Summable.tsum_add (summable_poincare_terms hs₁ _ _) (summable_poincare_terms hs₂ _ _), add_mul]

end ArtinGaloisProofs.DerivativeStability
