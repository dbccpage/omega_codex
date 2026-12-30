import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.AnalyticFamilySaturation
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Basic
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.OperatorAlgebra
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Weights
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ModerateGrowth
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.SiegelSets
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.MatrixHeights
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.UnipotentDecay
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.SplitTorusIdeles
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.HeckeRecursion
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ConstantTermRecursion
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ConstantTermBounds
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.CuspidalParametrix
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.DeepParametrix
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.CompactParametrix
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.GluingParametrices
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.WeightedBanachSpace
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.LimitOfSolutions
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.LeviDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.BlockTriangular
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.IwasawaHeightTails
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.MajorantConvergence
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.CauchyBinet
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.MinorBounds
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.AbelSummation
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ConvergentSeries
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG φK adK)
namespace ConstantTermAveraging
theorem exists_average_compactQuotient {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [T2Space H] [LocallyCompactSpace H] (Γ : Subgroup H) [Countable Γ] [DiscreteTopology Γ]
    {C : Set H} (hC : IsCompact C) (h : ∀ u : H, ∃ γ ∈ Γ, γ * u ∈ C) :
    ∃ (ν : Measure (⊤ : Subgroup H)) (p : (⊤ : Subgroup H) → H) (Q : Set H), IsProbabilityMeasure ν ∧ Measurable p ∧
      IsCompact Q ∧ (∀ z, p z ∈ Q) ∧ ∀ f : H → ℂ, (∀ γ ∈ Γ, ∀ u, f (γ * u) = f u) →
        (∀ b, ∫ z, f (p z * b) ∂ν = ∫ z, f (p z) ∂ν) ∧
        ∀ τ : H ≃ₜ* H, (∀ u, u ∈ Γ ↔ τ u ∈ Γ) → ∫ z, f (τ (p z)) ∂ν = ∫ z, f (p z) ∂ν := by
  have hcl : IsClosed ((⊤ : Subgroup H) : Set H) := by simp
  have : LocallyCompactSpace (⊤ : Subgroup H) := SymplecticTransfer.locallyCompactSpace_closed_subgroup hcl
  obtain ⟨ν, E, q⟩ := WhittakerFunctionals.exists_quotient_measure_of_cocompact (Γ := Γ) (U := ⊤) (C := Subtype.val ⁻¹' C)
    (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC) fun u => by
      obtain ⟨γ, a, b⟩ := h u.1
      exact ⟨⟨γ, trivial⟩, a, b⟩
  obtain ⟨Q, hQ, hE⟩ := q.2.2.2
  have key : ∀ f : H → ℂ, ∫ z in E, f (if z ∈ Q then z.1 else 1) ∂ν = ∫ z in E, f z.1 ∂ν := fun f =>
    integral_congr_ae ((ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono fun z hz => by
      show f (if z ∈ Q then z.1 else 1) = _
      rw [if_pos (hE hz)])
  refine ⟨ν.restrict E, fun z => if z ∈ Q then z.1 else 1, insert 1 (Subtype.val '' Q), q.prob,
    Measurable.ite hQ.measurableSet measurable_subtype_coe measurable_const,
    (hQ.image continuous_subtype_val).insert 1, fun z => ?_, fun f hf => ⟨fun b => ?_, fun τ hτ => ?_⟩⟩
  · show (if z ∈ Q then z.1 else 1) ∈ _
    split_ifs with hz
    · exact .inr ⟨z, hz, rfl⟩
    · exact .inl rfl
  · rw [key f, key fun u => f (u * b)]
    exact q.integral_mul_right (f := fun u => f u.1) (fun γ hγ u => hf _ hγ _) ⟨b, trivial⟩
  · rw [key f, key fun u => f (τ u)]
    let σ : (⊤ : Subgroup H) ≃ₜ* (⊤ : Subgroup H) :=
      { toFun := fun u => ⟨τ u.1, trivial⟩
        invFun := fun u => ⟨τ.symm u.1, trivial⟩
        left_inv := fun u => Subtype.ext (τ.symm_apply_apply _)
        right_inv := fun u => Subtype.ext (τ.apply_symm_apply _)
        map_mul' := fun u v => Subtype.ext (map_mul τ _ _)
        continuous_toFun := Continuous.subtype_mk (τ.continuous.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (τ.symm.continuous.comp continuous_subtype_val) _ }
    rw [q.integral_eq (f := fun u => f u.1) (q.iso σ fun u => hτ u.1) fun γ hγ u => hf _ hγ _]
    exact (SymplecticTransfer.integral_transport σ.toHomeomorph fun u => f u.1).symm
theorem exists_additive_average_lattice {F A ι : Type} [Field F] [Countable F] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [SecondCountableTopology A] [T2Space A] [LocallyCompactSpace A] [Finite ι] (φ : F →+* A)
    (h1 : ∃ C, IsCompact C ∧ ∀ x, ∃ q, x + φ q ∈ C) (h2 : ∀ C, IsCompact C → {q | φ q ∈ C}.Finite) :
    ∃ (Z : Type) (ms : MeasurableSpace Z) (ν : Measure Z) (p : Z → ι → A) (Q : Set (ι → A)), IsProbabilityMeasure ν ∧
      @Measurable _ _ ms (borel _) p ∧ IsCompact Q ∧ (∀ z, p z ∈ Q) ∧
      ∀ f : (ι → A) → ℂ, (∀ (a : ι → F) u, f ((fun i => φ (a i)) + u) = f u) →
        (∀ b, ∫ z, f (p z + b) ∂ν = ∫ z, f (p z) ∂ν) ∧
        ∀ q : Fˣ, ∫ z, f (fun i => p z i * φ q) ∂ν = ∫ z, f (p z) ∂ν := by
  letI : MeasurableSpace (Multiplicative (ι → A)) := borel _
  haveI : BorelSpace (Multiplicative (ι → A)) := ⟨rfl⟩
  haveI : SecondCountableTopology (Multiplicative (ι → A)) := inferInstanceAs (SecondCountableTopology (ι → A))
  haveI : T2Space (Multiplicative (ι → A)) := inferInstanceAs (T2Space (ι → A))
  haveI : LocallyCompactSpace (Multiplicative (ι → A)) := inferInstanceAs (LocallyCompactSpace (ι → A))
  let r : (ι → F) → Multiplicative (ι → A) := fun a => Multiplicative.ofAdd fun i => φ (a i)
  let Γ : Subgroup (Multiplicative (ι → A)) :=
    { carrier := Set.range r
      one_mem' := ⟨0, funext fun i => map_zero φ⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, funext fun i => map_add φ _ _⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨-a, funext fun i => map_neg φ _⟩ }
  haveI : Countable Γ := (Set.countable_range r).to_subtype
  haveI : DiscreteTopology Γ := SymplecticTransfer.disc_of_inter (S := Set.range r) fun C hC => by
    have hC' : IsCompact (X := ι → A) C := hC
    refine ((Set.Finite.pi' fun i => h2 _ (hC'.image (continuous_apply i))).image r).subset ?_
    rintro _ ⟨hx, a, rfl⟩
    exact ⟨a, fun i => ⟨_, hx, rfl⟩, rfl⟩
  obtain ⟨C, hC, hc⟩ := h1
  choose c hc using hc
  obtain ⟨ν, p, Q, a1, a2, a3, a4, a5⟩ := exists_average_compactQuotient Γ (C := (Set.pi Set.univ fun _ => C : Set (ι → A)))
    (isCompact_univ_pi (X := fun _ => A) fun _ => hC) fun u =>
      ⟨_, ⟨fun i => c (u.toAdd i), rfl⟩, fun i _ => (add_comm (u.toAdd i) _ ▸ hc (u.toAdd i) :
        φ (c (u.toAdd i)) + u.toAdd i ∈ C)⟩
  refine ⟨_, _, ν, p, Q, a1, a2, a3, a4, fun f hf => ?_⟩
  obtain ⟨b1, b2⟩ := a5 f (by rintro _ ⟨a, rfl⟩ u; exact hf a u)
  refine ⟨b1, fun q => ?_⟩
  have e1 : φ q * φ (q⁻¹ : Fˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have ct : ∀ t : A, Continuous fun (u : ι → A) i => u i * t := fun t => by fun_prop
  let τ : Multiplicative (ι → A) ≃ₜ* Multiplicative (ι → A) :=
    { toFun := fun u => Multiplicative.ofAdd fun i => u.toAdd i * φ q
      invFun := fun u => Multiplicative.ofAdd fun i => u.toAdd i * φ (q⁻¹ : Fˣ)
      left_inv := fun u => funext fun i => show u.toAdd i * _ * _ = u.toAdd i by rw [mul_assoc, e1, mul_one]
      right_inv := fun u => funext fun i => show u.toAdd i * _ * _ = u.toAdd i by
        rw [mul_assoc, mul_comm (φ _), e1, mul_one]
      map_mul' := fun u v => funext fun i => add_mul _ _ _
      continuous_toFun := ct _
      continuous_invFun := ct _ }
  refine b2 τ fun u => ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨fun i => a i * q, funext fun i => map_mul φ _ _⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i * (q⁻¹ : Fˣ), funext fun i => ?_⟩
    have : φ (a i) = u.toAdd i * φ q := congrFun ha i
    show φ (_ * _) = u.toAdd i
    rw [map_mul, this, mul_assoc, e1, mul_one]
section mat
variable {A B : Type} [CommRing A] [CommRing B] {n j : ℕ}
theorem map_uni (f : A →+* B) (x : RamanujanSelberg.Blk n j → A) :
    GeneralLinearGroup.map f (RamanujanSelberg.uni x) = RamanujanSelberg.uni fun p => f (x p) := Units.ext (by
  ext a b
  show f ((1 + RamanujanSelberg.blk x : Matrix _ _ _) a b) = (1 + RamanujanSelberg.blk (fun p => f (x p)) : Matrix _ _ _) a b
  simp only [Matrix.add_apply, map_add, RamanujanSelberg.blk, of_apply, one_apply]
  split_ifs <;> simp)
theorem val_diagOnesScalar (t : Aˣ) : (diagOnesScalar j t : GL (Fin n) A).val = diagonal fun a => if a.val < j then 1 else t.val := by
  show diagonal _ * diagonal _ = _
  rw [diagonal_mul_diagonal]
  congr 1; funext a
  rw [if_pos a.2]
  split_ifs <;> simp
theorem unipotent_mul_map_diagonal (f : A →+* B) (t : Aˣ) (x : RamanujanSelberg.Blk n j → B) :
    RamanujanSelberg.uni x * GeneralLinearGroup.map f (diagOnesScalar j t) =
      GeneralLinearGroup.map f (diagOnesScalar j t) * RamanujanSelberg.uni fun p => x p * f t := Units.ext (by
  have e : (GeneralLinearGroup.map f (diagOnesScalar j t : GL (Fin n) A)).val =
      diagonal fun a => if a.val < j then 1 else f t.val := by
    show (diagOnesScalar j t : GL (Fin n) A).val.map f = _
    rw [val_diagOnesScalar, diagonal_map (map_zero f)]
    congr 1; funext a
    split_ifs <;> simp
  rw [Units.val_mul, Units.val_mul, e]
  show (1 + RamanujanSelberg.blk x) * _ = _ * (1 + RamanujanSelberg.blk fun p => x p * f t)
  rw [add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [RamanujanSelberg.blk, of_apply]
  by_cases h : a.val < j ∧ j ≤ b.val
  · rw [dif_pos h, dif_pos h, if_pos h.1, if_neg (not_lt.2 h.2), one_mul]
  · rw [dif_neg h, dif_neg h, zero_mul, mul_zero])
end mat
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
theorem adelicGLEmbedding_injective : Function.Injective (jG : G K n → _) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
theorem adelicUnipotent_rational (a : RamanujanSelberg.Blk n j → K) : (adelicUnipotent fun p => φK K (a p) : G K n) = rationalToAdelicGL₄ K _ (RamanujanSelberg.uni a) := adelicGLEmbedding_injective (by
  rw [adelicUnipotent, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, map_uni])
theorem adelicUnipotent_mul_rational_diagonal (q : Kˣ) (x : RamanujanSelberg.Blk n j → AdeleRingProduct K) : (adelicUnipotent x * rationalToAdelicGL₄ K _ (diagOnesScalar j q) : G K n) =
    rationalToAdelicGL₄ K _ (diagOnesScalar j q) * adelicUnipotent fun p => x p * φK K q := adelicGLEmbedding_injective (by
  rw [map_mul, map_mul, adelicUnipotent, adelicUnipotent, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, unipotent_mul_map_diagonal])
end ConstantTermAveraging
open ConstantTermAveraging
theorem exists_constantTerm_measure : CTe := fun hB K _ _ n j => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hadd, hc, -⟩ := hB K n
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  haveI : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.symm.toEquiv
  obtain ⟨Z, ms, ν, p, Q, a1, a2, a3, a4, a5⟩ := exists_additive_average_lattice (ι := RamanujanSelberg.Blk n j) (φK K) (adK χ).cocpt (adK χ).disc
  have inv : ∀ (φ : Fa K n), IsLeftRationalInvariant φ → ∀ y (a : RamanujanSelberg.Blk n j → K) u,
      φ (adelicUnipotent ((fun i => φK K (a i)) + u) * y) = φ (adelicUnipotent u * y) := fun φ h y a u => by
    rw [hadd, adelicUnipotent_rational, mul_assoc, h]
  refine ⟨@ConstantTermMeasure.mk K _ _ n j Z ms ν a1 p ?_ (adelicUnipotent '' Q) (a3.image (hc j)) (fun z => ⟨_, a4 z, rfl⟩)
    (fun φ _ h b y => ?_) fun φ _ h q y => ?_⟩
  · letI : MeasurableSpace (RamanujanSelberg.Blk n j → AdeleRingProduct K) := borel _
    haveI : BorelSpace (RamanujanSelberg.Blk n j → AdeleRingProduct K) := ⟨rfl⟩
    exact (hc j).measurable.comp a2
  · have := (a5 (fun u => φ (adelicUnipotent u * y)) (inv φ h y)).1 b
    simp only [hadd, mul_assoc] at this
    exact this
  · have := (a5 (fun u => φ (adelicUnipotent u * y)) (inv φ h y)).2 q
    rw [← this]
    congr 1; funext z
    rw [← mul_assoc, adelicUnipotent_mul_rational_diagonal, mul_assoc, h]
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open RankinSelbergTheory (G)
open AutomorphicRepComparison (Fa)
namespace Core
theorem memWeightedSpace_mono {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {w w' : H → ℝ} {φ : H → ℂ}
    (hp : ∀ g, 0 < w g) (hw : ∀ g, w g ≤ w' g) (h : MemWeightedSpace w φ) : MemWeightedSpace w' φ := by
  obtain ⟨b, hm, hb⟩ := h
  refine ⟨|b|, hm, fun g => (hb g).trans ?_⟩
  calc b * w g ≤ |b| * w g := mul_le_mul_of_nonneg_right (le_abs_self b) (hp g).le
    _ ≤ |b| * w' g := mul_le_mul_of_nonneg_left (hw g) (abs_nonneg b)
end Core
theorem core_main : Core' := by
  intro hB hO hW hWB hFT hF0 hM2 hE1 hE2 K _ _ r m hm hn d sec c x v hS hHk hSm
  obtain ⟨ta, hEa⟩ := hE1 K r m hm d sec c x hS
  obtain ⟨tb, hEb⟩ := hE2 K r m hm d sec c x hS
  set t₁ : ℝ := max ta tb with ht₁
  set R : ℝ := |t₁| + 2 with hR
  have hR0 : 0 < R := by have := abs_nonneg t₁; rw [hR]; linarith
  obtain ⟨N, hN⟩ := hEa R
  obtain ⟨r₀, hr₀⟩ := hWB hB hW K (∑ i, m i) c N
  obtain ⟨r₁, hr₁⟩ := hFT K (∑ i, m i) hn v d sec c R hHk hSm
  obtain ⟨-, -, -, hwg⟩ := hW hB K (∑ i, m i)
  set q : ℕ := max r₀ r₁ with hq
  obtain ⟨wm, wp, -, -, -, wc, wh, -⟩ := hwg c.re q
  have wmono : ∀ g : G K (∑ i, m i), heightWeight₂ c.re r₀ g ≤ heightWeight₂ c.re q g :=
    (hwg c.re r₀).2.2.2.2.2.2.2 q (le_max_left _ _)
  have wp0 : ∀ g : G K (∑ i, m i), 0 < heightWeight₂ c.re r₀ g := (hwg c.re r₀).2.1
  have hV : IsOpen ({t : ℂ | t₁ < t.re} ∩ Metric.ball 0 R) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hne : ({t : ℂ | t₁ < t.re} ∩ Metric.ball 0 R).Nonempty := by
    refine ⟨((t₁ + 1 : ℝ) : ℂ), ?_, ?_⟩
    · simp
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have := abs_add_le t₁ 1
      rw [abs_one] at this
      rw [hR]; linarith
  have hsol : ∀ t ∈ {t : ℂ | t₁ < t.re} ∩ Metric.ball 0 R,
      ∃ ψ : Vec d →ₗ[ℂ] Fa K (∑ i, m i), Function.Injective ψ ∧ Sol sec c t ψ ∧
        ∀ w, MemWeightedSpace (heightWeight₂ c.re q) (ψ w) := by
    rintro t ⟨ht, htR⟩
    have ht' : t₁ < t.re := ht
    have hta : ta < t.re := lt_of_le_of_lt (le_max_left _ _) ht'
    have htb : tb < t.re := lt_of_le_of_lt (le_max_right _ _) ht'
    obtain ⟨ψ, he, hs, hb⟩ := hN t hta (mem_ball_zero_iff.1 htR)
    refine ⟨ψ, ?_, hs, fun w => ?_⟩
    · refine (injective_iff_map_eq_zero ψ).2 fun w hw => hEb t htb w ?_
      rw [← he w, hw]
    · exact Core.memWeightedSpace_mono wp0 wmono
        (hr₀ (ψ w) (hs.borelLocallyBounded w).1 (hs.inv w) (hs.cen w) (hb w))
  obtain ⟨ψ, B, h1, h2, h3, h4⟩ := hF0 K (∑ i, m i) d sec c (heightWeight₂ c.re q) R _ wm wp wc hR0
    (fun t₀ ht₀ => hr₁ q (le_max_right _ _) t₀ ht₀) hV hne Set.inter_subset_right hsol
  exact hM2 hO K (∑ i, m i) d sec c (heightWeight₂ c.re q) ψ B wp wc wh h1 h2 h3 h4
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace EisensteinDomination
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

theorem countK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable

theorem count_cos : Countable (Cos K m) := by
  have := countK (K := K)
  have : Countable (Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) K) := inferInstanceAs (Countable (Fin _ → Fin _ → K))
  have : Countable (GL (Fin (∑ i, m i)) K) := Units.val_injective.countable
  infer_instance

def cosCl (γ : GL (Fin (∑ i, m i)) K) : Cos K m := Quotient.mk _ γ

theorem cl_eq {γ γ' : GL (Fin (∑ i, m i)) K} : cosCl (m := m) γ = cosCl γ' ↔ γ' * γ⁻¹ ∈ RationalParabolic₂ K m := by
  rw [cosCl, cosCl, Quotient.eq]
  exact QuotientGroup.rightRel_apply

theorem cl_out (x : Cos K m) : cosCl x.out = x := Quotient.out_eq x

theorem out_cl (γ : GL (Fin (∑ i, m i)) K) : ∃ p ∈ RationalParabolic₂ K m, γ = p * (cosCl (m := m) γ).out :=
  ⟨γ * (cosCl (m := m) γ).out⁻¹, cl_eq.1 (by rw [cl_out]), by group⟩

theorem cl_mul {p γ : GL (Fin (∑ i, m i)) K} (hp : p ∈ RationalParabolic₂ K m) : cosCl (m := m) (p * γ) = cosCl γ :=
  cl_eq.2 (by simpa using inv_mem hp)

theorem cl_tr (a d : GL (Fin (∑ i, m i)) K) : cosCl (m := m) ((cosCl (m := m) a).out * d) = cosCl (a * d) := by
  obtain ⟨p, hp, e⟩ := out_cl (m := m) a
  conv_rhs => rw [e, mul_assoc]
  exact (cl_mul hp).symm

def cosetRightTranslation (γ : GL (Fin (∑ i, m i)) K) : Cos K m ≃ Cos K m where
  toFun x := cosCl (x.out * γ)
  invFun x := cosCl (x.out * γ⁻¹)
  left_inv x := by
    show cosCl ((cosCl (x.out * γ)).out * γ⁻¹) = x
    rw [cl_tr, mul_inv_cancel_right, cl_out]
  right_inv x := by
    show cosCl ((cosCl (x.out * γ⁻¹)).out * γ) = x
    rw [cl_tr, inv_mul_cancel_right, cl_out]

section dom
variable {Φ : G K (∑ i, m i) → ℂ} {D : ℝ} {N : ℕ} {u : Cos K m → ℝ}

theorem one_le_height₄ (g : G K (∑ i, m i)) : 1 ≤ Hgt g := UnitaryWhittaker.B1.one_le_symmetricHeight _

theorem height_cont : Continuous (Hgt : G K (∑ i, m i) → ℝ) := UnitaryWhittaker.B1.continuous_Hh_jG

def IsDominatedOnCosets (Φ : G K (∑ i, m i) → ℂ) (D : ℝ) (N : ℕ) (u : Cos K m → ℝ) : Prop :=
  0 ≤ D ∧ Summable u ∧ (∀ x, 0 ≤ u x) ∧ ∀ (x : Cos K m) g, ‖Φ (rationalToAdelicGL₄ K _ x.out * g)‖ ≤ D * Hgt g ^ N * u x

theorem summable_norm_of_isDominatedOnCosets (h : IsDominatedOnCosets Φ D N u) (g : G K (∑ i, m i)) : Summable fun x : Cos K m => ‖Φ (rationalToAdelicGL₄ K _ x.out * g)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.2.2.2 · g) (h.2.1.mul_left _)

theorem summable_of_isDominatedOnCosets (h : IsDominatedOnCosets Φ D N u) (g : G K (∑ i, m i)) : Summable fun x : Cos K m => Φ (rationalToAdelicGL₄ K _ x.out * g) :=
  (summable_norm_of_isDominatedOnCosets h g).of_norm

theorem eis_cont (h : IsDominatedOnCosets Φ D N u) (cΦ : Continuous Φ) : Continuous (eis m Φ) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  set U := {g : G K (∑ i, m i) | Hgt g < Hgt g₀ + 1} with hU
  have oU : IsOpen U := isOpen_lt height_cont continuous_const
  have hc : ContinuousOn (eis m Φ) U := continuousOn_tsum
    (fun x => (cΦ.comp (continuous_const.mul continuous_id)).continuousOn)
    (h.2.1.mul_left (D * (Hgt g₀ + 1) ^ N)) fun x g hg => (h.2.2.2 x g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_height₄ g]) (le_of_lt hg) N) h.1) (h.2.2.1 x))
  exact hc.continuousAt (oU.mem_nhds (by simp [hU]))

theorem eis_bd (h : IsDominatedOnCosets Φ D N u) (g : G K (∑ i, m i)) : ‖eis m Φ g‖ ≤ (D * ∑' x, u x) * Hgt g ^ N := by
  refine (norm_tsum_le_tsum_norm (summable_norm_of_isDominatedOnCosets h g)).trans ?_
  refine ((summable_norm_of_isDominatedOnCosets h g).tsum_le_tsum (h.2.2.2 · g) (h.2.1.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]; ring

theorem eis_rat (hP : ∀ γ ∈ RationalParabolic₂ K m, ∀ g, Φ (rationalToAdelicGL₄ K _ γ * g) = Φ g) (γ : GL (Fin (∑ i, m i)) K)
    (g : G K (∑ i, m i)) : eis m Φ (rationalToAdelicGL₄ K _ γ * g) = eis m Φ g := by
  have key : ∀ x : Cos K m, Φ (rationalToAdelicGL₄ K _ x.out * (rationalToAdelicGL₄ K _ γ * g)) = Φ (rationalToAdelicGL₄ K _ (cosetRightTranslation γ x).out * g) := fun x => by
    obtain ⟨p, hp, e⟩ := out_cl (m := m) (x.out * γ)
    have e' : rationalToAdelicGL₄ K _ (x.out * γ) = rationalToAdelicGL₄ K _ p * rationalToAdelicGL₄ K _ (cosetRightTranslation γ x).out := by rw [← map_mul]; exact congrArg _ e
    rw [← mul_assoc, ← map_mul, e', mul_assoc, hP p hp]
  rw [eis, tsum_congr key]
  exact (cosetRightTranslation γ).tsum_eq fun x => Φ (rationalToAdelicGL₄ K _ x.out * g)

theorem eis_cen {z : G K (∑ i, m i)} {e : ℂ} (hc : ∀ g, z * g = g * z) (hz : ∀ g, Φ (z * g) = e * Φ g)
    (g : G K (∑ i, m i)) : eis m Φ (z * g) = e * eis m Φ g := by
  rw [eis, eis, ← tsum_mul_left]
  exact tsum_congr fun x => by rw [← hz, ← mul_assoc, ← mul_assoc, hc (rationalToAdelicGL₄ K _ x.out)]

theorem eis_add {Ψ : G K (∑ i, m i) → ℂ} {D' : ℝ} {N' : ℕ} {u' : Cos K m → ℝ} (h : IsDominatedOnCosets Φ D N u)
    (h' : IsDominatedOnCosets Ψ D' N' u') : eis m (Φ + Ψ) = eis m Φ + eis m Ψ := by
  funext g
  simp only [eis, Pi.add_apply]
  exact (summable_of_isDominatedOnCosets h g).tsum_add (summable_of_isDominatedOnCosets h' g)

theorem eis_smul (c : ℂ) : eis m (c • Φ) = c • eis m Φ := by
  funext g
  simp only [eis, Pi.smul_apply, smul_eq_mul]
  exact tsum_mul_left

theorem eis_act (o : Oper (G K (∑ i, m i))) (hmul : ∀ a b : G K (∑ i, m i), Hgt (a * b) ≤ Hgt a * Hgt b)
    (hint : ∀ g, (letI := o.ms; Integrable (fun z => o.a z * Φ (g * o.j z)) o.ν)) (h : IsDominatedOnCosets Φ D N u)
    (g : G K (∑ i, m i)) : o.act (eis m Φ) g = ∑' x : Cos K m, o.act Φ (rationalToAdelicGL₄ K _ x.out * g) := by
  let _ := o.ms
  have := count_cos (K := K) (m := m)
  obtain ⟨M, hM⟩ := o.cpt.bddAbove_image height_cont.continuousOn
  have hM' : ∀ y ∈ o.C, Hgt y ≤ M := fun y hy => hM ⟨y, hy, rfl⟩
  set F : Cos K m → o.Z → ℂ := fun x z => o.a z * Φ (rationalToAdelicGL₄ K _ x.out * g * o.j z) with hF
  have bd : ∀ x z, ‖F x z‖ ≤ ‖o.a z‖ * (D * (Hgt g * M) ^ N * u x) := by
    intro x z
    by_cases ha : o.a z = 0
    · simp [hF, ha]
    · rw [hF, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [mul_assoc]
      refine (h.2.2.2 x _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_height₄ (g * o.j z)]) ?_ N) h.1) (h.2.2.1 x))
      exact (hmul _ _).trans (mul_le_mul_of_nonneg_left (hM' _ (o.supp z ha)) (by linarith [one_le_height₄ g]))
  have ibd : ∀ x, ∫ z, ‖F x z‖ ∂o.ν ≤ (∫ z, ‖o.a z‖ ∂o.ν) * (D * (Hgt g * M) ^ N * u x) := by
    intro x
    rw [← integral_mul_const]
    exact integral_mono (hint _).norm (o.int.norm.mul_const _) (bd x)
  have hs : Summable fun x => ∫ z, ‖F x z‖ ∂o.ν :=
    Summable.of_nonneg_of_le (fun x => integral_nonneg fun _ => norm_nonneg _) ibd
      ((h.2.1.mul_left (D * (Hgt g * M) ^ N)).mul_left _)
  have e1 : o.act (eis m Φ) g = ∫ z, ∑' x, F x z ∂o.ν := by
    simp only [Oper.act, eis, hF]
    congr 1; funext z
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by rw [mul_assoc]
  rw [e1, ← integral_tsum_of_summable_integral_norm (fun x => hint _) hs]
  rfl

end dom

end EisensteinDomination
end IsobaricSumTheory

end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace EisensteinDomination
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

theorem exponent_sub_sum_le {a B C₁ e C₂ e₂ Lg lH : ℝ} {σ Tg Tγ : Fin r → ℝ} (ha : |a| ≤ B) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ B)
    (he : 0 ≤ e) (hlH : 0 ≤ lH) (hT : ∀ i, Tγ i - C₁ - e * lH ≤ Tg i) (hL : |Lg| ≤ C₂ + e₂ * lH) :
    a * Lg - ∑ i, σ i * Tg i ≤ (B * |C₂| + r * (B * |C₁|)) - ∑ i, σ i * Tγ i + (B * e₂ + r * B * e) * lH := by
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  have h1 : a * Lg ≤ B * |C₂| + B * e₂ * lH := by
    have h0 : a * Lg ≤ |a| * |Lg| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |a| * |Lg| ≤ B * (C₂ + e₂ * lH) := mul_le_mul ha hL (abs_nonneg _) hB
    have h3 : B * C₂ ≤ B * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self C₂) hB
    linarith
  have h2 : ∀ i, -(σ i * Tg i) ≤ -(σ i * Tγ i) + (B * |C₁| + B * e * lH) := by
    intro i
    obtain ⟨s0, s1⟩ := hσ i
    have h3 : C₁ + e * lH ≤ |C₁| + e * lH := by linarith [le_abs_self C₁]
    have h4 : 0 ≤ |C₁| + e * lH := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 s0
    have h6 := mul_le_mul_of_nonneg_right s1 h4
    have h7 := mul_le_mul_of_nonneg_left (hT i) s0
    linarith
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h5
  linarith

theorem sec_dom {d : ℕ} {sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)} {c : ℂ} {x : Fin r → ℝ}
    (hb : Bas) (hl : Lev) (hm : ∀ i, 0 < m i) (hsec : SecD m sec c x)
    {Hf : G K (∑ i, m i) → Fin r → ℝ} (hHf : IsIwasawaLogHeight m Hf)
    {C₁ e : ℝ} (he : 0 ≤ e) (htl : ∀ g y i, tail (Hf g) i - C₁ - e * Real.log (Hgt y) ≤ tail (Hf (g * y)) i)
    {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hsum : ∀ σ : Fin r → ℝ, (∀ i, σ₀ ≤ σ i) →
      Summable fun q : Cos K m => Real.exp (-∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i))
    {C₂ e₂ : ℝ} (hL : ∀ g : G K (∑ i, m i), |LogAbsDet g| ≤ C₂ + e₂ * Real.log (Hgt g))
    {B a : ℝ} {σ : Fin r → ℝ} {t : ℂ} (ha : |a| ≤ B) (hσ : ∀ i, σ₀ ≤ σ i ∧ σ i ≤ B)
    (hid : ∀ h : Fin r → ℝ, ∑ i, (x i + t.re * rho m i) * h i = a * ∑ i, h i - ∑ i, σ i * tail h i) (w : Vec d) :
    ∃ D, IsDominatedOnCosets (sec t w) D ⌈B * e₂ + r * B * e⌉₊
      (fun q : Cos K m => Real.exp (-∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i)) := by
  obtain ⟨-, hLm, hLr, hLk, -⟩ := hb K (∑ i, m i)
  obtain ⟨-, -, -, -, -, hl6, -, -, hiwa, -⟩ := hl hb K r m hm
  obtain ⟨Cw, hCw⟩ := hsec.bd w
  set C := max Cw 0 with hC
  have s1 : ∀ h, ‖sec t w h‖ ≤ C * Real.exp (a * LogAbsDet h - ∑ i, σ i * tail (Hf h) i) := by
    intro h
    obtain ⟨p, y, k, hk, hpy, rfl⟩ := hiwa h
    have hH := hHf.2 p y k hk hpy
    have hdet : LogAbsDet (p * k) = ∑ i, LogAbsDet (y i) := by rw [hLm, hLk k hk, add_zero, (hl6 p y hpy).2.1]
    have e0 := hid (fun i => LogAbsDet (y i))
    calc ‖sec t w (p * k)‖ ≤ Cw * Real.exp (∑ i, (x i + t.re * rho m i) * LogAbsDet (y i)) := hCw t p y k hk hpy
      _ ≤ C * Real.exp (∑ i, (x i + t.re * rho m i) * LogAbsDet (y i)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ = C * Real.exp (a * LogAbsDet (p * k) - ∑ i, σ i * tail (Hf (p * k)) i) := by rw [hH, hdet, e0]
  have hσ' : ∀ i, 0 ≤ σ i ∧ σ i ≤ B := fun i => ⟨hσ₀.trans (hσ i).1, (hσ i).2⟩
  refine ⟨C * Real.exp (B * |C₂| + r * (B * |C₁|)), ⟨by positivity, hsum σ fun i => (hσ i).1,
    fun q => (Real.exp_pos _).le, fun q g => ?_⟩⟩
  set N := ⌈B * e₂ + r * B * e⌉₊
  set lH := Real.log (Hgt g)
  have hlH : 0 ≤ lH := Real.log_nonneg (one_le_height₄ g)
  have hdet : LogAbsDet (rationalToAdelicGL₄ K _ q.out * g) = LogAbsDet g := by rw [hLm, hLr, zero_add]
  have hE := exponent_sub_sum_le (Lg := LogAbsDet g) (Tg := fun i => tail (Hf (rationalToAdelicGL₄ K _ q.out * g)) i)
    (Tγ := fun i => tail (Hf (rationalToAdelicGL₄ K _ q.out)) i) ha hσ' he hlH (fun i => htl _ g i) (hL g)
  have hN : (B * e₂ + r * B * e) * lH ≤ N * lH := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlH
  have hpow : Real.exp (N * lH) = Hgt g ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith [one_le_height₄ g])]
  have hC0 : 0 ≤ C := le_max_right _ _
  calc ‖sec t w (rationalToAdelicGL₄ K _ q.out * g)‖
      ≤ C * Real.exp (a * LogAbsDet g - ∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out * g)) i) := by rw [← hdet]; exact s1 _
    _ ≤ C * Real.exp ((B * |C₂| + r * (B * |C₁|)) + N * lH + -∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC0
    _ = C * Real.exp (B * |C₂| + r * (B * |C₁|)) * Hgt g ^ N *
          Real.exp (-∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i) := by
        rw [Real.exp_add, Real.exp_add, hpow]; ring

end EisensteinDomination

theorem eisensteinDominationOfInputs_holds : EisensteinDominationOfInputs := by
  intro hb ho hl hx ht1 hes hmaj K _ _ r m hm d sec c x hsec
  obtain ⟨Hf, hHf⟩ := hx hb hl K r m hm
  obtain ⟨C₁, e, he, htl, -⟩ := ht1 hb hl K r m hm Hf hHf
  obtain ⟨σ₀, hσ₀, hsum⟩ := hes hb hl K r m hm Hf hHf
  have hrho := (hl hb K r m hm).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨t₁, -, hR⟩ := hmaj r (rho m) x σ₀ hrho
  obtain ⟨-, -, -, -, -, -, -, -, hcomm, -, -, -, -, -, -, -, hmul, ⟨C₂, e₂, -, hL⟩, -⟩ := hb K (∑ i, m i)
  obtain ⟨hloc, -, hop, -⟩ := ho K (∑ i, m i)
  refine ⟨t₁, fun R => ?_⟩
  obtain ⟨B, hB⟩ := hR R
  refine ⟨⌈B * e₂ + r * B * e⌉₊, fun t ht hRt => ?_⟩
  obtain ⟨a, σ, ha, hσ, hid⟩ := hB t.re ht (lt_of_le_of_lt (Complex.re_le_norm t) hRt)
  have hd := EisensteinDomination.sec_dom hb hl hm hsec hHf he htl hσ₀ hsum hL ha hσ hid
  choose D hD using hd
  let ψ : Vec d →ₗ[ℂ] Fa K (∑ i, m i) :=
    { toFun := fun w => eis m (sec t w)
      map_add' := fun w w' => by simp only [map_add]; exact EisensteinDomination.eis_add (hD w) (hD w')
      map_smul' := fun c w => by simp only [map_smul, RingHom.id_apply]; exact EisensteinDomination.eis_smul c }
  refine ⟨ψ, fun w => rfl, ⟨fun w => hloc _ (EisensteinDomination.eis_cont (hD w) (hsec.cont t w)),
    fun w γ g => EisensteinDomination.eis_rat (hsec.ratP t w) γ g, fun w τ g => EisensteinDomination.eis_cen (hcomm τ) (hsec.cen t w τ) g,
    fun o A hA w => ?_⟩, fun w => ⟨_, EisensteinDomination.eis_bd (hD w)⟩⟩
  funext g
  show o.act (eis m (sec t w)) g = eis m (sec t (A t w)) g
  rw [EisensteinDomination.eis_act o hmul (fun g => (hop o (sec t w)).2.2.2.2 g (hloc _ (hsec.cont t w))) (hD w) g, hA.2 t w]
  rfl

end IsobaricSumTheory

end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace NormOneProjectionMeasurable
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_normOneProjection (hB : Bas) : Continuous (normOneProjection : G K n → G K n) := by
  obtain ⟨hL, -, -, -, -, hS, -, hA, -⟩ := hB K n
  have h1 : Continuous fun τ : ℝ => (aSc τ : G K n) := by
    have : (fun τ : ℝ => (aSc τ : G K n)) = fun τ : ℝ => splitTorusElement fun _ => τ := funext hS
    rw [this]
    exact hA.comp (continuous_pi fun _ => continuous_id)
  have h2 : Continuous fun y : G K n => -(LogAbsDet y / (dK K * n)) := (hL.div_const _).neg
  exact (h1.comp h2).mul continuous_id
theorem piece_meas (hB : Bas) (C : Set (G K n)) (hC : IsCompact C) : MeasurableSet {y : G K n | normOneProjection y ∈ C} :=
  (continuous_normOneProjection hB).measurable hC.measurableSet
end NormOneProjectionMeasurable
theorem cosetSum_convergence_of_basics : CosetSumConvergenceOfInputs := by
  intro hB hW hS hPA hPB hO hG K _ _ n hn v d sec c R hH hM
  obtain ⟨⟨Ω, Ck, c₀, hD, hcov⟩, hrest⟩ := hS hB K n hn
  have h1 : ∀ i : Fin n, ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ t₀ : ℂ, ‖t₀‖ < R → 0 < i.val → ∀ δ > (0 : ℝ),
      ∃ T, HasLocalParametrix (Sol sec c) (heightWeight₂ c.re r) t₀ (Deep Ω Ck c₀ i.val T) δ := by
    intro i
    by_cases h0 : 0 < i.val
    · obtain ⟨r₁, h⟩ := hPA K n v i.val h0 i.isLt d sec c Ω Ck c₀ R hD hH hM
      exact ⟨r₁, fun r hr t₀ ht _ => h r hr t₀ ht⟩
    · exact ⟨0, fun r _ t₀ _ h => absurd h h0⟩
  choose r₁ hr₁ using h1
  refine ⟨Finset.univ.sup r₁, fun r hr t₀ ht₀ => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : (0 : ℝ) < 1 / (2 * n) := by positivity
  have h2 : ∀ i : Fin n, ∃ T, 0 < i.val → HasLocalParametrix (Sol sec c) (heightWeight₂ c.re r) t₀ (Deep Ω Ck c₀ i.val T) (1 / (2 * n)) := by
    intro i
    by_cases h0 : 0 < i.val
    · obtain ⟨T, h⟩ := hr₁ i r (le_trans (Finset.le_sup (Finset.mem_univ i)) hr) t₀ ht₀ h0 _ hδ
      exact ⟨T, fun _ => h⟩
    · exact ⟨0, fun h => absurd h h0⟩
  choose T hT using h2
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨-, C, hC, hcut⟩ := hrest Ω Ck c₀ hD (Finset.univ.sup' hne T)
  obtain ⟨-, -, -, hw⟩ := hW hB K n
  obtain ⟨-, hpos, hinv, -⟩ := hw c.re r
  have hfin := hG K n d (Sol sec c) (heightWeight₂ c.re r) t₀ n
    (fun i => if i.val = 0 then {y | normOneProjection y ∈ C} else Deep Ω Ck c₀ i.val (T i))
    (fun _ => 1 / (2 * (n : ℝ))) (fun t ψ h w => h.inv w) hpos hinv
    (by
      intro i
      by_cases h : i.val = 0
      · simp only [if_pos h]
        exact NormOneProjectionMeasurable.piece_meas hB C hC
      · simp only [if_neg h]
        exact (hrest Ω Ck c₀ hD (T i)).1 i.val)
    (by
      intro g
      obtain ⟨γ, τ, hs⟩ := hcov g
      by_cases h : ∀ j, 0 < j → j < n → ¬ Gap j τ (Finset.univ.sup' hne T)
      · refine ⟨γ, ⟨0, hn⟩, ?_⟩
        simp only [if_true]
        exact hcut _ τ hs h
      · push Not at h
        obtain ⟨j, hj0, hjn, hg⟩ := h
        refine ⟨γ, ⟨j, hjn⟩, ?_⟩
        simp only [if_neg (Nat.pos_iff_ne_zero.mp hj0)]
        exact ⟨τ, hs, fun a b ha hb =>
          le_trans (Finset.le_sup' T (Finset.mem_univ (⟨j, hjn⟩ : Fin n))) (hg a b ha hb)⟩)
    (by
      intro i
      by_cases h : i.val = 0
      · simp only [if_pos h]
        exact hPB hB hO hW K n hn d sec c r C hC hM t₀ _ hδ
      · simp only [if_neg h]
        exact hT i (Nat.pos_iff_ne_zero.mpr h))
  have hsum : ∑ _i : Fin n, 1 / (2 * (n : ℝ)) = 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsum] at hfin
  exact hfin
end IsobaricSumTheory
end
end
section
namespace IsobaricSumTheory
theorem rec_all : Rec := recursionOfHeckeRecursion_holds operator_algebra_properties heckeRecursionConstantTerm_holds bas_main
theorem siegelParametrix_holds : SiegelParametrix := deep_parametrix_holds operator_algebra_properties exists_constantTerm_measure bas_main rec_all (parametrixRecursionTerm_holds bas_main wt1_main weightBoundOnSiegelSet_holds split_torus_powers_holds)
  (parametrix_cuspidal_part bas_main operator_algebra_properties wt1_main dec_main)
theorem cosetSum_convergence : NormOneProjectionMeasurable := cosetSum_convergence_of_basics bas_main wt1_main sieg_main siegelParametrix_holds parametrix_compact_part operator_algebra_properties glue_main
theorem eisensteinDomination_holds : EisensteinDomination := eisensteinDominationOfInputs_holds bas_main operator_algebra_properties lev_main blockTriangular_main_statement tl1_main eisenstein_majorant_convergence_holds abelSummationBound_holds
theorem eisensteinLargeParameter_holds : EisensteinLargeParameter := eis2_main bas_main lev_main blockTriangular_main_statement tl1_main eisenstein_majorant_convergence_holds tl2_main rhoSumGap_holds abelSummationBound_holds
theorem core_all : Core :=
  core_main bas_main operator_algebra_properties wt1_main moderateGrowth_mem_weighted_space cosetSum_convergence (weightedBoundedFunctions_holds saturation_main operator_algebra_properties) limitOfSolutions_holds eisensteinDomination_holds eisensteinLargeParameter_holds
end IsobaricSumTheory
end
