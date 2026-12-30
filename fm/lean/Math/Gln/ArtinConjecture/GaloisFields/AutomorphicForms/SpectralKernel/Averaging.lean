import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureAveraging
open ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities

section asm
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem sobolev_anti_order₂ [IsTotallyComplex k] (Z : Fix k r) {j j' : ℕ} {B : ℝ} {w : RamanujanSelberg.G k r → ℂ} (H : Z.Sob j B w) (hj : j' ≤ j) :
    Z.Sob j' B w := fun l hl =>
  let ⟨a, b, c⟩ := H l (hl.trans hj)
  ⟨a, b, fun h => c (lt_of_lt_of_le h hj)⟩

theorem hyp_mono [IsTotallyComplex k] (Z : Fix k r) {j j' : ℕ} {Sg T : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ}
    (H : SobolevTestHypotheses Z j Sg T h₀) (hj : j' ≤ j) : SobolevTestHypotheses Z j' Sg T h₀ := by
  obtain ⟨a, b, c, d, e, f⟩ := H
  refine ⟨a, b, c, d, fun h h1 h2 => ?_, f⟩
  obtain ⟨L, B, hL, hB, i, l, s, g⟩ := e h h1 h2
  exact ⟨L, B, hL, hB, i, l, sobolev_anti_order₂ Z s hj, g⟩

theorem lc_of_inv {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {U : Subgroup G}
    (hUo : IsOpen (U : Set G)) {h : G → ℂ} (hinv : ∀ y, ∀ u ∈ U, h (y * u) = h y) : IsLocallyConstant h := by
  refine (IsLocallyConstant.iff_exists_open h).2 fun x => ⟨{z | x⁻¹ * z ∈ U}, ?_, ?_, ?_⟩
  · exact hUo.preimage (continuous_const.mul continuous_id)
  · simp [U.one_mem]
  · intro x' hx'
    have := hinv x _ hx'
    simpa [mul_inv_cancel_left] using this

theorem ind_mul {G : Type} [Group G] {U : Subgroup G} {y u : G} (hu : u ∈ U) : leftCosetIndicator U (y * u) = leftCosetIndicator U y := by
  funext z
  simp only [leftCosetIndicator, mul_inv_rev, mul_assoc]
  rw [Subgroup.mul_mem_cancel_left U (U.inv_mem hu)]

theorem ind_inv {G : Type} [Group G] (U : Subgroup G) (y : G) : ∀ z, ∀ u ∈ U, leftCosetIndicator U y (z * u) = leftCosetIndicator U y z := by
  intro z u hu
  simp only [leftCosetIndicator, ← mul_assoc]
  rw [Subgroup.mul_mem_cancel_right U hu]

theorem ind_lc {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {U : Subgroup G}
    (hUo : IsOpen (U : Set G)) (y : G) : IsLocallyConstant (leftCosetIndicator U y) := lc_of_inv hUo (ind_inv U y)

theorem ind_cs {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [T2Space G] {U : Subgroup G}
    (hUc : IsCompact (U : Set G)) (y : G) : HasCompactSupport (leftCosetIndicator U y) := by
  refine HasCompactSupport.intro (K := (fun z => y * z) '' (U : Set G))
    (hUc.image (continuous_const.mul continuous_id)) fun z hz => ?_
  have : y⁻¹ * z ∉ U := fun h => hz ⟨_, h, by simp⟩
  simp [leftCosetIndicator, this]

theorem div_const_mem_whittakerModel₂ {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (t : ℂ)
    (hW : W ∈ σ.Wh ψ) : (fun a => W a / t) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨t⁻¹ • Λ, a, fun u h1 h2 b => ?_, ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u h1 h2 b]; ring
  · funext g; simp [div_eq_mul_inv, mul_comm]
end asm

section gen
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem ind_eq (U : Subgroup G) (b z : G) : leftCosetIndicator U b z = if (b : G ⧸ U) = z then 1 else 0 := by
  simp only [leftCosetIndicator, QuotientGroup.eq]

theorem ind_out (U : Subgroup G) (q : G ⧸ U) (z : G) : leftCosetIndicator U q.out z = if q = z then 1 else 0 := by
  rw [ind_eq, QuotientGroup.out_eq']

theorem inv_out {U : Subgroup G} {φ : G → ℂ} (hinv : ∀ y, ∀ u ∈ U, φ (y * u) = φ y) (z : G) :
    φ (QuotientGroup.mk (s := U) z).out = φ z := by
  have h1 : ((QuotientGroup.mk (s := U) z).out : G ⧸ U) = z := QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at h1
  have := hinv (QuotientGroup.mk (s := U) z).out _ h1
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem fin_cosets {U : Subgroup G} (hUo : IsOpen (U : Set G)) {h : G → ℂ} (hcs : HasCompactSupport h) :
    ((QuotientGroup.mk '' tsupport h : Set (G ⧸ U))).Finite := by
  obtain ⟨t, ht⟩ := hcs.isCompact.elim_finite_subcover (fun y : G => {z | y⁻¹ * z ∈ U})
    (fun y => hUo.preimage (continuous_const.mul continuous_id)) (fun z _ => Set.mem_iUnion.2 ⟨z, by simp [U.one_mem]⟩)
  refine (t.finite_toSet.image (QuotientGroup.mk (s := U))).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.1 (ht hz)
  exact ⟨y, hy, (QuotientGroup.eq.2 hyz)⟩

theorem decomp {U : Subgroup G} {h φ : G → ℂ} (F : Finset (G ⧸ U))
    (hF : ∀ z, z ∈ tsupport h → (z : G ⧸ U) ∈ F)
    (hinv : ∀ y, ∀ u ∈ U, h (y * u) = h y) (hφ : ∀ y, ∀ u ∈ U, φ (y * u) = φ y) (z : G) :
    h z * φ z = ∑ q ∈ F, h q.out * φ q.out * leftCosetIndicator U q.out z := by
  simp only [ind_out, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hz
  · rw [inv_out hinv, inv_out hφ]
  · have : z ∉ tsupport h := fun h' => hz (hF z h')
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]

theorem avg_gen (U : Subgroup G) (μ : Measure G) [μ.IsHaarMeasure] (hUo : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G)) (L : (G → ℂ) →ₗ[ℂ] ℂ) (h : G → ℂ) (hcs : HasCompactSupport h)
    (hinv : ∀ y, ∀ u ∈ U, h (y * u) = h y) :
    ∫ y, h y * (L (leftCosetIndicator U y) / (μ U).toReal) ∂μ = L h := by
  set F := (fin_cosets (U := U) hUo hcs).toFinset
  have hF : ∀ z, z ∈ tsupport h → (z : G ⧸ U) ∈ F := fun z hz => by
    simp only [F, Set.Finite.mem_toFinset]; exact ⟨z, hz, rfl⟩
  have hφ : ∀ y, ∀ u ∈ U, L (leftCosetIndicator U (y * u)) / (μ U).toReal = L (leftCosetIndicator U y) / (μ U).toReal := by
    intro y u hu; rw [ind_mul hu]
  have h1 : ∀ y, ∀ u ∈ U, (fun _ : G => (1 : ℂ)) (y * u) = (fun _ : G => (1 : ℂ)) y := fun _ _ _ => rfl
  have hL : h = ∑ q ∈ F, h q.out • leftCosetIndicator U q.out := by
    funext z
    have := decomp (φ := fun _ => (1 : ℂ)) F hF hinv h1 z
    simp only [mul_one] at this
    rw [this, Finset.sum_apply]; simp [smul_eq_mul]
  have hpos : (μ U).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(hUo.measure_pos μ ⟨1, U.one_mem⟩).ne', hUc.measure_lt_top.ne⟩
  have hmeasU : MeasurableSet (U : Set G) := hUo.measurableSet
  have hind : ∀ b : G, leftCosetIndicator U b = Set.indicator {z | b⁻¹ * z ∈ U} (fun _ => (1 : ℂ)) := by
    intro b; funext z; simp [leftCosetIndicator, Set.indicator]
  have hmb : ∀ b : G, MeasurableSet {z : G | b⁻¹ * z ∈ U} := fun b =>
    hmeasU.preimage (measurable_const_mul b⁻¹)
  have hvol : ∀ b : G, μ {z : G | b⁻¹ * z ∈ U} = μ U := fun b => measure_preimage_mul μ b⁻¹ (U : Set G)
  have hint : ∀ b : G, Integrable (leftCosetIndicator U b) μ := by
    intro b; rw [hind b]
    exact (integrableOn_const (by rw [hvol]; exact hUc.measure_lt_top.ne)).integrable_indicator (hmb b)
  have hI : ∀ b : G, ∫ z, leftCosetIndicator U b z ∂μ = (μ U).toReal := by
    intro b; rw [hind b, integral_indicator_const _ (hmb b)]; simp [Measure.real, hvol]
  calc ∫ y, h y * (L (leftCosetIndicator U y) / (μ U).toReal) ∂μ
      = ∫ y, ∑ q ∈ F, h q.out * (L (leftCosetIndicator U q.out) / (μ U).toReal) * leftCosetIndicator U q.out y ∂μ := by
        congr 1; funext y; exact decomp (φ := fun y => L (leftCosetIndicator U y) / (μ U).toReal) F hF hinv hφ y
    _ = ∑ q ∈ F, h q.out * (L (leftCosetIndicator U q.out) / (μ U).toReal) * (μ U).toReal := by
        rw [integral_finsetSum _ (fun q _ => (hint q.out).const_mul _)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_const_mul, hI]
    _ = L h := by
        conv_rhs => rw [hL]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul, smul_eq_mul, mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hpos)]
end gen

theorem invariantSumOfCosetIndicators_holds : InvariantSumOfCosetIndicators := by
  intro k _ _ r T U μ hH hUo hUc L h hcs hinv
  have : BorelSpace (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r) := ⟨rfl⟩
  exact avg_gen U μ hUo hUc L h hcs hinv
end ArtinGaloisProofs.SpectralMeasureAveraging
