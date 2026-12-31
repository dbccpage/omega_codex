import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecaySiegelSets
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Gln.Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.UniformGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BumpFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Smoothing
section
open NumberField MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT.ArchimedeanLatticeCuspMeans
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory.A2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc uX_val_eq_self_of_rad)
open RankinSelbergTheory.A1 (localChart_matrixRealisation matrixRealisation_inv_mul Sm.at norm_aff isOpen_range_rI)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem red {r : ℕ} (x : Fin r → ℝ) : ∃ k : Fin r → ℤ, (x + fun i => (k i : ℝ)) ∈ Icc (0 : Fin r → ℝ) 1 :=
  ⟨fun i => -⌊x i⌋, fun i => by
    have := Int.floor_le (x i); simp only [Pi.zero_apply, Pi.add_apply]; push_cast; linarith,
    fun i => by
    have := Int.lt_floor_add_one (x i); simp only [Pi.one_apply, Pi.add_apply]; push_cast; linarith⟩

theorem per_cube {r : ℕ} {f : (Fin r → ℝ) → ℂ} (hp : Per f) {M : ℝ}
    (h : ∀ x ∈ Icc (0 : Fin r → ℝ) 1, ‖f x‖ ≤ M) (x : Fin r → ℝ) : ‖f x‖ ≤ M := by
  obtain ⟨k, hk⟩ := red x
  rw [← hp k x]; exact h _ hk

theorem F_bdd {N : ℕ} (hN : 0 < N) {F : AdelicMatrix₃ K m → ℂ} (hF : Continuous F) (hrat : ∀ q z, F (rationalAdelicMatrix q + z) = F z)
    (hfin : ∀ y, EntriesDivisibleBy N y → ∀ z, F (z + finiteMatrixInclusion y) = F z) : ∃ B, ∀ z, ‖F z‖ ≤ B := by
  have hc : Continuous fun s : Fin (rk K m) → ℝ => F (inc (RankinSelbergTheory.A2.LL K m N s)) :=
    hF.comp (inc_cont.comp (RankinSelbergTheory.A2.LL K m N).continuous)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : Fin (rk K m) → ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, fun w => ?_⟩
  obtain ⟨q, hq⟩ := approx_M N (Matrix.of fun a c => (w a c).2)
  obtain ⟨a', ha'⟩ := LL_surjective (K := K) (m := m) hN (Matrix.of fun a c => (w a c).1 - (φK K (q a c)).1)
  have e : w = rationalAdelicMatrix q + (inc (RankinSelbergTheory.A2.LL K m N a') + finiteMatrixInclusion ((Matrix.of fun a c => (w a c).2) - fp q)) := by
    funext a c
    refine Prod.ext ?_ ?_
    · show (w a c).1 = (φK K (q a c)).1 + (RankinSelbergTheory.A2.LL K m N a' a c + 0)
      simp only [ha', Matrix.of_apply, add_zero]; abel
    · show (w a c).2 = (φK K (q a c)).2 + (0 + ((w a c).2 - (φK K (q a c)).2))
      abel
  rw [e, hrat, hfin _ hq]
  exact per_cube (periodic_comp_latticeMap hrat hfin) hB a'

theorem mean_phi' {φ : RankinSelbergTheory.G K m → ℂ} (hφ : RankinSelbergTheory.Cu φ) {U : Subgroup (RankinSelbergTheory.GF K m)} (hU : RankinSelbergTheory.Fix U φ)
    (b : Fin m) (hb : ∃ c, b < c) {N : ℕ} (hN : 0 < N) (g : RankinSelbergTheory.G K m) (hg : ∀ y, EntriesDivisibleBy N y → g.2⁻¹ * uX b y * g.2 ∈ U) :
    ∫ s in Icc (0 : Fin (rk K m) → ℝ) 1, φ (uB b (inc (RankinSelbergTheory.A2.LL K m N s)) * g) = 0 := by
  obtain ⟨ν, E, hQ⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot (F := K) (n := m) (wc b)
  have hrat : ∀ q z, φ (uB b (rationalAdelicMatrix q + z) * g) = φ (uB b z * g) := fun q z => by
    rw [uB_map_add, uB_ratM, mul_assoc, hφ.inv]
  have hfin : ∀ y, EntriesDivisibleBy N y → ∀ z, φ (uB b (z + finiteMatrixInclusion y) * g) = φ (uB b z * g) := fun y hy z => by
    rw [uB_map_add, uB_finiteMatrixInclusion]
    have : (((1 : RankinSelbergTheory.ArchimedeanGL₃ K m), uX b y) : RankinSelbergTheory.G K m) * g = g * (((1 : RankinSelbergTheory.ArchimedeanGL₃ K m), g.2⁻¹ * uX b y * g.2) : RankinSelbergTheory.G K m) :=
      Prod.ext (by simp) (by simp [mul_assoc])
    rw [mul_assoc, this, ← mul_assoc, hU _ (hg y hy)]
  have hc : Continuous fun z => φ (uB b z * g) := hφ.cont.comp ((continuous_uB b).mul continuous_const)
  obtain ⟨B, hB⟩ := F_bdd hN hc hrat hfin
  refine integral_cube_latticeMap_eq_zero (F := fun z => φ (uB b z * g)) hN hc hB hrat hfin hQ.2.2.1 (fun u => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH u.1).val) ?_ (fun z => ?_)
  · exact Units.continuous_val.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.continuous.comp continuous_subtype_val)
  · have := hφ.cuspidalTranslate (uB b z * g) b hb ν E hQ 1
    refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) this
    show φ (uB b (_ + z) * g) = φ ((u.1 * 1).1 * (uB b z * g))
    rw [mul_one, uB_map_add, mul_assoc]
    congr 2
    show LocalHarmonicAnalysis.FlathNumberField.tG (uX b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH u.1).val) = u.1.1
    rw [uX_val_eq_self_of_rad (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.1 u.2)]; rfl

theorem bd_g0' {φ : RankinSelbergTheory.G K m → ℂ} (hφ : RankinSelbergTheory.Cu φ) (hs : RankinSelbergTheory.Sm φ) {U : Subgroup (RankinSelbergTheory.GF K m)} (hU : RankinSelbergTheory.Fix U φ) (j : ℕ)
    {M : ℝ} (b : Fin m) (hb : ∃ c, b < c) {N : ℕ} (hN : 0 < N) (g : RankinSelbergTheory.G K m)
    (hg : ∀ y, EntriesDivisibleBy N y → g.2⁻¹ * uX b y * g.2 ∈ U)
    (hM : ∀ s0 ∈ Icc (0 : Fin (rk K m) → ℝ) 1,
      ‖iteratedFDeriv ℝ j (RankinSelbergTheory.lc φ (uB b (inc (RankinSelbergTheory.A2.LL K m N s0)) * g)) 1‖ ≤ M) :
    ‖φ g‖ ≤ (2 * rk K m) ^ j * (M * ‖Aop b N g‖ ^ j) := by
  set f : (Fin (rk K m) → ℝ) → ℂ := fun s => φ (uB b (inc (RankinSelbergTheory.A2.LL K m N s)) * g) with hf
  have f0 : f 0 = φ g := by simp only [hf, map_zero, inc_zero, uB_zero_eq_one, one_mul]
  have hrat : ∀ q z, φ (uB b (rationalAdelicMatrix q + z) * g) = φ (uB b z * g) := fun q z => by
    rw [uB_map_add, uB_ratM, mul_assoc, hφ.inv]
  have hfin : ∀ y, EntriesDivisibleBy N y → ∀ z, φ (uB b (z + finiteMatrixInclusion y) * g) = φ (uB b z * g) := fun y hy z => by
    rw [uB_map_add, uB_finiteMatrixInclusion]
    have : (((1 : RankinSelbergTheory.ArchimedeanGL₃ K m), uX b y) : RankinSelbergTheory.G K m) * g = g * (((1 : RankinSelbergTheory.ArchimedeanGL₃ K m), g.2⁻¹ * uX b y * g.2) : RankinSelbergTheory.G K m) :=
      Prod.ext (by simp) (by simp [mul_assoc])
    rw [mul_assoc, this, ← mul_assoc, hU _ (hg y hy)]
  have hper : Per f := periodic_comp_latticeMap (F := fun z => φ (uB b z * g)) hrat hfin
  have hmean : ∫ s in Icc (0 : Fin (rk K m) → ℝ) 1, f s = 0 := mean_phi' hφ hU b hb hN g hg
  have loc : ∀ s0, f = fun s => RankinSelbergTheory.lc φ (uB b (inc (RankinSelbergTheory.A2.LL K m N s0)) * g) (Aop b N g s + (1 - Aop b N g s0)) :=
    fun s0 => funext fun s => f_eq φ b N g s0 s
  have one : ∀ s0, Aop b N g s0 + (1 - Aop b N g s0) = 1 := fun s0 => add_sub_cancel _ _
  have hcd : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun s0 => by
    have h1 := Sm.at hs (uB b (inc (RankinSelbergTheory.A2.LL K m N s0)) * g) 1
    rw [map_one] at h1
    rw [loc s0]
    have h2 : ContDiffAt ℝ ∞ (RankinSelbergTheory.lc φ (uB b (inc (RankinSelbergTheory.A2.LL K m N s0)) * g)) (Aop b N g s0 + (1 - Aop b N g s0)) := by
      rw [one s0]; exact h1
    exact ContDiffAt.comp (f := fun s => Aop b N g s + (1 - Aop b N g s0)) s0 h2
      ((Aop b N g).contDiff.add contDiff_const).contDiffAt
  have hcube : ∀ s0 ∈ Icc (0 : Fin (rk K m) → ℝ) 1, ‖iteratedFDeriv ℝ j f s0‖ ≤ M * ‖Aop b N g‖ ^ j := fun s0 h0 => by
    rw [loc s0]
    refine (norm_aff isOpen_range_rI (hs _) (Aop b N g) (1 - Aop b N g s0) (by rw [one s0]; exact ⟨1, map_one _⟩) j).trans ?_
    rw [one s0]
    exact mul_le_mul_of_nonneg_right (hM s0 h0) (by positivity)
  have hder : ∀ s0, ‖iteratedFDeriv ℝ j f s0‖ ≤ M * ‖Aop b N g‖ ^ j := fun s0 => by
    obtain ⟨k, hk⟩ := red s0
    have e : (fun z => f (z + fun i => (k i : ℝ))) = f := funext (hper k)
    have h3 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) j (fun i => (k i : ℝ)) (x := s0)
    rw [e] at h3
    rw [h3]; exact hcube _ hk
  have := per_bd j f hcd hper hmean _ hder 0
  rwa [f0] at this

theorem csp_of_cuspidal {Φ : G1 K (Fin m) → ℂ} (h : SymplecticTransfer.Cuspidal (Γ1 K (Fin m)) (𝒩 K (Fin m)) Φ) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.HasVanishingConstantTerms₂ Φ :=
  fun c hc => h _ ⟨c, hc, Subgroup.ext fun u => by
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
    refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
      ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl⟩

theorem cu {φ : AdelicGLTwo₄ K → ℂ} (h : IsAdelicModerateCuspForm φ) : RankinSelbergTheory.Cu φ where
  cont := h.cont
  inv := h.inv
  cuspidalTranslate g := fun b hb ν E q y => by
    obtain ⟨c, -, hc⟩ := h.cen (aI (AutomorphicRepresentationsGL.tG g))
    have key : ∀ x : AdelicGLTwo₄ K, φ (x * g) = c * φ (x * (pj g).1) := fun x => by
      have e : x * g = scA (aI (AutomorphicRepresentationsGL.tG g)) * (x * (pj g).1) := by
        calc x * g = x * (scA (aI (AutomorphicRepresentationsGL.tG g)) * (pj g).1) := by rw [adelicScalar_mul_normOneProj]
          _ = _ := by rw [← mul_assoc, ← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm (aI (AutomorphicRepresentationsGL.tG g)) x]
      rw [e, hc]
    have z := csp_of_cuspidal h.cusp b hb ν E q (y * pj g)
    calc ∫ u in E, res1 (SymplecticTransfer.rt g φ) (u.1 * y) ∂ν = ∫ u in E, c * res1 φ (u.1 * (y * pj g)) ∂ν :=
          integral_congr_ae (.of_forall fun u => by
            show φ ((u.1 * y).1 * g) = c * φ (u.1 * (y * pj g)).1
            rw [key, ← mul_assoc]; rfl)
      _ = 0 := by rw [integral_const_mul, z, mul_zero]

end GT.ArchimedeanLatticeCuspMeans
end
end
section
open NumberField MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT.ArchimedeanLatticeCuspMeans
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory.A2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT matL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def rho (x : GL (Fin m) (AdeleRingProduct K)) : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K m := RankinSelbergTheory.rI (LocalHarmonicAnalysis.FlathNumberField.tG x : RankinSelbergTheory.G K m).1
theorem rho_eq (x : GL (Fin m) (AdeleRingProduct K)) : rho x = Tr (matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) x) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> ext a c <;> rfl
theorem rho_mul (a b : GL (Fin m) (AdeleRingProduct K)) : rho (a * b) = rho a * rho b := by
  rw [rho, RankinSelbergTheory.A2.ofAdelicGL_mul]; exact map_mul _ _ _
theorem rho_le (x : GL (Fin m) (AdeleRingProduct K)) : ‖rho x‖ ≤ m * ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) x‖ := by
  rw [rho_eq]; exact Tr_le _
theorem ht_eq (x : GL (Fin m) (AdeleRingProduct K)) : ArchimedeanWhittakerTheory.ht (LocalHarmonicAnalysis.FlathNumberField.tG x : RankinSelbergTheory.G K m).1 = 1 + ‖rho x‖ + ‖rho x⁻¹‖ := by
  have : (LocalHarmonicAnalysis.FlathNumberField.tG x⁻¹ : RankinSelbergTheory.G K m) = (LocalHarmonicAnalysis.FlathNumberField.tG x)⁻¹ := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
    rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, map_inv, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])
  rw [ArchimedeanWhittakerTheory.ht, rho, rho, this]; rfl
theorem rho3 (a b c : GL (Fin m) (AdeleRingProduct K)) {R E R' : ℝ} (ha : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) a‖ ≤ R)
    (hb : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) b‖ ≤ E) (hc : ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) c‖ ≤ R') :
    ‖rho (a * b * c)‖ ≤ m * R * (m * E) * (m * R') := by
  rw [rho_mul, rho_mul]
  have h1 := (rho_le a).trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m))
  have h2 := (rho_le b).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m))
  have h3 := (rho_le c).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m))
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) ?_)) h3
    (norm_nonneg _) ?_)
  · exact (norm_nonneg _).trans h1
  · exact mul_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2)

theorem ht_bd {A S : Set (GL (Fin m) (AdeleRingProduct K))} (hA : IsCompact A) (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ u ∈ A, ∀ y ∈ S, ∀ (t : Fin m → ℝ) (T : ℝ), 0 ≤ T → (∀ i, |t i| ≤ T) →
      ArchimedeanWhittakerTheory.ht (LocalHarmonicAnalysis.FlathNumberField.tG (u * aT t * y) : RankinSelbergTheory.G K m).1 ≤ C * Real.exp T := by
  obtain ⟨R0', hR0⟩ := (hA.union (hA.image continuous_inv)).exists_bound_of_continuousOn
    (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂ (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (ι := Fin m)).continuousOn
  obtain ⟨R1', hR1⟩ := (hS.union (hS.image continuous_inv)).exists_bound_of_continuousOn
    (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂ (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (ι := Fin m)).continuousOn
  set R0 := |R0'|
  set R1 := |R1'|
  have R00 : 0 ≤ R0 := abs_nonneg _
  have hR0' : ∀ x ∈ A ∪ (fun a => a⁻¹) '' A, ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) x‖ ≤ R0 := fun x hx => (hR0 x hx).trans (le_abs_self _)
  have hR1' : ∀ x ∈ S ∪ (fun a => a⁻¹) '' S, ‖matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) x‖ ≤ R1 := fun x hx => (hR1 x hx).trans (le_abs_self _)
  have R10 : 0 ≤ R1 := abs_nonneg _
  refine ⟨1 + (m * R0 * (m * 1) * (m * R1) + m * R1 * (m * 1) * (m * R0)), by positivity,
    fun u hu y hy t T hT ht => ?_⟩
  have e1 : 1 ≤ Real.exp T := Real.one_le_exp hT
  have a1 := rho3 u (aT t) y (hR0' u (.inl hu)) (LocalHarmonicAnalysis.FlathNumberField.aT_norm ht) (hR1' y (.inl hy))
  have a2 := rho3 y⁻¹ (aT (-t)) u⁻¹ (hR1' y⁻¹ (.inr ⟨y, hy, rfl⟩))
    (LocalHarmonicAnalysis.FlathNumberField.aT_norm (t := -t) (h := T) fun i => by simpa using ht i)
    (hR0' u⁻¹ (.inr ⟨u, hu, rfl⟩))
  rw [ht_eq, show (u * aT t * y)⁻¹ = y⁻¹ * aT (-t) * u⁻¹ by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, LocalHarmonicAnalysis.FlathNumberField.aT_inv, mul_assoc]]
  have b1 : (m : ℝ) * R0 * (m * Real.exp T) * (m * R1) = m * R0 * (m * 1) * (m * R1) * Real.exp T := by ring
  have b2 : (m : ℝ) * R1 * (m * Real.exp T) * (m * R0) = m * R1 * (m * 1) * (m * R0) * Real.exp T := by ring
  rw [b1] at a1
  rw [b2] at a2
  nlinarith [a1, a2, e1]

end GT.ArchimedeanLatticeCuspMeans
end
end
section
open NumberField MeasureTheory Set Filter Topology Matrix
open scoped Pointwise Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory.A2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF)
open LocalHarmonicAnalysis.CuspFormDecay (uX continuous_unipotentOfMatrix)
variable {K : Type} [Field K] [NumberField K]

theorem ArchimedeanLatticeCuspMeans.main2 {φ : AdelicGLTwo₄ K → ℂ} (h : IsAdelicModerateCuspForm φ) (hs : RankinSelbergTheory.Sm φ) (hu : HasUniformModerateGrowth₃ φ) : ∃ C, ∀ g : AdelicGLTwo₄ K, RankinSelbergTheory.ad g = 1 → ‖φ g‖ ≤ C := by
  have hφ := ArchimedeanLatticeCuspMeans.cu h
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin 2)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin 2) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨Om, E, c, r, hOm, hE, hUT, hsg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  set S := (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set (GL (Fin 2) (AdeleRingProduct K)))
  have hS : IsCompact S := (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt
  have hCf : IsCompact ((pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) : Set (RankinSelbergTheory.GF K 2)) :=
    (hOm.image (SymplecticTransfer.glMap_cont continuous_snd)).mul (hS.image (SymplecticTransfer.glMap_cont continuous_snd))
  obtain ⟨U, hUo, hUf⟩ := h.lev
  obtain ⟨Nb, hNb0, hNb⟩ := lev (0 : Fin 2) U hUo hCf
  obtain ⟨Cb, hCb0, hCb⟩ := Aop_bd (K := K) (0 : Fin 2) Nb hOm hUT hS
  obtain ⟨N0, hN0⟩ := hu
  obtain ⟨C0, hC0⟩ := hN0 N0 _ hCf
  set Om' : Set (GL (Fin 2) (AdeleRingProduct K)) := (fun p : (Fin (rk K 2) → ℝ) × GL (Fin 2) (AdeleRingProduct K) =>
    uX (0 : Fin 2) (inc (RankinSelbergTheory.A2.LL K 2 Nb p.1)) * p.2) '' (Icc 0 1 ×ˢ Om)
  have hOm' : IsCompact Om' := (isCompact_Icc.prod hOm).image
    ((continuous_unipotentOfMatrix.comp (inc_cont.comp ((RankinSelbergTheory.A2.LL K 2 Nb).continuous.comp continuous_fst))).mul continuous_snd)
  obtain ⟨Ch, hCh0, hCh⟩ := ArchimedeanLatticeCuspMeans.ht_bd hOm' hS
  refine ⟨(2 * rk K 2) ^ N0 * (|C0| * (Ch * Cb * Real.exp (r + 2 * |c|)) ^ N0), fun g hg => ?_⟩
  have hLd : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]; show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]; exact (congrArg Real.log hg).trans Real.log_one
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, hr, e⟩ := hsg (jG g) hLd
  set g0 := rationalToAdelicGL₄ K _ γ * g
  have eg0 : jG g0 = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact e
  have hy : LocalHarmonicAnalysis.Red.dU d * k ∈ S := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [show φ g = φ g0 from (h.inv γ g).symm]
  have hf : g0.2 ∈ (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) := by
    have : g0.2 = pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG g0) := rfl
    rw [this, eg0, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.aT_F, mul_one]
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, hy, rfl⟩, rfl⟩
  set D := t 0 - t 1
  set T := r + |c| + (D + |c|)
  have hc0 := abs_nonneg c
  have hcD : -|c| ≤ D := by
    have a1 := ht 0 1 (Fin.zero_le _)
    have a2 := le_abs_self c
    simp only [D]; linarith
  have hσ := abs_le.1 hr
  rw [Fin.sum_univ_two] at hσ
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  have hT0 : 0 ≤ T := by simp only [T]; linarith
  have hT : ∀ i, |t i| ≤ T := fun i => by
    have hD : D = t 0 - t 1 := rfl
    refine abs_le.2 ?_
    fin_cases i <;> simp only [T, Fin.zero_eta, Fin.mk_one] <;> constructor <;> linarith [hσ.1, hσ.2]
  have hA : ‖Aop (0 : Fin 2) Nb g0‖ ≤ Cb * Real.exp (-D) := hCb g0 u hu t _ hy D eg0 fun x z hx hz => by
    have hx0 : x = 0 := Fin.le_zero_iff.1 hx
    have hz1 : z = 1 := by omega
    rw [hx0, hz1]
  have hder : ∀ s0 ∈ Icc (0 : Fin (rk K 2) → ℝ) 1,
      ‖iteratedFDeriv ℝ N0 (RankinSelbergTheory.lc φ (uB (0 : Fin 2) (inc (RankinSelbergTheory.A2.LL K 2 Nb s0)) * g0)) 1‖ ≤ |C0| * (Ch * Real.exp T) ^ N0 := fun s0 h0 => by
    set x := uB (0 : Fin 2) (inc (RankinSelbergTheory.A2.LL K 2 Nb s0)) * g0 with hx
    have x2 : x.2 = g0.2 := by
      show (uB (0 : Fin 2) (inc (RankinSelbergTheory.A2.LL K 2 Nb s0))).2 * g0.2 = _
      rw [uB_inc_snd_eq_one, one_mul]
    have ex : x = LocalHarmonicAnalysis.FlathNumberField.tG (uX (0 : Fin 2) (inc (RankinSelbergTheory.A2.LL K 2 Nb s0)) * u * aT t * (LocalHarmonicAnalysis.Red.dU d * k)) := by
      have e3 : uX (0 : Fin 2) (inc (RankinSelbergTheory.A2.LL K 2 Nb s0)) * u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) =
          uX (0 : Fin 2) (inc (RankinSelbergTheory.A2.LL K 2 Nb s0)) * jG g0 := by rw [eg0]; simp only [mul_assoc]
      rw [e3, RankinSelbergTheory.A2.ofAdelicGL_mul, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]; rfl
    have h1 := hC0 x.1 x.2 (x2 ▸ hf)
    have h2 := hCh _ ⟨(s0, u), ⟨h0, hu⟩, rfl⟩ _ hy t T hT0 hT
    rw [← ex] at h2
    have h3 : 0 ≤ ArchimedeanWhittakerTheory.ht x.1 := by
      have : ArchimedeanWhittakerTheory.ht x.1 = 1 + ‖RankinSelbergTheory.rI x.1‖ + ‖RankinSelbergTheory.rI x.1⁻¹‖ := rfl
      rw [this]; positivity
    calc _ ≤ C0 * ArchimedeanWhittakerTheory.ht x.1 ^ N0 := h1
      _ ≤ |C0| * ArchimedeanWhittakerTheory.ht x.1 ^ N0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := by gcongr
  have h1 := ArchimedeanLatticeCuspMeans.bd_g0' hφ hs hUf N0 (0 : Fin 2) ⟨1, by decide⟩ hNb0 g0 (fun y hy' => hNb g0.2 hf y hy') hder
  have e2 : (Ch * Real.exp T) ^ N0 * (Cb * Real.exp (-D)) ^ N0 = (Ch * Cb * Real.exp (r + 2 * |c|)) ^ N0 := by
    rw [← mul_pow]; congr 1
    rw [show r + 2 * |c| = T + -D by simp only [T]; ring, Real.exp_add T (-D)]; ring
  refine h1.trans ?_
  gcongr ?_ * ?_
  calc |C0| * (Ch * Real.exp T) ^ N0 * ‖Aop (0 : Fin 2) Nb g0‖ ^ N0
      ≤ |C0| * (Ch * Real.exp T) ^ N0 * (Cb * Real.exp (-D)) ^ N0 := by gcongr
    _ = _ := by rw [mul_assoc, e2]

theorem decM : DecM := fun K _ _ φ h hs hu => by
  obtain ⟨C, hC⟩ := ArchimedeanLatticeCuspMeans.main2 h hs hu
  refine ⟨C, fun g => ?_⟩
  obtain ⟨c, hc1, hc⟩ := h.cen (aI (AutomorphicRepresentationsGL.tG g))
  have := hc (pj g).1
  rw [adelicScalar_mul_normOneProj] at this
  rw [this, norm_mul, hc1, one_mul]
  exact hC _ (RankinSelbergTheory.absDet_normOneProjection g)

end GT
end
end
section
namespace GT
theorem allRankTwoTempered_of_isTotallyReal_or_isCMField {K : Type} [Field K] [NumberField K] (t : NumberField.IsTotallyReal K ∨ NumberField.IsCMField K) : AllRankTwoTempered K :=
  have h := AutomorphicTensorProduct.hasCoh AutomorphicTensorProduct.etCoh
  allRankTwoTempered_of_supercuspidalCorrespondence (smfCoh h) (schCoh h) (H.c3twoCoh h) t
theorem mainMod : MainMod := fun K _ _ t =>
  have e := endM decM convM bump smoothingInheritsProperties_holds isoM K
  have h := allRankTwoTempered_of_isTotallyReal_or_isCMField t
  ⟨(e.1 (ramA h)).1, (e.1 (ramA h)).2, e.2.1 (selbergRealAdelic_of_tempered h), e.2.2 (selbergComplexAdelic_of_tempered h)⟩
end GT
end
