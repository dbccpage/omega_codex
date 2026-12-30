import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.SobolevInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.LevelBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AdelicMeasuresSpectralDensities
def LevelOneCongruenceCompact : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ),
  IsCompact (LevelCongruenceSet (k := k) (r := r) 1)
def CongruenceIndexPolynomialBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ), ∃ C : ℝ, ∀ L : ℕ, 0 < L →
  ∃ R : Finset (RamanujanSelberg.G k r), (R.card : ℝ) ≤ (L : ℝ) ^ C ∧ ∀ u ∈ LevelCongruenceSet (k := k) (r := r) 1,
    ∃ x ∈ R, x ∈ LevelCongruenceSet (k := k) (r := r) 1 ∧ x⁻¹ * u ∈ LevelCongruenceSet (k := k) (r := r) L
def ArchimedeanSobolevBound : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ δ : ℝ, 0 < δ ∧ 0 < Z.μ (S (k := k) (r := r) δ 1) ∧ ∃ C : ℝ,
  ∀ L : ℕ, 0 < L → ∀ ψ : RamanujanSelberg.G k r → ℝ, Continuous ψ → (∀ x, 0 ≤ ψ x) →
    (∀ u ∈ LevelCongruenceSet (k := k) (r := r) L, ∀ x, ψ (x * u) = ψ x) → ∀ g,
      J δ lets ψ g * (Z.μ (S (k := k) (r := r) δ L)).toReal ≤ C * ∫ x in (g * ·) '' S δ L, ψ x ∂Z.μ
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

local instance borelF : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

theorem v_nat_le (v : RamanujanSelberg.Pl k) : ∀ L : ℕ, Valued.v ((L : ℕ) : v.adicCompletion k) ≤ 1
  | 0 => by simp
  | L + 1 => by
      push_cast
      exact Valuation.map_add_le _ (v_nat_le v L) (by simp)

theorem KL_one {L : ℕ} {u : RamanujanSelberg.G k r} (h : u ∈ LevelCongruenceSet (k := k) (r := r) L) : u ∈ LevelCongruenceSet (k := k) (r := r) 1 := by
  refine ⟨h.1, fun v => ⟨(h.2 v).1, fun i j => ?_⟩⟩
  exact ((h.2 v).2 i j).trans ((v_nat_le v L).trans (by simp))

theorem P_cont (δ : ℝ) : Continuous (P (k := k) (r := r) δ) := by
  unfold P
  exact continuous_list_prod _ fun a _ => (e_cont δ a).comp (continuous_apply a)

theorem S_eq (δ : ℝ) (L : ℕ) : S (k := k) (r := r) δ L =
    (fun p : (LieAlgebraBasisIndex k r → ℝ) × RamanujanSelberg.G k r => P δ p.1 * p.2) '' (Set.Icc 0 1 ×ˢ LevelCongruenceSet L) := by
  ext x; constructor
  · rintro ⟨t, ht, u, hu, rfl⟩; exact ⟨(t, u), ⟨ht, hu⟩, rfl⟩
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩; exact ⟨t, ht, u, hu, rfl⟩

theorem S_mono {δ : ℝ} {L : ℕ} : S (k := k) (r := r) δ L ⊆ S δ 1 := by
  rintro _ ⟨t, ht, u, hu, rfl⟩; exact ⟨t, ht, u, KL_one hu, rfl⟩

theorem S_cpt (hK : LevelOneCongruenceCompact) (δ : ℝ) : IsCompact (S (k := k) (r := r) δ 1) := by
  rw [S_eq]
  exact (isCompact_Icc.prod (hK k r)).image (((P_cont δ).comp continuous_fst).mul continuous_snd)

theorem P_comm (δ : ℝ) (t : LieAlgebraBasisIndex k r → ℝ) (u : RamanujanSelberg.G k r) (h1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) :
    Commute u (P δ t) := by
  unfold P
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  unfold ArtinGalois.AutomorphicHeckeAnalysis.e
  exact mul_complexPlaceEmbedding_comm a.1 u h1 _

theorem integral_comparison_of_compact (hA : ArchimedeanSobolevBound) (hK : LevelOneCongruenceCompact) : CubeJacobianBound := by
  intro k _ _ _ r Z hr
  haveI := Z.h
  obtain ⟨δ, hδ, hpos, C, H⟩ := hA k r Z hr
  refine ⟨δ, hδ, hpos, (S_cpt hK δ).measure_lt_top, fun KU hKU => ?_⟩
  set Ω : Set (RamanujanSelberg.G k r) := (fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => p.1 * p.2) '' (KU ×ˢ S δ 1) with hΩ
  have hΩc : IsCompact Ω := (hKU.prod (S_cpt hK δ)).image continuous_mul
  refine ⟨max C 0, Ω, hΩc, fun L hL ψ hψ h0 hinv g hg => ?_⟩
  have e1 := H L hL ψ hψ h0 hinv g
  have hsub : (g * ·) '' S (k := k) (r := r) δ L ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(g, y), ⟨hg, S_mono hy⟩, rfl⟩
  have hI0 : 0 ≤ ∫ x in (g * ·) '' S (k := k) (r := r) δ L, ψ x ∂Z.μ := integral_nonneg fun x => h0 x
  have hle : ∫ x in (g * ·) '' S (k := k) (r := r) δ L, ψ x ∂Z.μ ≤ ∫ x in Ω, ψ x ∂Z.μ :=
    setIntegral_mono_set (hψ.continuousOn.integrableOn_compact hΩc) (Filter.Eventually.of_forall fun x => h0 x)
      hsub.eventuallyLE
  calc _ ≤ C * ∫ x in (g * ·) '' S (k := k) (r := r) δ L, ψ x ∂Z.μ := e1
    _ ≤ max C 0 * ∫ x in (g * ·) '' S (k := k) (r := r) δ L, ψ x ∂Z.μ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hI0
    _ ≤ max C 0 * ∫ x in Ω, ψ x ∂Z.μ := mul_le_mul_of_nonneg_left hle (le_max_right _ _)

theorem levelVolumeBound_of_index (hI : CongruenceIndexPolynomialBound) (hK : LevelOneCongruenceCompact) : LevelVolumeBound := by
  intro k _ _ _ r Z hr δ hδ
  haveI := Z.h
  obtain ⟨C, HC⟩ := hI k r
  refine ⟨C, fun L hL => ⟨lt_of_le_of_lt (measure_mono (S_mono (L := L))) (S_cpt hK δ).measure_lt_top, ?_⟩⟩
  obtain ⟨R, hR, HR⟩ := HC L hL
  have hsub : S (k := k) (r := r) δ 1 ⊆ ⋃ x ∈ R, (fun y => x⁻¹ * y) ⁻¹' S (k := k) (r := r) δ L := by
    rintro _ ⟨t, ht, u, hu, rfl⟩
    obtain ⟨x, hxR, hx1, hxL⟩ := HR u hu
    refine Set.mem_iUnion₂.2 ⟨x, hxR, t, ht, x⁻¹ * u, hxL, ?_⟩
    have hc : x⁻¹ * P δ t = P δ t * x⁻¹ := (P_comm δ t x hx1.1).inv_left.eq
    show x⁻¹ * (P δ t * u) = P δ t * (x⁻¹ * u)
    rw [← mul_assoc, hc, mul_assoc]
  calc Z.μ (S δ 1) ≤ Z.μ (⋃ x ∈ R, (fun y => x⁻¹ * y) ⁻¹' S (k := k) (r := r) δ L) := measure_mono hsub
    _ ≤ ∑ x ∈ R, Z.μ ((fun y => x⁻¹ * y) ⁻¹' S (k := k) (r := r) δ L) := measure_biUnion_finset_le _ _
    _ = ∑ _x ∈ R, Z.μ (S (k := k) (r := r) δ L) :=
        Finset.sum_congr rfl fun x _ => measure_preimage_mul Z.μ x⁻¹ _
    _ = (R.card : ℝ≥0∞) * Z.μ (S (k := k) (r := r) δ L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((L : ℝ) ^ C) * Z.μ (S (k := k) (r := r) δ L) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hR

theorem HJ_and_VL_of_ARCH_KCpt_PIdx (hA : ArchimedeanSobolevBound) (hK : LevelOneCongruenceCompact) (hI : CongruenceIndexPolynomialBound) : CubeJacobianBound ∧ LevelVolumeBound := ⟨integral_comparison_of_compact hA hK, levelVolumeBound_of_index hI hK⟩

end ArtinGaloisProofs.WhittakerSobolevBound
