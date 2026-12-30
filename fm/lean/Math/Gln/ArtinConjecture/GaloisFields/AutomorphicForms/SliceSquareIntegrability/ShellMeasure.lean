import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.ShellCells
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def ShS (R : ℕ) (T : ℝ) : Set (RamanujanSelberg.G k r) := {y | y ∈ SliceBoundedDenominatorSet R ∧ ∀ w : InfinitePlace k, bs w y ≤ T}

theorem inv_mul_mem_compactEntrySet_of_cellIndex_eq (hr : 1 ≤ r) (R : ℕ) (hR : 0 < R) (T : ℝ) (hT : 0 < T) (y y' : RamanujanSelberg.G k r)
    (hy : y ∈ ShS R T) (hy' : y' ∈ ShS R T) (hF : finitePlaceCellIndex R y = finitePlaceCellIndex R y')
    (hI : infinitePlaceCellIndex (2 * r * r * T) y = infinitePlaceCellIndex (2 * r * r * T) y') : y'⁻¹ * y ∈ CompactEntrySet k r 2 := by
  intro i j
  have e : (y'⁻¹ * y)⁻¹ = y⁻¹ * y' := by group
  refine ⟨⟨fun w => cell_inf hr T hT y y' hy'.2 hI w i j, fun v => cell_fin R hR y y' hy.1 hy'.1 hF v i j⟩, ?_⟩
  rw [e]
  exact ⟨fun w => cell_inf hr T hT y' y hy.2 hI.symm w i j, fun v => cell_fin R hR y' y hy'.1 hy.1 hF.symm v i j⟩

theorem infinitePlaceCellIndex_mem_Icc (T : ℝ) (hT : 0 ≤ T) (M : ℝ) (hM : 0 ≤ M) (y : RamanujanSelberg.G k r) (hy : ∀ w : InfinitePlace k, bs w y ≤ T)
    (w : InfinitePlace k) (i j : Fin r) :
    infinitePlaceCellIndex M y w i j ∈ Finset.Icc (-(⌈T * M⌉ + 1)) (⌈T * M⌉ + 1) ×ˢ Finset.Icc (-(⌈T * M⌉ + 1)) (⌈T * M⌉ + 1) := by
  have hn : ‖cI w y i j‖ ≤ T := (entry_le_mnorm _ i j).trans ((le_add_of_nonneg_right (mnorm_nonneg _)).trans (hy w))
  have hre : |(cI w y i j).re| ≤ T := (Complex.abs_re_le_norm _).trans hn
  have him : |(cI w y i j).im| ≤ T := (Complex.abs_im_le_norm _).trans hn
  have key : ∀ a : ℝ, |a| ≤ T → ⌊a * M⌋ ∈ Finset.Icc (-(⌈T * M⌉ + 1)) (⌈T * M⌉ + 1) := by
    intro a ha
    rw [abs_le] at ha
    have h1 : a * M ≤ T * M := mul_le_mul_of_nonneg_right ha.2 hM
    have h2 : -(T * M) ≤ a * M := by nlinarith
    rw [Finset.mem_Icc]
    constructor
    · have h3 : ((-(⌈T * M⌉ + 1) : ℤ) : ℝ) ≤ a * M := by
        push_cast; linarith [Int.le_ceil (T * M)]
      exact Int.le_floor.2 h3
    · have := Int.floor_le (a * M)
      have h4 : (⌊a * M⌋ : ℝ) ≤ ⌈T * M⌉ + 1 := by linarith [Int.le_ceil (T * M)]
      exact_mod_cast h4
  exact Finset.mem_product.2 ⟨key _ hre, key _ him⟩

theorem measure_shell (hr : 1 ≤ r) (Z : Fix k r) (R : ℕ) (hR : 0 < R) (T : ℝ) (hT : 0 < T) [NeZero (R ^ 4)] :
    Z.μ (ShS R T) ≤ ((Finset.univ : Finset (Fin r → Fin r → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ZMod (R ^ 4))) ×ˢ
      (Fintype.piFinset fun _ : InfinitePlace k => Fintype.piFinset fun _ : Fin r => Fintype.piFinset fun _ : Fin r =>
        Finset.Icc (-(⌈T * (2 * r * r * T)⌉ + 1)) (⌈T * (2 * r * r * T)⌉ + 1) ×ˢ
        Finset.Icc (-(⌈T * (2 * r * r * T)⌉ + 1)) (⌈T * (2 * r * r * T)⌉ + 1))).card * Z.μ (CompactEntrySet k r 2) := by
  haveI : Z.μ.IsMulLeftInvariant := Z.h.toIsMulLeftInvariant
  set M : ℝ := 2 * r * r * T with hMdef
  have hM : 0 ≤ M := by positivity
  set T0 := ((Finset.univ : Finset (Fin r → Fin r → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ZMod (R ^ 4))) ×ˢ
      (Fintype.piFinset fun _ : InfinitePlace k => Fintype.piFinset fun _ : Fin r => Fintype.piFinset fun _ : Fin r =>
        Finset.Icc (-(⌈T * M⌉ + 1)) (⌈T * M⌉ + 1) ×ˢ Finset.Icc (-(⌈T * M⌉ + 1)) (⌈T * M⌉ + 1))) with hT0
  let idx : RamanujanSelberg.G k r → (Fin r → Fin r → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ZMod (R ^ 4)) ×
      (InfinitePlace k → Fin r → Fin r → ℤ × ℤ) := fun y => (finitePlaceCellIndex R y, infinitePlaceCellIndex M y)
  let rep : _ → RamanujanSelberg.G k r := fun c => if h : ∃ y ∈ ShS (k := k) (r := r) R T, idx y = c then h.choose else 1
  have hcov : ShS (k := k) (r := r) R T ⊆ ⋃ c ∈ T0, (fun z => (rep c)⁻¹ * z) ⁻¹' CompactEntrySet k r 2 := by
    intro y hy
    have hex : ∃ y' ∈ ShS (k := k) (r := r) R T, idx y' = idx y := ⟨y, hy, rfl⟩
    have hrep : rep (idx y) = hex.choose := dif_pos hex
    obtain ⟨hS', hidx⟩ := hex.choose_spec
    refine Set.mem_biUnion (x := idx y) ?_ ?_
    · refine Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [Fintype.mem_piFinset]
      intro w i j
      exact infinitePlaceCellIndex_mem_Icc T hT.le M hM y hy.2 w i j
    · show (rep (idx y))⁻¹ * y ∈ CompactEntrySet k r 2
      rw [hrep]
      exact inv_mul_mem_compactEntrySet_of_cellIndex_eq hr R hR T hT y _ hy hS' (congrArg Prod.fst hidx).symm (congrArg Prod.snd hidx).symm
  calc Z.μ (ShS R T) ≤ Z.μ (⋃ c ∈ T0, (fun z => (rep c)⁻¹ * z) ⁻¹' CompactEntrySet k r 2) := measure_mono hcov
    _ ≤ ∑ c ∈ T0, Z.μ ((fun z => (rep c)⁻¹ * z) ⁻¹' CompactEntrySet k r 2) := measure_biUnion_finset_le _ _
    _ = ∑ _c ∈ T0, Z.μ (CompactEntrySet k r 2) := Finset.sum_congr rfl fun c _ => measure_preimage_mul Z.μ _ _
    _ = T0.card * Z.μ (CompactEntrySet k r 2) := by rw [Finset.sum_const, nsmul_eq_mul]
end ArtinGaloisProofs.SliceL2Bound
