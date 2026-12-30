import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.FiniteComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

def sg (n r i : ℕ) : ℕ := if i < r then i + (n - r) else if n - r ≤ i then i - (n - r) else i

theorem blockSwapIndex_lt {n r i : ℕ} (h : 2 * r ≤ n) (hi : i < n) : sg n r i < n := by
  unfold sg; split_ifs <;> omega

theorem blockSwapIndex_blockSwapIndex {n r i : ℕ} (h : 2 * r ≤ n) (hi : i < n) : sg n r (sg n r i) = i := by
  unfold sg; split_ifs <;> omega

theorem blockSwapMatrix_apply₃ {K : Type} [Field K] {n r : ℕ} (h : 2 * r ≤ n) (i j : Fin n) :
    blockSwapMatrix (K := K) n r i j = if j.val = sg n r i.val then 1 else 0 := by
  unfold blockSwapMatrix sg
  simp only [of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem blockSwapMatrix_mul_self₂ {K : Type} [Field K] {n r : ℕ} (h : 2 * r ≤ n) : blockSwapMatrix (K := K) n r * blockSwapMatrix n r = 1 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (⟨sg n r i.val, blockSwapIndex_lt h i.2⟩ : Fin n)]
  · rw [blockSwapMatrix_apply₃ h, blockSwapMatrix_apply₃ h, one_apply]
    simp only [if_true, one_mul]
    rw [blockSwapIndex_blockSwapIndex h i.2]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun e => hij (Fin.ext e.symm)), if_neg hij]
  · intro l _ hl
    rw [blockSwapMatrix_apply₃ h i l, if_neg (fun e => hl (Fin.ext e)), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

variable {k : Fld} [NumberField k] [IsCMField k]

def sliceIntegrandPoint (g : GlobalChoices k) (N r : ℕ) (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : RamanujanSelberg.G k N :=
  let u : RamanujanSelberg.G k N := GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0)
  g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _)))
      (GlobalChoices.un (of fun i j => if h : i.val < r ∧ j.val < r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0) * u)

theorem exists_of_slice (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r)
    (h : slice g N r Φ M t a ≠ 0) :
    (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) ∧ ∃ b, Φ (sliceIntegrandPoint g N r a b) ≠ 0 := by
  unfold slice at h
  split_ifs at h with hc
  · refine ⟨hc, ?_⟩
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply h
    unfold GlobalChoices.H
    refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b => ?_)
    show Φ (sliceIntegrandPoint g N r a b) * _ = 0
    rw [hne b, zero_mul]
  · exact absurd rfl h

theorem act_mem_symmetricSpace_of_mul_bar_eq_one (g : GlobalChoices k) {N : ℕ} (hc : ∀ x, g.c (g.c x) = x) (s x : RamanujanSelberg.G k N) (hs : s * g.bar s = 1) :
    g.InAdelicSymmetricSpace (g.act s x) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act
  have hb : ∀ y z : RamanujanSelberg.G k N, g.bar (y * z) = g.bar y * g.bar z := fun y z => by
    unfold GlobalChoices.bar; exact map_mul _ y z
  have hi : ∀ y : RamanujanSelberg.G k N, g.bar y⁻¹ = (g.bar y)⁻¹ := fun y => by
    unfold GlobalChoices.bar; exact map_inv _ y
  have hbb : g.bar (g.bar x) = x := by
    ext i j
    simp [GlobalChoices.bar, hc]
  rw [hb, hb, hi, hbb]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

theorem blockSwapMatrix_mul_bar_eq_one (g : GlobalChoices k) {N r : ℕ} (h2 : 2 * r ≤ N) :
    GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))) * g.bar (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))) = 1 := by
  unfold GlobalChoices.un
  split_ifs with hM
  · have hbar : g.bar hM.unit = hM.unit := by
      ext i j
      simp only [GlobalChoices.bar, Matrix.GeneralLinearGroup.map_apply, IsUnit.unit_spec, map_apply, blockSwapMatrix_apply₃ h2]
      split_ifs <;> simp
    rw [hbar]
    ext i j
    rw [Units.val_mul, IsUnit.unit_spec, ← Matrix.map_mul, blockSwapMatrix_mul_self₂ h2]
    simp [one_apply]
  · unfold GlobalChoices.bar; rw [map_one, mul_one]

theorem sliceIntegrandPoint_mem_symmetricSpace (g : GlobalChoices k) (hc : ∀ x, g.c (g.c x) = x) {N r : ℕ} (h2 : 2 * r ≤ N) (a : RamanujanSelberg.G k r)
    (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : g.InAdelicSymmetricSpace (sliceIntegrandPoint g N r a b) :=
  act_mem_symmetricSpace_of_mul_bar_eq_one g hc _ _ (blockSwapMatrix_mul_bar_eq_one g h2)
end ArtinGaloisProofs.SliceL2Bound
