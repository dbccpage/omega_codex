import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.Unitriangular
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA

theorem sum_fin_eq_sum_first_of_eq_zero {M : Type} [AddCommMonoid M] {N r : ℕ} (hr : r ≤ N) (f : Fin N → M) (h : ∀ l : Fin N, r ≤ l.val → f l = 0) :
    ∑ l, f l = ∑ l : Fin r, f ⟨l.val, by omega⟩ := by
  symm
  refine Finset.sum_of_injOn (fun l : Fin r => (⟨l.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy; simp only [Fin.ext_iff] at hxy; exact Fin.ext hxy
  · intro x _; simp
  · intro l _ hl; apply h; by_contra hc; exact hl ⟨⟨l.val, by omega⟩, by simp, rfl⟩
  · intros; rfl

theorem sum_fin_eq_sum_last_of_eq_zero {M : Type} [AddCommMonoid M] {N r : ℕ} (hr : r ≤ N) (f : Fin N → M) (h : ∀ l : Fin N, l.val < N - r → f l = 0) :
    ∑ l, f l = ∑ l : Fin r, f ⟨N - r + l.val, by omega⟩ := by
  symm
  refine Finset.sum_of_injOn (fun l : Fin r => (⟨N - r + l.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy; simp only [Fin.ext_iff] at hxy; exact Fin.ext (by omega)
  · intro x _; simp
  · intro l _ hl; apply h; by_contra hc
    exact hl ⟨⟨l.val - (N - r), by omega⟩, by simp, by simp only [Fin.ext_iff]; omega⟩
  · intros; rfl

variable {k : Fld} [NumberField k] [IsCMField k]

theorem unitriangular_coe_of_mem_UA {N : ℕ} {u : RamanujanSelberg.G k N} (hu : u ∈ AdelicUpperUnipotent k N) : IsUnitriangularOverRing (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.2, fun i j h => hx.1 h⟩
  | one => exact ⟨fun i => one_apply_eq i, fun i j h => one_apply_ne (ne_of_gt h)⟩
  | mul x y _ _ hx hy => rw [Units.val_mul]; exact isUnitriangularOverRing_mul hx hy
  | inv x _ hx => exact isUnitriangularOverRing_of_left_inverse hx (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

theorem val_unitOfMatrix_of_isUnitriangularOverRing {N : ℕ} {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (h : IsUnitriangularOverRing M) : ((GlobalChoices.un M : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = M := by
  unfold GlobalChoices.un
  rw [dif_pos ((Matrix.isUnit_iff_isUnit_det M).mpr (by rw [det_eq_one_of_isUnitriangularOverRing h]; exact isUnit_one))]
  rfl

theorem isUnitriangularOverRing_sectionPoint (N r : ℕ) (c : YCo k N r) : IsUnitriangularOverRing ((yfull N r c : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := by
  have hM : IsUnitriangularOverRing (of fun i j : Fin N => if i = j then (1 : RamanujanSelberg.Ad k) else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then c.1 ⟨(i, j), h.1, h'.1, h'.2⟩ else c.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0) := by
    refine ⟨fun i => by simp, fun i j hij => ?_⟩
    simp only [of_apply]
    rw [if_neg (ne_of_gt hij), dif_neg (fun h => absurd h.1 (not_lt.mpr hij.le))]
  unfold yfull
  rw [val_unitOfMatrix_of_isUnitriangularOverRing hM]
  exact hM

theorem blockDiagonal_unitriangular_apply (N r : ℕ) {x₁ x₃ : RamanujanSelberg.G k r} (h₁ : IsUnitriangularOverRing (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)))
    (h₃ : IsUnitriangularOverRing (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) :
    IsUnitriangularOverRing ((dg N r x₁ x₃ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) ∧
      ((dg N r x₁ x₃ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = of fun i j : Fin N =>
        if h : i.val < r ∧ j.val < r then (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
        else if h' : N - r ≤ i.val ∧ N - r ≤ j.val then
          (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val - (N - r), by omega⟩ ⟨j.val - (N - r), by omega⟩
        else if i = j then 1 else 0 := by
  have hM : IsUnitriangularOverRing (of fun i j : Fin N =>
        if h : i.val < r ∧ j.val < r then (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
        else if h' : N - r ≤ i.val ∧ N - r ≤ j.val then
          (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val - (N - r), by omega⟩ ⟨j.val - (N - r), by omega⟩
        else if i = j then (1 : RamanujanSelberg.Ad k) else 0) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [of_apply]
      split_ifs
      · exact h₁.1 _
      · exact h₃.1 _
      · rfl
    · simp only [of_apply]
      split_ifs with h1 h2 h3
      · exact h₁.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
      · exact h₃.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simp; omega)
      · exact absurd h3 (ne_of_gt hij)
      · rfl
  unfold dg
  rw [val_unitOfMatrix_of_isUnitriangularOverRing hM]
  exact ⟨hM, rfl⟩

theorem superdiagonalSum_blockDiagonal (N r : ℕ) (hN : 2 * r < N) {x₁ x₃ : RamanujanSelberg.G k r} (h₁ : IsUnitriangularOverRing (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)))
    (h₃ : IsUnitriangularOverRing (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) :
    sd ((dg N r x₁ x₃ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) =
      sd (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + sd (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := by
  rw [(blockDiagonal_unitriangular_apply N r h₁ h₃).2]
  unfold sd
  have pt : ∀ i j : Fin N, (if i.val + 1 = j.val then (of fun i j : Fin N =>
        if h : i.val < r ∧ j.val < r then (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
        else if h' : N - r ≤ i.val ∧ N - r ≤ j.val then
          (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val - (N - r), by omega⟩ ⟨j.val - (N - r), by omega⟩
        else if i = j then (1 : RamanujanSelberg.Ad k) else 0) i j else 0) =
      (if h : i.val < r ∧ j.val < r then (if i.val + 1 = j.val then (x₁ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0) else 0) +
      (if h : N - r ≤ i.val ∧ N - r ≤ j.val then
        (if i.val + 1 = j.val then (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val - (N - r), by omega⟩ ⟨j.val - (N - r), by omega⟩ else 0) else 0) := by
    intro i j
    simp only [of_apply]
    by_cases e : i.val + 1 = j.val
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [e, if_true]
      split_ifs with h1 h2 h3 <;> first | omega | simp_all
    · simp only [e, if_false]
      split_ifs <;> simp
  simp_rw [pt, Finset.sum_add_distrib]
  congr 1
  · rw [sum_fin_eq_sum_first_of_eq_zero (r := r) (by omega)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_eq_sum_first_of_eq_zero (r := r) (by omega)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos ⟨i.isLt, j.isLt⟩]
      · intro l hl; rw [dif_neg (by omega)]
    · intro l hl
      exact Finset.sum_eq_zero fun j _ => by rw [dif_neg (by omega)]
  · rw [sum_fin_eq_sum_last_of_eq_zero (r := r) (by omega)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_eq_sum_last_of_eq_zero (r := r) (by omega)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos ⟨by simp, by simp⟩]
        have ei : (⟨N - r + i.val - (N - r), by omega⟩ : Fin r) = i := Fin.ext (by simp)
        have ej : (⟨N - r + j.val - (N - r), by omega⟩ : Fin r) = j := Fin.ext (by simp)
        by_cases e : i.val + 1 = j.val
        · rw [if_pos (by simp; omega), if_pos e]
          exact congrArg₂ (fun a b => (x₃ : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) a b) ei ej
        · rw [if_neg (by simp; omega), if_neg e]
      · intro l hl; rw [dif_neg (by omega)]
    · intro l hl
      exact Finset.sum_eq_zero fun j _ => by rw [dif_neg (by omega)]

theorem chi_sd (g : GlobalChoices k) {N : ℕ} (u : RamanujanSelberg.G k N) :
    (g.Z N).χ u = ((g.ψ (sd (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) : Circle) : ℂ) := by
  unfold Fix.χ
  rw [(g.hψ.1 N)]
  rfl

theorem chi_mul (g : GlobalChoices k) (N r : ℕ) (hN : 2 * r < N) (x₁ x₃ : AdelicUpperUnipotent k r) (c : YCo k N r) :
    (g.Z N).χ (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃) = (g.Z N).χ (yfull N r c) * (g.Z r).χ x₁ * (g.Z r).χ x₃ := by
  have h₁ := unitriangular_coe_of_mem_UA x₁.2
  have h₃ := unitriangular_coe_of_mem_UA x₃.2
  rw [chi_sd, chi_sd, chi_sd, chi_sd, Units.val_mul, sd_mul (isUnitriangularOverRing_sectionPoint N r c) (blockDiagonal_unitriangular_apply N r h₁ h₃).1,
    superdiagonalSum_blockDiagonal N r hN h₁ h₃, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.coe_mul, mul_assoc]

theorem chi_conj (g : GlobalChoices k) (N r : ℕ) (hN : 2 * r < N) (x₁ x₃ : AdelicUpperUnipotent k r) (c : YCo k N r) :
    (g.Z N).χ ((dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃) = (g.Z N).χ (yfull N r c) := by
  have h₁ := unitriangular_coe_of_mem_UA x₁.2
  have h₃ := unitriangular_coe_of_mem_UA x₃.2
  have hd := (blockDiagonal_unitriangular_apply N r h₁ h₃).1
  have hdi : ((dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ : RamanujanSelberg.G k N).val * (dg N r (x₁ : RamanujanSelberg.G k r) x₃).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hdi' := isUnitriangularOverRing_of_left_inverse hd hdi
  rw [chi_sd, chi_sd, Units.val_mul, Units.val_mul, sd_mul (isUnitriangularOverRing_mul hdi' (isUnitriangularOverRing_sectionPoint N r c)) hd,
    sd_mul hdi' (isUnitriangularOverRing_sectionPoint N r c), sd_inv hd hdi]
  congr 2
  abel

theorem unipotentCharacter_adelicStabiliser_eq_one (g : GlobalChoices k) (hcc : ∀ x, g.c (g.c x) = x) {N r : ℕ} (h : RamanujanSelberg.G k N) (hh : StA g N r h) : (g.Z N).χ h = 1 := by
  rw [chi_sd]
  have e : g.c (sd (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) = sd (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := by
    unfold sd
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact hh.2.2.2 i j
    · exact map_zero _
  rw [g.hψ.2 _ e, Circle.coe_one]

end ArtinGaloisProofs.RankOrbits
