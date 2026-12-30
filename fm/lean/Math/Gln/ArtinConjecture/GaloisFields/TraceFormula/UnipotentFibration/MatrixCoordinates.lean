import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.MiddleBlock
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

def co (N r : ℕ) (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : YCo k N r :=
  (fun p => M p.1.1 p.1.2, fun p => M p.1.1 p.1.2)

def YSh (N r : ℕ) (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : Prop :=
  ∀ i j : Fin N, (i = j → M i j = 1) ∧ (i ≠ j → ¬ (i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val) → M i j = 0)

theorem sliceMatrix_coords_of_shape {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (h : YSh N r M) : yM N r (co N r M) = M := by
  ext i j
  simp only [yM, co, of_apply]
  by_cases e : i = j
  · rw [if_pos e, (h i j).1 e]
  · rw [if_neg e]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact ((h i j).2 e h1).symm

theorem fibrationCoords_sliceMatrix (c : YCo k N r) : co N r (yM N r c) = c := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · obtain ⟨⟨i, j⟩, h1, h2, h3⟩ := p
    have hc : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val :=
      ⟨h1, by have : i.val < j.val := h1; have : r ≤ i.val := h2; omega,
        by have : i.val < j.val := h1; have : j.val < N - r := h3; omega⟩
    simp only [co, yM, of_apply]
    rw [if_neg h1.ne, dif_pos hc, dif_pos (And.intro h2 h3)]
  · obtain ⟨⟨i, j⟩, h1, h2, h3, h4⟩ := p
    have hc : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val := ⟨h1, h2, h3⟩
    simp only [co, yM, of_apply]
    rw [if_neg h1.ne, dif_pos hc, dif_neg h4]

theorem YSh_yM (c : YCo k N r) : YSh N r (yM N r c) := by
  intro i j
  refine ⟨fun e => by simp [yM, e], fun e h => ?_⟩
  simp only [yM, of_apply]
  rw [if_neg e, dif_neg h]

theorem yM_blockTriangular_and_diag_eq_one {n s : ℕ} (c : YCo k n s) : (yM n s c).BlockTriangular id ∧ ∀ i, yM n s c i i = 1 := by
  refine ⟨fun i j (h : j < i) => ?_, fun i => by simp [yM]⟩
  simp only [yM, of_apply]
  rw [if_neg h.ne', dif_neg fun h' => (lt_asymm h'.1 h).elim]

theorem shape_mul {q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k)} (hq : q.BlockTriangular id)
    (hd : ∀ a, q a a = 1) {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM : YSh N r M) : YSh N r (iM N r q * M) := by
  intro i j
  by_cases hi : r ≤ i.val ∧ i.val < N - r
  · rw [row_mid q M i j hi]
    have key : ∀ a : Fin (N - 2 * r), q ⟨i.val - r, by omega⟩ a * M ⟨a.val + r, by omega⟩ j ≠ 0 →
        i.val ≤ a.val + r ∧ a.val + r ≤ j.val := by
      intro a ha
      have h1 : q ⟨i.val - r, by omega⟩ a ≠ 0 := fun z => ha (by rw [z, zero_mul])
      have h2 : M ⟨a.val + r, by omega⟩ j ≠ 0 := fun z => ha (by rw [z, mul_zero])
      have h3 : ¬ a.val < i.val - r := fun z => h1 (hq (show a < (⟨i.val - r, by omega⟩ : Fin (N - 2 * r)) from z))
      refine ⟨by omega, ?_⟩
      by_cases e : (⟨a.val + r, by omega⟩ : Fin N) = j
      · rw [← e]
      · by_contra z
        exact h2 ((hM _ _).2 e (fun w => z (by have : a.val + r < j.val := w.1; omega)))
    refine ⟨fun e => ?_, fun e hn => ?_⟩
    · subst e
      rw [Finset.sum_eq_single ⟨i.val - r, by omega⟩]
      · rw [hd, (hM _ _).1 (Fin.ext (by show i.val - r + r = i.val; omega)), one_mul]
      · intro a _ ha
        by_contra z
        have := key a z
        exact ha (Fin.ext (by show a.val = i.val - r; omega))
      · simp
    · refine Finset.sum_eq_zero fun a _ => ?_
      by_contra z
      have := key a z
      exact hn ⟨lt_of_le_of_ne (show i.val ≤ j.val by omega) e, by omega, by omega⟩
  · rw [row_out q M i j hi]
    exact hM i j

def iG (N r : ℕ) (q : RamanujanSelberg.G k (N - 2 * r)) : RamanujanSelberg.G k N := GlobalChoices.un (iM N r (q : Matrix _ _ (RamanujanSelberg.Ad k)))

theorem middleInclusionGL_val (q : RamanujanSelberg.G k (N - 2 * r)) :
    ((iG N r q : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = iM N r (q : Matrix _ _ (RamanujanSelberg.Ad k)) :=
  coe_unitOfMatrix_eq _ (iM N r ((q⁻¹ : RamanujanSelberg.G k (N - 2 * r)) : Matrix _ _ (RamanujanSelberg.Ad k)))
    (by rw [iM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, iM_one])
    (by rw [iM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, iM_one])

theorem iG_map_mul (a b : RamanujanSelberg.G k (N - 2 * r)) : iG N r (a * b) = iG N r a * iG N r b :=
  Units.ext (by rw [Units.val_mul, middleInclusionGL_val, middleInclusionGL_val, middleInclusionGL_val, Units.val_mul, iM_mul])

theorem lmul {q : RamanujanSelberg.G k (N - 2 * r)} (hq : q ∈ AdelicUpperUnipotent k (N - 2 * r)) (c : YCo k N r) :
    iG N r q * yfull N r c = yfull N r (co N r (iM N r (q : Matrix _ _ (RamanujanSelberg.Ad k)) * yM N r c)) :=
  Units.ext (by rw [Units.val_mul, middleInclusionGL_val, yfull_val, yfull_val,
    sliceMatrix_coords_of_shape (shape_mul (blockTriangular_and_diag_eq_one_of_unipotent hq).1 (blockTriangular_and_diag_eq_one_of_unipotent hq).2 (YSh_yM c))])

def R (N r : ℕ) (c1 : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k) : YCo k (N - 2 * r) 0 :=
  (fun p => c1 ⟨(⟨p.1.1.val + r, by omega⟩, ⟨p.1.2.val + r, by omega⟩), by
      obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := p
      exact ⟨show a.val + r < b.val + r by have : a.val < b.val := h1; omega, show r ≤ a.val + r by omega,
        show b.val + r < N - r by omega⟩⟩,
    fun p => (p.2.2.2.2 ⟨Nat.zero_le _, by have := p.1.2.isLt; omega⟩).elim)

theorem middleBlock_sliceMatrix (c : YCo k N r) : blk N r (yM N r c) = yM (N - 2 * r) 0 (R N r c.1) := by
  ext a b
  simp only [blk, yM, of_apply, R]
  by_cases e : a = b
  · subst e; simp
  · have e' : (⟨a.val + r, by omega⟩ : Fin N) ≠ ⟨b.val + r, by omega⟩ := fun h =>
      e (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    rw [if_neg e', if_neg e]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; simp only [Fin.lt_def, Fin.val_mk] at *; omega)

theorem yfull_mem {n : ℕ} (c : YCo k n 0) : yfull n 0 c ∈ AdelicUpperUnipotent k n :=
  Subgroup.subset_closure (by rw [Set.mem_setOf_eq, yfull_val]; exact yM_blockTriangular_and_diag_eq_one c)

def mid (N r : ℕ) (c1 : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k) : AdelicUpperUnipotent k (N - 2 * r) := ⟨yfull (N - 2 * r) 0 (R N r c1), yfull_mem _⟩

def middleEntries (N r : ℕ) (u : AdelicUpperUnipotent k (N - 2 * r)) : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k := fun p =>
  (u.1 : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k)) ⟨p.1.1.val - r, by obtain ⟨_, h2, h3⟩ := p.2; omega⟩
    ⟨p.1.2.val - r, by obtain ⟨_, h2, h3⟩ := p.2; omega⟩

end ArtinGaloisProofs.UnipotentBlockFibration
