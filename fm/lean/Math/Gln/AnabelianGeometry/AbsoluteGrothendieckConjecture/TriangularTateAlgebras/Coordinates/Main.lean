import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.LinearParts

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] {g : ℕ}

theorem co_of_comp {Z Z' A : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z)
    (h' : ∀ i, constantCoeff (Z' i) = 0) (hA : ∀ i, constantCoeff (A i) = 0)
    (e : ∀ i, Z i = subst Z' (A i)) : Coord Z' ∧ Coord A := by
  have hl : co_lin Z = co_lin A * co_lin Z' := by
    rw [← co_lin_comp h' hA]; congr 1; funext i; exact e i
  have hu : IsUnit (co_lin Z).det := h.2
  rw [hl, Matrix.det_mul] at hu
  exact ⟨⟨h', isUnit_of_mul_isUnit_right hu⟩, ⟨hA, isUnit_of_mul_isUnit_left hu⟩⟩

theorem co_coord_X : Coord (X : Fin g → MvPowerSeries (Fin g) K) := by
  classical
  refine ⟨fun i => constantCoeff_X i, ?_⟩
  have hX : co_lin (X : Fin g → MvPowerSeries (Fin g) K) = 1 := by
    ext i j
    simp only [co_lin, Matrix.of_apply, coeff_X]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, if_neg]
      rw [Finsupp.single_left_inj one_ne_zero]
      exact Ne.symm hij
  show IsUnit (co_lin X).det
  rw [hX, Matrix.det_one]
  exact isUnit_one

theorem co_inj_gen {σ : Type} [Fintype σ] {a b : σ → MvPowerSeries σ K}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hba : ∀ i, subst b (a i) = X i) {f f' : MvPowerSeries σ K} (e : subst a f = subst a f') :
    f = f' := by
  have hsa : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have hsb : HasSubst b := hasSubst_of_constantCoeff_zero hb
  have key : ∀ u : MvPowerSeries σ K, subst b (subst a u) = u := fun u => by
    rw [subst_comp_subst_apply hsa hsb]; simp only [hba]; rw [subst_self]; rfl
  rw [← key f, e, key]

theorem co_inv {Z : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z) :
    ∃ W : Fin g → MvPowerSeries (Fin g) K, Coord W ∧ (∀ i, subst Z (W i) = X i) ∧
      ∀ i, subst W (Z i) = X i := by
  obtain ⟨W, hW0, hW⟩ := co_left h.1 h.2
  have hWc : Coord W := (co_of_comp co_coord_X h.1 hW0 (fun i => (hW i).symm)).2
  obtain ⟨V, -, hV⟩ := co_left hWc.1 hWc.2
  have hsZ : HasSubst Z := hasSubst_of_constantCoeff_zero h.1
  have hsW : HasSubst W := hasSubst_of_constantCoeff_zero hW0
  have hVZ : ∀ i, V i = Z i := by
    intro i
    have h1 : subst (fun k => subst Z (W k)) (V i) = subst Z (subst W (V i)) :=
      (subst_comp_subst_apply hsW hsZ (V i)).symm
    rw [hV i, subst_X hsZ] at h1
    calc V i = subst (fun k => subst Z (W k)) (V i) := by simp only [hW]; rw [subst_self]; rfl
      _ = Z i := h1
  exact ⟨W, hWc, hW, fun i => by rw [← hVZ i]; exact hV i⟩

theorem co_inj {Z : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z)
    {f f' : MvPowerSeries (Fin g) K} (e : subst Z f = subst Z f') : f = f' := by
  obtain ⟨W, hW, -, hZW⟩ := co_inv h
  exact co_inj_gen h.1 hW.1 hZW e

theorem co_both_const {Z : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (v : Fin g ⊕ Fin g) : constantCoeff (both Z v) = 0 := by
  cases v with
  | inl i => exact (co_cc_subst (fun _ => constantCoeff_X _) (Z i)).trans (h i)
  | inr i => exact (co_cc_subst (fun _ => constantCoeff_X _) (Z i)).trans (h i)

theorem inL_subst_eq_subst_both {Z : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (f : MvPowerSeries (Fin g) K) : inL (subst Z f) = subst (both Z) (inL f) := by
  have hsZ : HasSubst Z := hasSubst_of_constantCoeff_zero h
  have hsL : HasSubst (fun i : Fin g => (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hsB : HasSubst (both Z) := hasSubst_of_constantCoeff_zero (co_both_const h)
  simp only [inL]
  rw [subst_comp_subst_apply hsZ hsL, subst_comp_subst_apply hsL hsB]
  congr 1; funext i; rw [subst_X hsB]; rfl

theorem co_inR_subst {Z : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (f : MvPowerSeries (Fin g) K) : inR (subst Z f) = subst (both Z) (inR f) := by
  have hsZ : HasSubst Z := hasSubst_of_constantCoeff_zero h
  have hsR : HasSubst (fun i : Fin g => (X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hsB : HasSubst (both Z) := hasSubst_of_constantCoeff_zero (co_both_const h)
  simp only [inR]
  rw [subst_comp_subst_apply hsZ hsR, subst_comp_subst_apply hsR hsB]
  congr 1; funext i; rw [subst_X hsB]; rfl

end

end AbsoluteGrothendieck.UltrametricPolydiscs
