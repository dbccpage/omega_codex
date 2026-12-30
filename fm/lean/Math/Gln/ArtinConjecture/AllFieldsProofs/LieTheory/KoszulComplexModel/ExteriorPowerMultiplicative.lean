import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.CoordinateChangeDefs
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Matrix
namespace ArtinAllFieldsLemmas.ExteriorPowerMultiplicative
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosC

variable {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] {N : ℕ}

def P (f : ι ↪o Fin N) : Matrix (Fin N) ι ℂ := Matrix.of fun x i => if f i = x then 1 else 0

theorem PtP (f : ι ↪o Fin N) : (P f)ᵀ * P f = 1 := by
  ext i j
  simp [P, Matrix.mul_apply, Matrix.one_apply, f.injective.eq_iff]

def pad (f : ι ↪o Fin N) (g : ι' ↪o Fin N) (A : Matrix ι ι' ℂ) : Matrix (Fin N) (Fin N) ℂ := P f * A * (P g)ᵀ

theorem pad_apply (f : ι ↪o Fin N) (g : ι' ↪o Fin N) (A : Matrix ι ι' ℂ) (i : ι) (j : ι') :
    pad f g A (f i) (g j) = A i j := by
  simp [pad, P, Matrix.mul_apply, f.injective.eq_iff, g.injective.eq_iff]

theorem pad_zero (f : ι ↪o Fin N) (g : ι' ↪o Fin N) (A : Matrix ι ι' ℂ) (x y : Fin N) (hy : ∀ j, g j ≠ y) :
    pad f g A x y = 0 := by
  simp [pad, P, Matrix.mul_apply, hy]

theorem lam_pad (f : ι ↪o Fin N) (g : ι' ↪o Fin N) (A : Matrix ι ι' ℂ) (S : Finset ι) (T : Finset ι') :
    MinorMatrix₂ A S T = UnitaryBaseChange.Lam (pad f g A) (S.map f.toEmbedding) (T.map g.toEmbedding) := by
  unfold MinorMatrix₂ UnitaryBaseChange.Lam
  simp only [Matrix.of_apply]
  by_cases h : T.card = S.card
  · have hS : (S.map f.toEmbedding).card = S.card := Finset.card_map _
    have h' : (T.map g.toEmbedding).card = (S.map f.toEmbedding).card := by simp [h]
    rw [dif_pos h, dif_pos h', ← Matrix.det_submatrix_equiv_self (finCongr hS) (A.submatrix _ _)]
    congr 1
    have e1 := Finset.orderEmbOfFin_unique (s := S.map f.toEmbedding) rfl
      (f := fun k => f (S.orderEmbOfFin rfl (finCongr hS k)))
      (fun k => by simp)
      (f.strictMono.comp ((S.orderEmbOfFin rfl).strictMono.comp fun a b hab => hab))
    have e2 := Finset.orderEmbOfFin_unique (s := T.map g.toEmbedding) h'
      (f := fun k => g (T.orderEmbOfFin h (finCongr hS k)))
      (fun k => by simp)
      (g.strictMono.comp ((T.orderEmbOfFin h).strictMono.comp fun a b hab => hab))
    ext a b
    simp only [Matrix.submatrix_apply, ← congrFun e1 a, ← congrFun e2 b, pad_apply]
  · rw [dif_neg h, dif_neg (by simpa using h)]

theorem lam_zero (f : ι ↪o Fin N) (g : ι' ↪o Fin N) (A : Matrix ι ι' ℂ) (X Y : Finset (Fin N))
    (hY : Y ∉ Set.range (fun T : Finset ι' => T.map g.toEmbedding)) : UnitaryBaseChange.Lam (pad f g A) X Y = 0 := by
  obtain ⟨y, hy, hg⟩ : ∃ y ∈ Y, ∀ j, g j ≠ y := by
    by_contra! hc
    refine hY ⟨Finset.univ.filter (fun j => g j ∈ Y), ?_⟩
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun hy => by
      obtain ⟨j, e⟩ := hc y hy
      exact ⟨j, by rw [e]; exact hy, e⟩⟩
  unfold UnitaryBaseChange.Lam
  simp only [Matrix.of_apply]
  split_ifs with h
  · obtain ⟨k, hk⟩ : ∃ k, Y.orderEmbOfFin h k = y := by
      have : y ∈ Set.range (Y.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by
      rw [Matrix.submatrix_apply, hk]; exact pad_zero f g A _ _ hg
  · rfl

theorem exists_emb (ι : Type) [Fintype ι] [LinearOrder ι] {N : ℕ} (h : Fintype.card ι ≤ N) : Nonempty (ι ↪o Fin N) :=
  ⟨(Fintype.orderIsoFinOfCardEq ι rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb h)⟩

end ArtinAllFieldsLemmas.ExteriorPowerMultiplicative

open ArtinAllFieldsLemmas.ExteriorPowerMultiplicative in
theorem ArtinAllFieldsProofs.P3_11.lamMul_holds : ArtinAllFieldsProofs.P3_11.LamMul := by
  unfold ArtinAllFieldsProofs.P3_11.LamMul
  intro ι ι' ι'' _ _ _ _ _ _ A B
  obtain ⟨f⟩ := exists_emb ι (N := Fintype.card ι + Fintype.card ι' + Fintype.card ι'') (by omega)
  obtain ⟨g⟩ := exists_emb ι' (N := Fintype.card ι + Fintype.card ι' + Fintype.card ι'') (by omega)
  obtain ⟨h⟩ := exists_emb ι'' (N := Fintype.card ι + Fintype.card ι' + Fintype.card ι'') (by omega)
  ext S T
  have hp : pad f h (A * B) = pad f g A * pad g h B := by
    unfold pad
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P g)ᵀ (P g), PtP, Matrix.one_mul]
  rw [lam_pad f h, hp, UnitaryBaseChange.Lam_mul, Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (fun U : Finset ι' => U.map g.toEmbedding) (Finset.map_injective _) _ _
    (fun U hU => ?_) (fun U => ?_)).symm
  · rw [lam_zero f g A _ U hU, zero_mul]
  · rw [lam_pad f g, lam_pad g h]
