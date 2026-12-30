import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.PreparedPair

open Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TestFunctionLastRow

variable {R : Type} [CommRing R] {m : ℕ}

def LastRowVanishesOffDiagonal (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Prop := ∀ j : Fin m, M (Fin.last m) j.castSucc = 0

def ul (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) R := M.submatrix Fin.castSucc Fin.castSucc

theorem upperLeftBlock_mul₆ (M N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hN : LastRowVanishesOffDiagonal N) : ul (M * N) = ul M * ul N := by
  ext i j
  show (M * N) i.castSucc j.castSucc = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hN j, mul_zero, add_zero]
  rfl

theorem upperLeftBlock_one₈ : ul (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = 1 := by
  ext i j
  show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.castSucc j.castSucc = _
  rw [Matrix.one_apply, Matrix.one_apply]
  simp [Fin.castSucc_inj]

theorem lr_uni (b : GL (Fin (m + 1)) R) (hb : Uni b) : LastRowVanishesOffDiagonal b.val := by
  intro j
  rw [hb _ _ (Fin.le_last _), if_neg (Fin.castSucc_lt_last j).ne']

theorem lr_mul (M N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hM : LastRowVanishesOffDiagonal M) (hN : LastRowVanishesOffDiagonal N) : LastRowVanishesOffDiagonal (M * N) := by
  intro j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hN j, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun c _ => by rw [hM c, zero_mul]

theorem main : ReductionTheory.St_mat → UnipotentFactorisationUpperBlock := by
  intro hmat R _ m h b η hb hup
  have M1 := hmat R (m + 1)
  have hbi : Uni b⁻¹ := ((M1.z0 _).2.1).mpr ((M1.zs 0).2.2 b (((M1.z0 _).2.1).mp hb))
  have upe := fun a : GL (Fin m) R => (M1.up m m.le_succ a).2.2.2.2
  have lr_up : ∀ a : GL (Fin m) R, LastRowVanishesOffDiagonal (up m.le_succ a).val := by
    intro a j
    rw [upe a]
    have h1 : ¬ ((Fin.last m).val < m ∧ j.castSucc.val < m) := by simp
    rw [dif_neg h1, if_neg (Fin.castSucc_lt_last j).ne']
  have ul_up : ∀ a : GL (Fin m) R, ul (up m.le_succ a).val = a.val := by
    intro a
    ext i j
    show (up m.le_succ a).val i.castSucc j.castSucc = _
    rw [upe a, dif_pos ⟨i.2, j.2⟩]
    rfl
  have hη : η = b⁻¹ * up m.le_succ h := by rw [hup]; group
  have hηi : η⁻¹ = up m.le_succ h⁻¹ * b := by rw [hη, map_inv]; group
  have lb := lr_uni b hb
  have lbi := lr_uni b⁻¹ hbi
  have lη : LastRowVanishesOffDiagonal η.val := by rw [hη, Units.val_mul]; exact lr_mul _ _ lbi (lr_up h)
  have lηi : LastRowVanishesOffDiagonal (η⁻¹).val := by rw [hηi, Units.val_mul]; exact lr_mul _ _ (lr_up _) lb
  let b' : GL (Fin m) R := ⟨ul b.val, ul (b⁻¹).val, by rw [← upperLeftBlock_mul₆ _ _ lbi, ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlock_one₈],
    by rw [← upperLeftBlock_mul₆ _ _ lb, ← Units.val_mul, inv_mul_cancel, Units.val_one, upperLeftBlock_one₈]⟩
  let η' : GL (Fin m) R := ⟨ul η.val, ul (η⁻¹).val, by rw [← upperLeftBlock_mul₆ _ _ lηi, ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlock_one₈],
    by rw [← upperLeftBlock_mul₆ _ _ lη, ← Units.val_mul, inv_mul_cancel, Units.val_one, upperLeftBlock_one₈]⟩
  refine ⟨b', η', ?_, ?_, fun i j => ⟨rfl, rfl⟩, ?_⟩
  · intro a c hac
    show b.val a.castSucc c.castSucc = _
    rw [hb _ _ (Fin.castSucc_le_castSucc_iff.mpr hac)]
    simp [Fin.castSucc_inj]
  · apply Units.ext
    show h.val = ul b.val * ul η.val
    rw [← upperLeftBlock_mul₆ _ _ lη, ← Units.val_mul, ← hup, ul_up]
  · have key : ∀ i : Fin m, i.val + 1 = m → b.val i.castSucc (Fin.last m) = -η.val i.castSucc (Fin.last m) := by
      intro i hi
      have h0 : (up m.le_succ h).val i.castSucc (Fin.last m) = 0 := by
        rw [upe h]
        have h1 : ¬ (i.castSucc.val < m ∧ (Fin.last m).val < m) := by simp
        rw [dif_neg h1, if_neg (Fin.castSucc_lt_last i).ne]
      rw [hup, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc] at h0
      have h2 : η.val (Fin.last m) (Fin.last m) = 1 := by
        rw [hη, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
        have e1 : ∑ c : Fin m, (b⁻¹).val (Fin.last m) c.castSucc * (up m.le_succ h).val c.castSucc (Fin.last m) = 0 :=
          Finset.sum_eq_zero fun c _ => by rw [lbi c, zero_mul]
        rw [e1, zero_add, hbi _ _ le_rfl, if_pos rfl, one_mul, upe h]
        have h1 : ¬ ((Fin.last m).val < m ∧ (Fin.last m).val < m) := by simp
        rw [dif_neg h1, if_pos rfl]
      have h3 : ∑ c : Fin m, b.val i.castSucc c.castSucc * η.val c.castSucc (Fin.last m) = η.val i.castSucc (Fin.last m) := by
        rw [Finset.sum_eq_single i]
        · rw [hb _ _ le_rfl, if_pos rfl, one_mul]
        · intro c _ hc
          have hle : c.castSucc ≤ i.castSucc := by
            rw [Fin.castSucc_le_castSucc_iff, Fin.le_def]; have := c.2; omega
          rw [hb _ _ hle, if_neg (fun e => hc (Fin.castSucc_injective _ e).symm), zero_mul]
        · intro hh; exact absurd (Finset.mem_univ i) hh
      rw [h3, h2, mul_one] at h0
      exact eq_neg_of_add_eq_zero_right h0
    unfold sup
    rw [Fin.sum_univ_castSucc]
    have e0 : ∑ c : Fin (m + 1), (if 0 ≤ (Fin.last m).val ∧ (Fin.last m).val + 1 = c.val then b.val (Fin.last m) c else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => by
        rw [if_neg]; intro hh; have := c.2; simp at hh; omega
    rw [e0, add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_castSucc]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_last, Nat.zero_le, true_and]
    by_cases ha : a.val + 1 = m
    · rw [if_pos ha, if_pos ha, key a ha]
    · rw [if_neg ha, if_neg ha, neg_zero]

end GeneralLinearForms.Proofs₂.TestFunctionLastRow
