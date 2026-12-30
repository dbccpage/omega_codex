import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.ToeplitzFolnerShifts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open Matrix Finset

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℚ W]

def pascal (n : ℕ) (a : ℚ) : Matrix (Fin n) (Fin n) ℚ := .of fun i j => a ^ (i.1 - j) * i.1.choose j

theorem pascal_mul (a) (v : Fin n → ℚ) : pascal n a * (vandermonde v)ᵀ = (vandermonde (v · + a))ᵀ := by
  ext i j
  simp only [mul_apply, pascal, of_apply, transpose_apply, vandermonde_apply, add_pow]
  rw [Fin.sum_univ_eq_sum_range fun k => a ^ (i.1 - k) * i.1.choose k * v j ^ k]
  exact (sum_subset_zero_on_sdiff (range_mono i.2) (fun k m => by simp [Nat.choose_eq_zero_of_lt (show i.1 < k by grind)]) fun _ _ => by ring).symm

theorem exists_pascal (A : Finset W) {ε : ℝ} (p : 0 < ε) : ∃ (n : ℕ) (_ : NeZero n) (c : AddChar W (Matrix (Fin n) (Fin n) ℚ)) (σ : Matrix (Fin n) (Fin n) ℚ →+* _) (ψ : Fin n → W)
    (bad : Finset (Fin n)), (∀ w i j, i ≤ j → c w i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j) ∧ #bad ≤ ε * n ∧
      ∀ w ∈ A, ∀ i ∉ bad, ∃ j, ψ j = w + ψ i ∧ c w * σ (single i i 1) = σ (single j i 1) := by
  classical
  obtain ⟨Φ, ne, T, -, sub, -, good, -, many, -⟩ := FormsAsCovers.Summit.Transport.Toeplitz.exists_isFolner A p
  obtain ⟨ℓ, inj⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun p : {p : Φ × Φ // p.1 ≠ p.2} => p.1.1.1 - p.1.2) fun p => sub_ne_zero.2 (Subtype.val_injective.ne p.2)
  let e := Φ.equivFin.symm
  obtain ⟨u, h⟩ : IsUnit (vandermonde fun i => ℓ (e i))ᵀ := by
    rw [isUnit_transpose, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_vandermonde_ne_zero_iff]
    exact fun i j k => e.injective (by_contra fun n => inj ⟨(_, _), n⟩ (by simpa [sub_eq_zero]))
  refine ⟨#Φ, ⟨ne.card_pos.ne'⟩, ⟨fun w => pascal _ (ℓ w), u.mul_left_inj.1 (by simp [h, pascal_mul]), fun a b => u.mul_left_inj.1 (by
    simp only [h, mul_assoc, pascal_mul, map_add, add_assoc, add_comm (ℓ a)])⟩, MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct u), (e ·), univ.filter fun i => (e i).1 ∉ T,
    fun w i j l => ?_, ?_, fun w m i k => ⟨e.symm ⟨_, good w m (e i) (by simpa using k)⟩, by simp, ?_⟩⟩
  · obtain rfl | l := l.eq_or_lt
    exacts [by simp [pascal], by simp [pascal, l.ne, Nat.choose_eq_zero_of_lt l]]
  · grw [card_le_card_of_injOn (t := Φ \ T) (e · |>.1) (fun i => by simp) (Subtype.val_injective.comp e.injective).injOn, cast_card_sdiff sub]; linarith
  simp only [MulSemiringAction.toRingHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ← mul_assoc, AddChar.coe_mk, h, pascal_mul]
  congr 1
  ext a b
  obtain rfl | n := eq_or_ne b i
  exacts [by simp [add_comm], by simp [n]]

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
