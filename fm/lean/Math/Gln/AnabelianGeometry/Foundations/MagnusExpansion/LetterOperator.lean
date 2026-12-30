import Gln.AnabelianGeometry.Foundations.MagnusExpansion.WordCoefficients

namespace PadicSections
namespace MagnusFiltration
namespace FirstLetterOperator

open Classical WordCoefficientFiltration

variable (g n : ℕ)

def ax : SL (g + 1) := (0, true)

def ay : SL (g + 1) := (0, false)

noncomputable def K (i : Fin (g + 1)) : FreeAlgebra ℤ (SL (g + 1)) :=
  (FreeAlgebra.ι ℤ (i, true) * FreeAlgebra.ι ℤ (i, false) -
      FreeAlgebra.ι ℤ (i, false) * FreeAlgebra.ι ℤ (i, true)) *
    (truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, true)) * truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, false)))

noncomputable def TailCommutatorProduct : FreeAlgebra ℤ (SL (g + 1)) :=
  (List.ofFn fun i : Fin g => 1 + K g n i.succ).prod

noncomputable def Lyw : List (SL (g + 1)) → FreeAlgebra ℤ (SL (g + 1))
  | [] => FreeAlgebra.ι ℤ (ay g)
  | a :: e => if a = ax g then
      (TailCommutatorProduct g n - 1) * (freeAlgebraWord e + freeAlgebraWord (a :: e) + Lyw e) +
        TailCommutatorProduct g n * (FreeAlgebra.ι ℤ (ax g) * Lyw e)
    else FreeAlgebra.ι ℤ (ay g) * freeAlgebraWord (a :: e)

noncomputable def LetterOperator₂ : FreeAlgebra ℤ (SL (g + 1)) →ₗ[ℤ] FreeAlgebra ℤ (SL (g + 1)) :=
  (FreeAlgebra.basisFreeMonoid ℤ (SL (g + 1))).constr ℤ fun m => Lyw g n m.toList

theorem letterOperator_freeAlgebraWord (e : List (SL (g + 1))) : LetterOperator₂ g n (freeAlgebraWord e) = Lyw g n e := by
  have := (FreeAlgebra.basisFreeMonoid ℤ (SL (g + 1))).constr_basis ℤ
    (fun m => Lyw g n m.toList) (FreeMonoid.ofList e)
  rw [basis_eq, FreeMonoid.toList_ofList] at this
  exact this

theorem ext_words {X M : Type} [AddCommGroup M] (f f' : FreeAlgebra ℤ X →+ M)
    (h : ∀ e : List X, f (freeAlgebraWord e) = f' (freeAlgebraWord e)) : f = f' := by
  ext c
  rw [decomp c, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_zsmul, map_zsmul, h]

theorem key (m : FreeAlgebra ℤ (SL (g + 1))) :
    LetterOperator₂ g n (FreeAlgebra.ι ℤ (ax g) * m) + m + FreeAlgebra.ι ℤ (ax g) * m + LetterOperator₂ g n m =
      TailCommutatorProduct g n * (1 + FreeAlgebra.ι ℤ (ax g)) * (m + LetterOperator₂ g n m) := by
  have h : (LetterOperator₂ g n).toAddMonoidHom.comp (AddMonoidHom.mulLeft (FreeAlgebra.ι ℤ (ax g))) +
      AddMonoidHom.id _ + AddMonoidHom.mulLeft (FreeAlgebra.ι ℤ (ax g)) + (LetterOperator₂ g n).toAddMonoidHom =
      (AddMonoidHom.mulLeft (TailCommutatorProduct g n * (1 + FreeAlgebra.ι ℤ (ax g)))).comp
        (AddMonoidHom.id _ + (LetterOperator₂ g n).toAddMonoidHom) := by
    refine ext_words _ _ fun e => ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe]
    rw [← freeAlgebraWord_cons₂, letterOperator_freeAlgebraWord, letterOperator_freeAlgebraWord, Lyw, if_pos rfl, freeAlgebraWord_cons₂]
    noncomm_ring
  have := DFunLike.congr_fun h m
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
    AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe] at this
  exact this

theorem Filt_K (i : Fin (g + 1)) : WordCoefficientFiltration.Filt 2 (K g n i) :=
  Filt_mono (Filt_mul (Filt_sub (Filt_mul (Filt_iota _) (Filt_iota _))
    (Filt_mul (Filt_iota _) (Filt_iota _))) (Filt_zero_level _)) (by omega)

theorem Filt_prod_sub_one {X : Type} (l : List (FreeAlgebra ℤ X))
    (h : ∀ k ∈ l, WordCoefficientFiltration.Filt 2 (k - 1)) : WordCoefficientFiltration.Filt 2 (l.prod - 1) := by
  induction l with
  | nil => intro e _; rw [List.prod_nil, sub_self, wordCoeff_zero₄]
  | cons k l ih =>
    rw [List.prod_cons, show k * l.prod - 1 = (k - 1) * l.prod + (l.prod - 1) by noncomm_ring]
    exact Filt_add (Filt_mono (Filt_mul (h k (by simp)) (Filt_zero_level _)) (by omega))
      (ih fun k' hk' => h k' (by simp [hk']))

theorem filt_two_tailCommutatorProduct_sub_one : WordCoefficientFiltration.Filt 2 (TailCommutatorProduct g n - 1) := by
  refine Filt_prod_sub_one _ fun k hk => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
  rw [add_sub_cancel_left]
  exact Filt_K g n _

theorem Filt_Lyw (e : List (SL (g + 1))) : WordCoefficientFiltration.Filt (e.length + 1) (Lyw g n e) := by
  induction e with
  | nil => exact Filt_iota _
  | cons a e ih =>
    simp only [Lyw]
    split_ifs with h
    · refine Filt_add (Filt_mono (Filt_mul (filt_two_tailCommutatorProduct_sub_one g n) (Filt_add (Filt_add
        (Filt_freeAlgebraWord e le_rfl) (Filt_mono (Filt_freeAlgebraWord (a :: e) le_rfl) (by simp)))
        (Filt_mono ih (by omega)))) (by simp; omega)) ?_
      exact Filt_mono (Filt_mul (Filt_zero_level _) (Filt_mul (Filt_iota _) ih)) (by simp)
    · rw [← freeAlgebraWord_cons₂]; exact Filt_freeAlgebraWord _ (by simp)

theorem letterOperator_raises_weight (p w m : ℕ) {c : FreeAlgebra ℤ (SL (g + 1))} (hc : HasCoeffWeightGe p w m c) :
    HasCoeffWeightGe p w (m + w) (LetterOperator₂ g n c) := by
  rw [decomp c, map_sum]
  refine hasCoeffWeightGe_sum _ _ fun b _ => ?_
  rw [map_zsmul, letterOperator_freeAlgebraWord]
  refine hasCoeffWeightGe_mono (hasCoeffWeightGe_smul_of_filt (hc b.toList) (Filt_Lyw g n _)) ?_
  rw [Nat.mul_add, mul_one]; omega

noncomputable def Lop (a : SL (g + 1)) : Module.End ℤ (FreeAlgebra ℤ (SL (g + 1))) :=
  if a = ay g then LetterOperator₂ g n else Algebra.lmul ℤ (FreeAlgebra ℤ (SL (g + 1))) (FreeAlgebra.ι ℤ a)

noncomputable def phi : FreeAlgebra ℤ (SL (g + 1)) →ₐ[ℤ] Module.End ℤ (FreeAlgebra ℤ (SL (g + 1))) :=
  FreeAlgebra.lift ℤ (Lop g n)

theorem phi_iota (a : SL (g + 1)) : phi g n (FreeAlgebra.ι ℤ a) = Lop g n a :=
  FreeAlgebra.lift_ι_apply _ _

theorem lop_ay_eq_letterOperator (c : FreeAlgebra ℤ (SL (g + 1))) : Lop g n (ay g) c = LetterOperator₂ g n c := by
  simp [Lop]

theorem Lop_ne {a : SL (g + 1)} (ha : a ≠ ay g) (c : FreeAlgebra ℤ (SL (g + 1))) :
    Lop g n a c = FreeAlgebra.ι ℤ a * c := by
  have h : Lop g n a = Algebra.lmul ℤ (FreeAlgebra ℤ (SL (g + 1))) (FreeAlgebra.ι ℤ a) := if_neg ha
  rw [h]; rfl

theorem Lop_raise (p w m : ℕ) (a : SL (g + 1)) {c : FreeAlgebra ℤ (SL (g + 1))}
    (hc : HasCoeffWeightGe p w m c) : HasCoeffWeightGe p w (m + w) (Lop g n a c) := by
  by_cases ha : a = ay g
  · subst ha; rw [lop_ay_eq_letterOperator]; exact letterOperator_raises_weight g n p w m hc
  · rw [Lop_ne g n ha]; simpa using hasCoeffWeightGe_mul_of_filt (Filt_iota a) hc

theorem phi_freeAlgebraWord_raise (p w : ℕ) (e : List (SL (g + 1))) : ∀ (m : ℕ) (c : FreeAlgebra ℤ (SL (g + 1))),
    HasCoeffWeightGe p w m c → HasCoeffWeightGe p w (m + w * e.length) (phi g n (freeAlgebraWord e) c) := by
  induction e with
  | nil => intro m c hc; simpa [freeAlgebraWord_nil] using hc
  | cons a e ih =>
    intro m c hc
    rw [freeAlgebraWord_cons₂, map_mul, Module.End.mul_apply, phi_iota]
    have := Lop_raise g n p w _ a (ih m c hc)
    refine hasCoeffWeightGe_mono this ?_
    simp only [List.length_cons, Nat.mul_add, mul_one]; omega

end FirstLetterOperator
end MagnusFiltration
end PadicSections
