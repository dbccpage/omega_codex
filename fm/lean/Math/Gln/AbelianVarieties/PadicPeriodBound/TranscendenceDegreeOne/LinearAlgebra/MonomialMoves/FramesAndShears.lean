import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {g δ J : ℕ} [NeZero J] {S S' C : Type} [CommRing S] [CommRing S'] {m : SignedMove} {B B' : Mx g ℤ} {μ : Fin (g + g) → S} {t t' : Mx g S} {u u' : S}
abbrev FrameShearIndex (g δ : ℕ) := Fin (2 * δ + 1) → Option (Fin (g + g))
abbrev FrameShearAuxType (g : ℕ) (S : Type) := Matrix (Option (Fin (g + g))) (Option (Fin (g + g))) S
def piM (f : Fin (2 * δ + 1) → FrameShearAuxType g S) : Matrix (FrameShearIndex g δ) (FrameShearIndex g δ) S := fun r r' => ∏ s, f s (r s) (r' s)
theorem piMatrix_mul (f f' : Fin (2 * δ + 1) → FrameShearAuxType g S) : piM f * piM f' = piM (f * f') := by
  ext r r'
  simp only [piM, Matrix.mul_apply, Pi.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun s a => f s (r s) a * f' s a (r' s)).symm
def colM (μ : Fin (g + g) → S) : FrameShearAuxType g S := fun a a' => a'.elim (a.elim 0 μ) fun _ => 0
def flM (δ : ℕ) (o : FrameShearAuxType g S) : Matrix (FrameShearIndex g δ) (FrameShearIndex g δ) S := ∑ s, piM (Pi.mulSingle s o)
theorem fill_eq (r r' : LetterRow g δ) : fill μ r r' = flM δ (colM μ) r.1 r'.1 ∧ fill μ r r' = flM δ (colM μ)ᵀ r'.1 r.1 := by
  have a : fill μ r r' = flM δ (colM μ) r.1 r'.1 := by
    rw [fill, flM, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [piM, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Pi.mulSingle_eq_same,
      Finset.prod_congr rfl fun x h => by rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase h), one_apply], Finset.prod_boole]
    simp only [Function.eq_update_iff, colM]
    cases r'.1 s <;> cases r.1 s <;> simp [ite_and]
  refine ⟨a, a.trans ?_⟩
  simp only [flM, Matrix.sum_apply, piM]
  exact Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun x _ => by by_cases h : x = s <;> simp [Pi.mulSingle_apply, h, one_apply, eq_comm]
theorem piMatrix_const_intertwine {o a a' : FrameShearAuxType g S} (h : o * a = a' * o) : piM (fun _ => o) * flM δ a = flM δ a' * piM fun _ => o := by
  simp only [flM, Finset.mul_sum, Finset.sum_mul, piMatrix_mul]
  exact Finset.sum_congr rfl fun s _ => congrArg _ (funext fun x => by by_cases e : x = s <;> simp [Pi.mulSingle_apply, e, h])
theorem tens_a (r r' : LtJ g δ J) : (tens (C := C) t u).a r r' = if r.2 = r'.2 ∧ r.1.2 = r'.1.2 then u ^ (r.1.2 : ℕ) * piM (fun _ => dm 1 t) r.1.1 r'.1.1 else 0 := rfl
theorem has_iff_of_piMatrix_ne_zero {r r' : FrameShearIndex g δ} (y : Lt) (a) (h : piM (fun _ => dm 1 t) r r' ≠ 0) : y.Has (r, a) ↔ y.Has (r', a) := and_congr_right fun _ => forall_congr' fun s => by
  have : dm 1 t (r s) (r' s) ≠ 0 := fun z => h (Finset.prod_eq_zero (Finset.mem_univ s) z)
  revert this; dsimp only
  cases r s <;> cases r' s <;> simp [dm]
theorem tensor_rowMatrix (y y' : Lt) (F : Matrix (FrameShearIndex g δ) (FrameShearIndex g δ) S) :
    (tens (C := C) t u).a * arr (J := J) y y' (fun r' r => F r'.1 r.1) = arr y y' (fun r' r => u ^ y'.a * (piM (fun _ => dm 1 t) * F : Matrix _ _ S) r'.1 r.1) ∧
    arr (J := J) y y' (fun r' r => F r'.1 r.1) * (tens (C := C) t u).a = arr y y' fun r' r => u ^ y.a * (F * piM (fun _ => dm 1 t) : Matrix _ _ S) r'.1 r.1 := by
  constructor <;> ext ⟨⟨p, a⟩, c⟩ ⟨⟨p', a'⟩, c'⟩ <;>
    simp only [Matrix.mul_apply, tens_a, sum_prod_type, ite_and, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  · rw [arr, ← Finset.sum_const_zero, ← Finset.sum_ite_irrel]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : piM (fun _ => dm 1 t) p q = 0
    · simp [z]
    · rw [arr, mul_ite, mul_zero]; exact if_ctx_congr (by rw [has_iff_of_piMatrix_ne_zero y' a z]) (fun h => by rw [← h.1.1, mul_assoc]) fun _ => rfl
  · rw [arr, ← Finset.sum_const_zero, ← Finset.sum_ite_irrel]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : piM (fun _ => dm 1 t) q p' = 0
    · simp [z]
    · rw [arr, ite_mul, zero_mul]; exact if_ctx_congr (by rw [has_iff_of_piMatrix_ne_zero y a' z]) (fun h => by rw [← h.2.1.1, mul_left_comm]) fun _ => rfl
theorem rowMatrix_congr {y y' : Lt} {F F' : LetterRow g δ → LetterRow g δ → S} (h : ∀ r' r, y'.Has r' → y.Has r → F r' r = F' r' r) : arr (J := J) y y' F = arr y y' F' :=
  Matrix.ext fun _ _ => if_ctx_congr .rfl (fun a => h _ _ a.1 a.2.1) fun _ => rfl
theorem fill_zero {y y' : Lt} {r r' : LetterRow g δ} (h : y.Has r) (h' : y'.Has r') (l : y.i ≤ y'.i) : fill μ r r' = 0 :=
  Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => if_neg fun k => by
    have := (h'.2 s).2 (((h.2 s).1 (by simp [k.2])).trans_le l); simp [k.1] at this
theorem tens_nil (o : m.IsAdmissibleMove δ) (e : u • (tᵀ * B'.map (↑) * t) = B.map (↑)) :
    (tens (C := C) t u).a * (m.nil B μ : Matrix (LtJ g δ J) _ S) = m.nil B' (t *ᵥ μ) * (tens (C := C) t u).a := by
  have h := fun x a => (o.2.2 x a).2.2.2.2
  clear o
  induction m with
  | nil => exact (mul_zero _).trans (zero_mul _).symm
  | cons x m k =>
    rw [nil_cons, nil_cons, mul_add, add_mul, k fun y a => h y (List.mem_cons_of_mem _ a), mul_smul_comm, smul_mul_assoc]
    congr 2
    obtain a | a := h x List.mem_cons_self
    · have b := fun μ ν : Fin (g + g) → S => rowMatrix_congr (J := J) (F := fun r' r : LetterRow g δ => fill μ r' r + fill ν r r') fun r' r p q =>
        (congrArg₂ (· + ·) (fill_eq r' r).1 (fill_zero q p (a.1.ge.trans' (Nat.le_succ _)))).trans (add_zero _)
      rw [b, b, (tensor_rowMatrix _ _ _).1, (tensor_rowMatrix _ _ _).2, a.2, piMatrix_const_intertwine (a' := colM (t *ᵥ μ))]
      ext (_ | i) (_ | i') <;> simp [Matrix.mul_apply, dm, colM, mulVec, dotProduct]
    · have b := fun μ ν : Fin (g + g) → S => rowMatrix_congr (J := J) (F := fun r' r : LetterRow g δ => fill μ r' r + fill ν r r') fun r' r p q =>
        (congrArg₂ (· + ·) (fill_zero p q (a.1.le.trans' (Nat.le_succ _))) (fill_eq r r').2).trans (zero_add _)
      rw [b, b, (tensor_rowMatrix _ _ _).1, (tensor_rowMatrix _ _ _).2, ← a.2, ← piMatrix_const_intertwine (a := (colM ((t *ᵥ μ) ᵥ* B'.map (↑) ᵥ* t))ᵀ)]
      · refine rowMatrix_congr fun r' r _ _ => ?_
        rw [pow_succ, mul_assoc, ← e, vecMul_smul, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose]
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← (fill_eq r (q, 0)).2, ← (fill_eq r (q, 0)).2, mul_left_comm u]
        simp [fill, Finset.mul_sum]
      · generalize (t *ᵥ μ) ᵥ* B'.map (↑) = ν
        ext (_ | i) (_ | i') <;> simp [Matrix.mul_apply, dm, colM, vecMul, dotProduct]
theorem tens_sh (o : m.IsAdmissibleMove δ) (e : u • (tᵀ * B'.map (↑) * t) = B.map (↑)) :
    (tens t u * m.sh B μ : Aff (LtJ g δ J) C S) = m.sh B' (t *ᵥ μ) * tens t u := Aff.ext (by
  change _ * (1 + _) = (1 + _) * _
  rw [mul_add, add_mul, tens_nil o e, mul_one, one_mul]) (by change _ * 0 + 0 = _ * 0 + 0; simp only [Matrix.mul_zero])
theorem tens_mul : (tens (t * t') (u * u') : Aff (LtJ g δ J) C S) = tens t u * tens t' u' := Aff.ext (by
  have : (fun _ => dm 1 (t * t') : Fin (2 * δ + 1) → FrameShearAuxType g S) = (fun _ => dm 1 t) * fun _ => dm 1 t' := by
    ext _ (_ | i) (_ | i') <;> simp [Matrix.mul_apply, dm]
  ext ⟨⟨p, a⟩, c⟩ ⟨⟨p', a'⟩, c'⟩
  simp only [Aff.mul_a, tens_a, this, ← piMatrix_mul, Matrix.mul_apply, sum_prod_type, ite_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> simp [Finset.mul_sum, mul_pow, mul_mul_mul_comm]) (by change 0 = _ * 0 + 0; rw [Matrix.mul_zero, add_zero])
theorem tens_one : (tens 1 1 : Aff (LtJ g δ J) C S) = 1 := Aff.ext (by
  have : (dm 1 1 : FrameShearAuxType g S) = 1 := by ext (_ | i) (_ | i') <;> simp [dm, one_apply]
  ext ⟨⟨p, a⟩, c⟩ ⟨⟨p', a'⟩, c'⟩
  simp [tens_a, this, piM, one_apply, Finset.prod_boole, ← funext_iff, ← ite_and, and_comm, and_assoc]) rfl
theorem tens_map (f : S →+* S') : Aff.map f (tens t u : Aff (LtJ g δ J) C S) = tens (t.map f) (f u) := Aff.ext (by
  have : ∀ a a', f (dm 1 t a a') = dm 1 (t.map f) a a' := by rintro (_ | i) (_ | i') <;> simp [dm]
  ext r r'
  change f (_ : S) = _
  simp [tens_a, piM, apply_ite f, this]) (Matrix.map_zero _ f.map_zero)

end TranscendenceDegreeOne.E
