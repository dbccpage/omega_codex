import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.KoikeCauchyDeterminant
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.SplitTorusWhittaker
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section gen
variable {A : Type} [CommRing A] {n : ℕ}
theorem superdiagSum_eq_first_add_last (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) A) : supA M = firstSuperdiagSum M + lastSuperdiagSum M := by
  let f : ℕ → A := fun i => if h : i + 1 < 2 * n + 1 then M ⟨i, by omega⟩ ⟨i + 1, h⟩ else 0
  have e1 : ∀ i : Fin (2 * n + 1), (∑ j : Fin (2 * n + 1), if (j : ℕ) = i + 1 then M i j else 0) = f i := fun i => by
    by_cases h : (i : ℕ) + 1 < 2 * n + 1
    · rw [Finset.sum_eq_single ⟨i + 1, h⟩ (fun j _ e => if_neg fun e' => e (Fin.ext e')) (by simp)]
      simp only [f]; rw [dif_pos h]; simp
    · rw [Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)]
      simp only [f]; rw [dif_neg h]
  have e2 : ∑ i ∈ Finset.range (2 * n + 1), f i = ∑ i ∈ Finset.range (n + n + 1), f i := by
    rw [show 2 * n + 1 = n + n + 1 by omega]
  have e3 : f (n + n) = 0 := by simp [f]; omega
  rw [superdiagonalSum_fin, Finset.sum_congr rfl fun i _ => e1 i, Fin.sum_univ_eq_sum_range f, e2, Finset.sum_range_succ,
    e3, add_zero, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range f, ← Fin.sum_univ_eq_sum_range fun i => f (n + i), firstSuperdiagSum, lastSuperdiagSum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    simp only [f]; rw [dif_pos (by omega)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    simp only [f]; rw [dif_pos (by omega)]
def dS (n : ℕ) (A : Type) [CommRing A] (i : Fin (2 * n + 1)) : Aˣ := (-1) ^ ((i : ℕ) - n)
theorem conj_apply (t : Fin n → Aˣ) (u : GL (Fin n) A) (a b) :
    (dg t * u * (dg t)⁻¹).val a b = (t a).val * u.val a b * ((t b)⁻¹).val := by
  have : ((dg t)⁻¹).val = diagonal fun i => ((t i)⁻¹).val := rfl
  rw [Units.val_mul, Units.val_mul, this, diagonalGL_val, mul_diagonal, diagonal_mul]
theorem sup_conj (u : GL (Fin (2 * n + 1)) A) :
    firstSuperdiagSum (dg (dS n A) * u * (dg (dS n A))⁻¹).val - lastSuperdiagSum (dg (dS n A) * u * (dg (dS n A))⁻¹).val = supA u.val := by
  rw [superdiagSum_eq_first_add_last, firstSuperdiagSum, lastSuperdiagSum, firstSuperdiagSum, lastSuperdiagSum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    rw [conj_apply]
    simp [dS, show (i : ℕ) - n = 0 by omega, show (i : ℕ) + 1 - n = 0 by omega]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_apply]
    simp only [dS, show n + (i : ℕ) - n = i by omega, show n + (i : ℕ) + 1 - n = i + 1 by omega]
    rcases Nat.even_or_odd (i : ℕ) with h | h
    · simp [h.neg_one_pow, h.add_one.neg_one_pow, Units.val_neg]
    · simp [h.neg_one_pow, h.add_one.neg_one_pow, Units.val_neg]
end gen
section mix
variable {n : ℕ}
theorem mix_indexEquiv_inl_inl (x y : Fin n → ℤ) (i) : mix x y (ixE n (.inl (.inl i))) = x i := by
  simp [mix, ixE]
theorem mix_indexEquiv_inl_inr (x y : Fin n → ℤ) (i) : mix x y (ixE n (.inl (.inr i))) = -y i := by
  have := i.2
  have a : ¬ 2 * n - (i : ℕ) < n := by omega
  have b : ¬ 2 * n - (i : ℕ) = n := by omega
  have c : 2 * n - (2 * n - (i : ℕ)) = i := by omega
  simp [mix, ixE, a, b, c]
theorem mix_indexEquiv_inr (x y : Fin n → ℤ) : mix x y (ixE n (.inr ())) = 0 := by
  simp [mix, ixE]
theorem lastEntry_eq_of_one_le (hn : 1 ≤ n) (x : Fin n → ℤ) : lastZ x = x ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SymplecticTransfer.LC.lastZ_eq_apply_last m x
theorem mix_anti_iff (hn : 1 ≤ n) (x y : Fin n → ℤ) :
    Antitone (mix x y) ↔ (Antitone x ∧ 0 ≤ lastZ x) ∧ (Antitone y ∧ 0 ≤ lastZ y) := by
  refine ⟨fun hm => ⟨⟨fun i j l => ?_, ?_⟩, ⟨fun i j l => ?_, ?_⟩⟩, fun h => KoikeCauchyDeterminant.mix_anti ⟨x, h.1⟩ ⟨y, h.2⟩⟩
  · have := hm (a := ixE n (.inl (.inl i))) (b := ixE n (.inl (.inl j))) (by show (i : ℕ) ≤ j; exact l)
    rwa [mix_indexEquiv_inl_inl, mix_indexEquiv_inl_inl] at this
  · have := hm (a := ixE n (.inl (.inl ⟨n - 1, by omega⟩))) (b := ixE n (.inr ()))
      (by show n - 1 ≤ n; omega)
    rw [mix_indexEquiv_inl_inl, mix_indexEquiv_inr] at this
    rwa [lastEntry_eq_of_one_le hn]
  · have l' : (i : ℕ) ≤ j := l
    have := j.2
    have := hm (a := ixE n (.inl (.inr j))) (b := ixE n (.inl (.inr i))) (by show 2 * n - (j : ℕ) ≤ 2 * n - i; omega)
    rw [mix_indexEquiv_inl_inr, mix_indexEquiv_inl_inr] at this
    omega
  · have := hm (a := ixE n (.inr ())) (b := ixE n (.inl (.inr ⟨n - 1, by omega⟩)))
      (by show n ≤ 2 * n - (n - 1); omega)
    rw [mix_indexEquiv_inr, mix_indexEquiv_inl_inr] at this
    rw [lastEntry_eq_of_one_le hn]; omega
end mix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem evalAt_torusElement_apply (w : Ov v) (μ : LocalCocharacter n v) (i j) :
    evO w ((tA μ).val i j) = if i = j then (unif w.1 ^ μ w i).val else 0 := by
  rw [← placeComponent_val_apply, placeComponent_tA]
  simp [tμ, diagonalGL_val, diagonal_apply]
theorem residueCard_conjPlace₆ (w : Ov v) : qv (cO w).1 = qv w.1 := by rw [qv_placeOver_eq_qE, qv_placeOver_eq_qE]
def su (w : Ov v) (μ : LocalCocharacter n v) : OddUnitaryIndex n → (Fv E w.1)ˣ :=
  Sum.elim (Sum.elim (fun i => unif w.1 ^ μ w i)
    fun i => Units.map (cW' w).toMonoidHom (unif (cO w).1 ^ (-μ (cO w) i))) fun _ => 1
theorem evalAt_mat_oddLevi_torusElement (w : Ov v) (μ : LocalCocharacter n v) (a b : OddUnitaryIndex n) :
    evO w (mat (mG (tA μ)) a b) = if a = b then (su w μ a).val else 0 := by
  have h2 : ∀ i j, evO w (((tA μ)⁻¹).valᴴ i j) = if i = j then cW' w (unif (cO w).1 ^ (-μ (cO w) i)).val else 0 := fun i j => by
    rw [conjTranspose_apply, evalAt_star_eq_completionConjInv, ← cocharacterTorusElement_neg, evalAt_torusElement_apply]
    by_cases e : i = j
    · subst e; simp
    · simp [e, Ne.symm e]; exact map_zero (cW' w)
  rw [mat_oddLevi]
  rcases a with (a | a) | a <;> rcases b with (b | b) | b
  case inl.inl.inl.inr => simp
  all_goals first
    | exact (h2 a b).trans (by simp only [Sum.inl.injEq, Sum.inr.injEq]; rfl)
    | simp [su, evalAt_torusElement_apply, one_apply]
theorem toGL_oddLevi_torusElement_eq_diagonal (w : Ov v) (μ : LocalCocharacter n v) : ∃ t : Fin (2 * n + 1) → (Fv E w.1)ˣ, toGL w (mG (tA μ)) = dg t ∧
    ∀ a, ‖(t a).val‖ = qv w.1 ^ (-(mix (μ w) (μ (cO w)) a)) := by
  refine ⟨su w μ ∘ (ixE n).symm, Units.ext (Matrix.ext fun a b => ?_), fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := (ixE n).surjective a
    obtain ⟨b, rfl⟩ := (ixE n).surjective b
    rw [toGL_apply_indexEquiv, evalAt_mat_oddLevi_torusElement, diagonalGL_val, diagonal_apply]
    simp
  · obtain ⟨a, rfl⟩ := (ixE n).surjective a
    simp only [Function.comp, Equiv.symm_apply_apply]
    rcases a with (a | a) | a
    · rw [mix_indexEquiv_inl_inl]; exact norm_unif_zpow (v := w.1) _
    · rw [mix_indexEquiv_inl_inr]
      refine (norm_cL _ _).trans ?_
      rw [norm_unif_zpow, residueCard_conjPlace₆]
    · rw [mix_indexEquiv_inr]; simp [su]
theorem δnh_mix (hs : Split v) (w : Ov v) (μ : LocalCocharacter n v) : δnh w.1 (mix (μ w) (μ (cO w))) = δG μ := by
  rw [δG, prod_placesOver_of_split hs w, δnh, ← (ixE n).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, residueCard_conjPlace₆]
  have e1 : ∀ i : Fin n, qv w.1 ^ (-(((↑(2 * n + 1) : ℝ) - 1) / 2 - ((ixE n (.inl (.inl i)) : Fin _) : ℕ)) *
      ((mix (μ w) (μ (cO w)) (ixE n (.inl (.inl i))) : ℤ) : ℝ)) = qv w.1 ^ (-((n : ℤ) - i) * μ w i) := fun i => by
    rw [mix_indexEquiv_inl_inl, ← Real.rpow_intCast]
    congr 1
    simp [ixE]
  have e2 : ∀ i : Fin n, qv w.1 ^ (-(((↑(2 * n + 1) : ℝ) - 1) / 2 - ((ixE n (.inl (.inr i)) : Fin _) : ℕ)) *
      ((mix (μ w) (μ (cO w)) (ixE n (.inl (.inr i))) : ℤ) : ℝ)) = qv w.1 ^ (-((n : ℤ) - i) * μ (cO w) i) := fun i => by
    have := i.2
    rw [mix_indexEquiv_inl_inr, ← Real.rpow_intCast]
    congr 1
    simp only [ixE, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  simp only [e1, e2]
  simp [mix_indexEquiv_inr]
end UnitaryLift.SplitTorusWhittaker
