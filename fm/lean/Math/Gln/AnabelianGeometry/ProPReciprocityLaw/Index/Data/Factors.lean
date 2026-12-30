import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Fields
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Countable

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Index.Package
open Matrix Family Family.Varieties ProP.Count

variable {g a b : ℕ} {Ω Ω' : Mat g ℂ} {A : Mat a ℂ} {B : Mat b ℂ} {S : Set ℂ} {σ : ℂ ≃+* ℂ}

theorem map_intCast_mul {R m n o : Type} [Ring R] [Fintype n] (φ : Matrix m n ℤ) (ψ : Matrix n o ℤ) :
    (φ * ψ).map (Int.cast : ℤ → R) = φ.map (Int.cast : ℤ → R) * ψ.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem eq_of_isHom_one (h : IsHom Ω Ω' 1) : Ω' = Ω := by
  obtain ⟨L, h⟩ := h
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one] at h
  obtain rfl : 1 = L := ext fun i j => by
    have := congrFun₂ h i (Fin.natAdd g j)
    simp only [periods, mul_apply, of_apply, Fin.append_right] at this
    simpa [Pi.single_apply, one_apply, eq_comm] using this
  ext i j
  simpa [periods] using congrFun₂ h i (Fin.castAdd g j)

def IsFactor (A : Mat a ℂ) (B : Mat b ℂ) (Ω : Mat g ℂ) : Prop :=
  ∃ u u' v v', IsHom A Ω u ∧ IsHom Ω A u' ∧ IsHom B Ω v ∧ IsHom Ω B v' ∧ u * u' + v * v' = 1

theorem countable_isFactor (g : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) :
    {Ω : Mat g ℂ | IsFactor A B Ω}.Countable := by
  have (m n : ℕ) : Countable (Matrix (Fin m) (Fin n) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  simp only [IsFactor, Set.ofPred_exists, Set.countable_iUnion_iff]
  refine fun u u' v v' => Set.Subsingleton.countable ?_
  rintro Ω ⟨hu, -, hv, -, total⟩ Ω' ⟨-, hu', -, hv', -⟩
  exact eq_of_isHom_one (total ▸ isHom_add (Varieties.isHom_mul hu hu') (Varieties.isHom_mul hv hv'))

theorem exists_conjugate_comp (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (hA : IsPeriodMatrix A)
    (k : IsConjugate σ Ω Ω') (kA : IsConjugate σ A A) {γ} (hγ : IsTateMatrix (l := 3) σ Ω Ω' γ) {u u'}
    (hu : IsHom A Ω u) (hu' : IsHom Ω A u') : ∃ w w', IsHom A Ω' w ∧ IsHom Ω' A w' ∧
      γ * (u * u').map (Int.cast : ℤ → ℤ_[3]) = (w * w').map (Int.cast : ℤ → ℤ_[3]) * γ := by
  obtain ⟨w, hw⟩ := exists_isConjugateHom hA hA h h' kA k hu
  obtain ⟨w', hw'⟩ := exists_isConjugateHom h h' hA hA k kA hu'
  have hδ := isTateMatrix_tate 3 hA kA
  refine ⟨w, w', hw.1, hw'.1, ?_⟩
  rw [map_intCast_mul, map_intCast_mul, ← Matrix.mul_assoc, hw.tate (by norm_num) h h' hδ hγ,
    Matrix.mul_assoc, hw'.tate (by norm_num) hA hA hγ hδ, Matrix.mul_assoc]

theorem IsFactor.conjugate (H : IsFactor A B Ω) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (k : IsConjugate σ Ω Ω') (kA : IsConjugate σ A A)
    (kB : IsConjugate σ B B) : IsFactor A B Ω' := by
  obtain ⟨u, u', v, v', hu, hu', hv, hv', total⟩ := H
  obtain ⟨γ, hγ⟩ := exists_isTateMatrix 3 h h' k
  obtain ⟨w, w', hw, hw', left⟩ := exists_conjugate_comp h h' hA k kA hγ hu hu'
  obtain ⟨x, x', hx, hx', right⟩ := exists_conjugate_comp h h' hB k kB hγ hv hv'
  refine ⟨w, w', x, x', hw, hw', hx, hx', map_injective (Int.cast_injective (α := ℤ_[3]))
    ((isUnit_of_isTateMatrix (by norm_num) h h' hγ).mul_right_cancel ?_)⟩
  dsimp only
  rw [Matrix.map_add _ Int.cast_add, add_mul, ← left, ← right, ← mul_add,
    ← Matrix.map_add _ Int.cast_add, total]
  simp

theorem IsFactor.isVarietyOver (H : IsFactor A B Ω) (h : IsPeriodMatrix Ω) (hA : IsVarietyOver S A)
    (hB : IsVarietyOver S B) : IsVarietyOver S Ω := by
  obtain ⟨G, -, hG, fixed⟩ := exists_superset (G := ∅)
    ((eventually_isConjugate hA).and (eventually_isConjugate hB)) (by simp)
  refine ⟨h, fun β β' => Motives.isAlgebraic_of_countable_conjugates G.countable_toSet
    ((countable_isFactor g A B).image fun Ω' => null Ω' β / null Ω' β') hG fun σ hσ => ?_⟩
  obtain ⟨kA, kB⟩ := fixed σ hσ
  obtain ⟨Ω', h', k⟩ := exists_isConjugate h kA.1
  refine ⟨Ω', H.conjugate h h' hA.1 hB.1 k kA kB, ?_⟩
  obtain ⟨c, hc⟩ := k.2
  have value (β) : σ (null Ω β) = c * null Ω' β := congrFun hc β
  have : c ≠ 0 := fun zero => null_ne_zero h (funext fun β => by simpa [zero] using value β)
  rw [map_div₀, value, value, mul_div_mul_left _ _ this]

theorem isVarietyOver_iff_of_product (P : Product Ω A B) (h : IsPeriodMatrix Ω)
    (hA : IsVarietyOver ∅ A) (hB : IsPeriodMatrix B) : IsVarietyOver S Ω ↔ IsVarietyOver S B :=
  ⟨fun k => IsFactor.isVarietyOver ⟨_, _, 0, 0, P.isHom_snd, P.isHom_inr, isHom_zero, isHom_zero,
      by simp [P.snd_mul_inr]⟩ hB k k,
    IsFactor.isVarietyOver ⟨_, _, _, _, P.isHom_inl, P.isHom_fst, P.isHom_inr, P.isHom_snd, P.total⟩ h
      ⟨hA.1, fun β β' => algebraicOver_mono S.empty_subset (hA.2 β β')⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Package
