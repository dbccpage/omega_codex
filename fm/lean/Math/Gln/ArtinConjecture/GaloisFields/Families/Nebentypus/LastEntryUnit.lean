import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.LocalNorm
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusWeightPart
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

def iN (D : Datum B) : Fin D.N := ⟨D.N - 1, by have := B.h7; simp only [Datum.N]; omega⟩

lemma lowerBlockDet_eq_last_diagonal_entry {w : RamanujanSelberg.Pl D.K} (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    lowerBlockDet D (D.N - 1) g = g.val (iN D) (iN D) := by
  have : Subsingleton {i : Fin D.N // D.N - 1 ≤ i.val} := ⟨fun a b => Subtype.ext (Fin.ext (by
    have := a.1.2; have := b.1.2; have := a.2; have := b.2; omega))⟩
  unfold lowerBlockDet
  rw [Matrix.det_eq_elem_of_subsingleton _ ⟨iN D, le_refl _⟩]
  rfl

lemma entry_mul {w : RamanujanSelberg.Pl D.K} {c : ℕ} {g h : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) c) (hh : h ∈ BlockCongruenceSubgroup D w (D.N - 1) c) :
    Valued.v ((g * h).val (iN D) (iN D) - g.val (iN D) (iN D) * h.val (iN D) (iN D)) ≤
      WithZero.exp (-(c : ℤ)) := by
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (iN D)),
    add_sub_cancel_left]
  apply Valuation.map_sum_le
  intro j hj
  have hj' : j ≠ iN D := Finset.ne_of_mem_erase hj
  have hjl : j.val < D.N - 1 := by
    have := j.2
    have : j.val ≠ D.N - 1 := fun e => hj' (Fin.ext e)
    omega
  rw [Valuation.map_mul]
  by_cases hs : Str D w
  · have h1 := hg.2 (iN D) j (by rw [if_pos hs]; exact ⟨le_refl _, hjl⟩)
    have h2 := hh.1.1 j (iN D)
    calc _ ≤ WithZero.exp (-(c:ℤ)) * 1 := mul_le_mul' h1 h2
      _ = _ := mul_one _
  · have h1 := hh.2 j (iN D) (by rw [if_neg hs]; exact ⟨hjl, le_refl _⟩)
    have h2 := hg.1.1 (iN D) j
    calc _ ≤ 1 * WithZero.exp (-(c:ℤ)) := mul_le_mul' h2 h1
      _ = _ := one_mul _

lemma exp_neg_lt_one {c : ℕ} (hc : 1 ≤ c) : WithZero.exp (-(c : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

lemma val_eq_one_of {K : Type} [Field K] {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (h : v (1 - a * b) < 1) : v a = 1 := by
  have hab : v (a * b) = 1 := by
    have := Valuation.map_one_sub_of_lt v h
    rwa [sub_sub_cancel] at this
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  rw [Valuation.map_mul] at hab
  have : v a * v b < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  exact absurd hab (ne_of_lt this)

lemma entry_val_one {w : RamanujanSelberg.Pl D.K} {c : ℕ} (hc : 1 ≤ c) {g : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) c) (hg' : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) c) :
    Valued.v (g.val (iN D) (iN D)) = 1 := by
  have h := entry_mul hg hg'
  rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at h
  exact val_eq_one_of (hg.1.1 _ _) (hg'.1.1 _ _) (lt_of_le_of_lt h (exp_neg_lt_one hc))

lemma ne_zero_of_v {w : RamanujanSelberg.Pl D.K} {x : w.adicCompletion D.K} (hx : Valued.v x = 1) : x ≠ 0 := by
  rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx

def toUnit {w : RamanujanSelberg.Pl D.K} (x : w.adicCompletion D.K) (hx : Valued.v x = 1) :
    (w.adicCompletionIntegers D.K)ˣ where
  val := ⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hx.le⟩
  inv := ⟨x⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [map_inv₀, hx, inv_one])⟩
  val_inv := Subtype.ext (show x * x⁻¹ = 1 from mul_inv_cancel₀ (ne_zero_of_v hx))
  inv_val := Subtype.ext (show x⁻¹ * x = 1 from inv_mul_cancel₀ (ne_zero_of_v hx))

lemma toUnit_val {w : RamanujanSelberg.Pl D.K} (x : w.adicCompletion D.K) (hx : Valued.v x = 1) :
    (((toUnit x hx : (w.adicCompletionIntegers D.K)ˣ) : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) = x := rfl

end ArtinGaloisProofs.NebentypusWeightPart
