import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.DiagonalSigns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeClassDiagonalSigns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem diagonalUnits_mul₃ {R : Type} [CommRing R] (a b : Fin m → Rˣ) : dg (fun i => a i * b i) = dg a * dg b := by
  apply Units.ext
  show (diagonal fun i => ((a i * b i : Rˣ) : R)) = (diagonal fun i => (a i : R)) * diagonal fun i => (b i : R)
  rw [diagonal_mul_diagonal]; simp

theorem uni_conj {R : Type} [CommRing R] (s : Fin m → Rˣ) (y : GL (Fin m) R) (hy : Uni y) : Uni (dg s * y * (dg s)⁻¹) := by
  intro a b hab
  have hv : (dg s * y * (dg s)⁻¹).val a b = (s a : R) * y.val a b * ((s b)⁻¹ : Rˣ) := by
    show ((diagonal fun i => (s i : R)) * y.val * (diagonal fun i => (((s i)⁻¹ : Rˣ) : R))) a b = _
    rw [mul_diagonal, diagonal_mul]
  rw [hv, hy a b hab]
  split_ifs with h
  · subst h; simp
  · simp

theorem simpleRoot_mul {R : Type} [CommRing R] (s t : Fin m → Rˣ) (i : Fin m) : rt (fun j => s j * t j) i = rt s i * rt t i := by
  unfold rt
  split_ifs <;> simp [mul_mul_mul_comm, mul_comm]

theorem rt_eq_one_or_neg_one {R : Type} [CommRing R] (s : Fin m → Rˣ) (hs : ∀ i, s i = 1 ∨ s i = -1) (i : Fin m) : rt s i = 1 ∨ rt s i = -1 := by
  unfold rt
  split_ifs with h
  · rcases hs i with h1 | h1 <;> rcases hs ⟨i.val + 1, h⟩ with h2 | h2 <;> simp [h1, h2]
  · rcases hs i with h1 | h1 <;> simp [h1]

theorem gz_sign_mul (N : ℕ) (M : (Ad k)ˣ) (e a : (Ad k)ˣ) (he : e = 1 ∨ e = -1) : gz N M (e * a).val = gz N M a.val := by
  rcases he with rfl | rfl
  · simp
  · have h1 : ((-1 * a : (Ad k)ˣ)).val = -a.val := by simp
    rw [h1]
    unfold gz IsIntegralAdele₂
    simp only [mul_neg, map_neg, norm_neg]

theorem ln_sign_mul (e a : (Ad k)ˣ) (he : e = 1 ∨ e = -1) : ln (e * a) = ln a := by
  rcases he with rfl | rfl
  · simp
  · have h1 : ((-1 * a : (Ad k)ˣ)).val = -a.val := by simp
    unfold ln
    rw [h1]
    simp only [map_neg, norm_neg]
    congr 2
    exact mixedEmbedding.norm_eq_of_normAtPlace_eq fun w => mixedEmbedding.normAtPlace_neg w _

theorem main : GaugeUnderDiagonalSigns := by
  intro k _ _ m A s c₀ hs ⟨hc, r, hr⟩
  refine ⟨continuous_const.mul (hc.comp (continuous_const.mul continuous_id)), r, fun C N => ?_⟩
  obtain ⟨M, B, hB⟩ := hr C N
  refine ⟨M, ‖c₀‖ * B, fun y t o hy ho => ?_⟩
  have e : dg s * (y * dg t * o) = (dg s * y * (dg s)⁻¹) * dg (fun i => s i * t i) * o := by
    rw [diagonalUnits_mul₃]; group
  rw [norm_mul, e, mul_assoc ‖c₀‖ B]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c₀)
  have := hB _ (fun i => s i * t i) o (uni_conj s y hy) ho
  refine this.trans (le_of_eq ?_)
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [simpleRoot_mul, gz_sign_mul N M _ _ (rt_eq_one_or_neg_one s hs i), ln_sign_mul _ _ (rt_eq_one_or_neg_one s hs i)]

end GeneralLinearForms.Proofs₂.GaugeClassDiagonalSigns
