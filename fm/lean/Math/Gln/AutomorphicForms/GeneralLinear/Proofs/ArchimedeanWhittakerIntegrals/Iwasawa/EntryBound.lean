import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaEntryBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

lemma ent_le {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) (a b : Fin n) : ‖o.val a b‖ ≤ 1 := by
  have h : (o.val * o.val.conjTranspose) a a = 1 := by rw [ho]; simp
  rw [Matrix.mul_apply] at h
  have h2 : ∑ c, ‖o.val a c‖ ^ 2 = 1 := by
    have : ((∑ c, ‖o.val a c‖ ^ 2 : ℝ) : 𝕜) = 1 := by
      rw [← h]; push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj]
    exact_mod_cast this
  have h3 : ‖o.val a b‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun c => ‖o.val a c‖ ^ 2) (fun c _ => by positivity) (Finset.mem_univ b)
  nlinarith [norm_nonneg (o.val a b)]

lemma det_bd {𝕜 : Type} [RCLike 𝕜] {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) (h : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ (Fintype.card m).factorial := by
  have := Matrix.det_le (A := A) (abv := NormedField.toAbsoluteValue 𝕜) (x := 1) h
  simp only [one_pow, nsmul_eq_mul, mul_one] at this
  exact this

lemma key {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X y o : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (hy : Uni y) (ho : IsUnitaryGL o) (hX : X = y * dg t * o)
    (j : Fin n) (e : Fin n → Fin n) (he : ∀ a b, j ≤ a → a < b → X.val a (e b) = 0) :
    ∏ l ∈ Finset.univ.filter (j ≤ ·), ‖X.val l (e l)‖ ≤ n.factorial * ∏ l ∈ Finset.univ.filter (j ≤ ·), ‖(t l).val‖ := by
  have hs : ∀ f : Fin n → ℝ, ∏ l ∈ Finset.univ.filter (j ≤ ·), f l = ∏ l : {l : Fin n // j ≤ l}, f l.1 := fun f =>
    Finset.prod_subtype _ (by simp) f
  rw [hs, hs]
  set M : Matrix {l : Fin n // j ≤ l} {l : Fin n // j ≤ l} 𝕜 := fun a b => X.val a.1 (e b.1) with hM
  set B : Matrix {l : Fin n // j ≤ l} {l : Fin n // j ≤ l} 𝕜 := fun a b => y.val a.1 b.1 * (t b.1).val with hB
  set O : Matrix {l : Fin n // j ≤ l} {l : Fin n // j ≤ l} 𝕜 := fun a b => o.val a.1 (e b.1) with hO
  have hyd : ∀ a c, (y * dg t).val a c = y.val a c * (t c).val := by
    intro a c
    simp [dg, Matrix.mul_apply, Matrix.diagonal_apply]
  have hMB : M = B * O := by
    ext a b
    rw [Matrix.mul_apply, hM]
    simp only [hB, hO]
    rw [hX, Units.val_mul, Matrix.mul_apply]
    simp only [hyd]
    rw [← Finset.sum_subtype (Finset.univ.filter (j ≤ ·)) (by simp) (fun c => y.val a.1 c * (t c).val * o.val c (e b.1))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    have hc' : c < j := by simpa using hc
    have hca : c < a.1 := lt_of_lt_of_le hc' a.2
    rw [hy a.1 c (le_of_lt hca), if_neg (ne_of_gt hca)]; simp
  have dM : M.det = ∏ l : {l : Fin n // j ≤ l}, X.val l.1 (e l.1) := by
    rw [Matrix.det_of_lowerTriangular M (fun a b hab => he a.1 b.1 a.2 hab)]
  have dB : B.det = ∏ l : {l : Fin n // j ≤ l}, (t l.1).val := by
    rw [Matrix.det_of_upperTriangular (M := B) (fun a b hab => by
      have hab' : b.1 < a.1 := hab
      have : y.val a.1 b.1 = 0 := by
        rw [hy a.1 b.1 (le_of_lt hab'), if_neg (ne_of_gt hab')]
      simp [hB, this])]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp [hB, hy l.1 l.1 le_rfl]
  have dO : ‖O.det‖ ≤ n.factorial := by
    refine (det_bd O fun a b => ent_le o ho _ _).trans ?_
    have : Fintype.card {l : Fin n // j ≤ l} ≤ n := by
      simpa using Fintype.card_subtype_le (fun l : Fin n => j ≤ l)
    exact_mod_cast Nat.factorial_le this
  rw [← norm_prod, ← norm_prod, ← dM, ← dB, hMB, Matrix.det_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right dO (norm_nonneg _)

theorem main : LowerTriangularMinorBound := by
  intro 𝕜 _ n X y o t hy ho hX hl j
  refine ⟨?_, fun k hk => ?_⟩
  · exact key X y o t hy ho hX j id (fun a b _ hab => hl a b hab)
  · have := key X y o t hy ho hX j (Function.update id j k) (fun a b ha hab => by
      rw [Function.update_of_ne (ne_of_gt (lt_of_le_of_lt ha hab))]; exact hl a b hab)
    refine le_trans (le_of_eq ?_) this
    have hf : Finset.univ.filter (j ≤ ·) = insert j (Finset.univ.filter (j < ·)) := by
      ext l; simp [le_iff_eq_or_lt, eq_comm]
    rw [hf, Finset.prod_insert (by simp)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl' => ?_
      rw [Function.update_of_ne (ne_of_gt (by simpa using hl'))]; rfl

end GeneralLinearForms.Proofs₂.IwasawaEntryBound
