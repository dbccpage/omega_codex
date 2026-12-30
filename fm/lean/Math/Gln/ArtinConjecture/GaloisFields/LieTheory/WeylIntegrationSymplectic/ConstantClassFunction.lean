import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.HarmonicFunctions
import Gln.ArtinConjecture.GaloisFields.LieTheory.CompactSymplecticTorus.Main
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

def dv (p : Fin (2 * n + 1)) (k : Fin (2 * n + 1)) : ℂ :=
  Complex.I / 2 * ((if k = p then 1 else 0) - (if k.val + p.val = 2 * n + 1 then 1 else 0))

lemma casimirBasis_diag_eq_diagonal (p : Fin (2 * n + 1)) (hp : p.val ≠ 0) : SymplecticCasimirGenerator (p, p, false) = diagonal (dv p) := by
  ext i j
  simp only [SymplecticCasimirGenerator, of_apply, Bool.false_eq_true, if_false, pe, projectionOffZeroEntry_apply, symplecticFormMatrix_apply, diagonal_apply, dv, Fin.ext_iff,
    Fin.lt_def]
  split_ifs <;> first | omega | (simp_all; try ring_nf)

lemma ex_diagonal (v : Fin (2 * n + 1) → ℂ) (t : ℝ) :
    ex (diagonal v) t = diagonal (fun k => Complex.exp (t * v k)) := by
  unfold ex
  rw [← diagonal_smul, Matrix.exp_diagonal]
  congr 1; funext k
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Pi.smul_apply, Complex.real_smul]

lemma list_const {H : grp n False → ℂ} (hc : ∀ (a : SymplecticCasimirIndex n) g (t : ℝ), H (eg (isLie_casimirBasis a) t * g) = H g)
    (L : List (SymplecticCasimirIndex n × ℝ)) (g : grp n False) :
    H ((L.map fun q => eg (isLie_casimirBasis q.1) q.2).prod * g) = H g := by
  induction L with
  | nil => simp
  | cons q L ih => rw [List.map_cons, List.prod_cons, mul_assoc, hc, ih]

lemma list_val (L : List (SymplecticCasimirIndex n × ℝ)) :
    ((L.map fun q => eg (isLie_casimirBasis q.1) q.2).prod).val.val = (L.map fun q => ex (SymplecticCasimirGenerator q.1) q.2).prod := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]; rfl

lemma list_prod_diagonal (l : List (Fin (2 * n + 1) → ℂ)) :
    (l.map diagonal).prod = diagonal (fun k => (l.map fun v => v k).prod) := by
  induction l with
  | nil => simp
  | cons v l ih => rw [List.map_cons, List.prod_cons, ih, diagonal_mul_diagonal]; simp

section diag
variable (d : grp n False) (hd : d.val.val.IsDiag)
include hd

lemma diag_eq : d.val.val = diagonal (fun k => d.val.val k k) := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · rw [hd h, diagonal_apply_ne _ h]

lemma diag_norm (k : Fin (2 * n + 1)) : ‖d.val.val k k‖ = 1 := by
  have hu : star d.val.val * d.val.val = 1 := mem_unitaryGroup_iff'.1 d.val.2
  rw [diag_eq d hd, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal] at hu
  have := congrFun (congrFun hu k) k
  simp only [diagonal_apply_eq, one_apply_eq, Pi.star_apply] at this
  have h2 : ‖d.val.val k k‖ ^ 2 = 1 := by
    have h3 : (starRingEnd ℂ) (d.val.val k k) * d.val.val k k = 1 := this
    rw [Complex.conj_mul'] at h3
    exact_mod_cast h3
  nlinarith [norm_nonneg (d.val.val k k)]

lemma diag_pair (k l : Fin (2 * n + 1)) (hkl : k.val + l.val = 2 * n + 1) : d.val.val k k * d.val.val l l = 1 := by
  have h := compactSymplecticGroup_preserves_form d
  rw [diag_eq d hd] at h
  have := congrFun (congrFun h k) l
  simp only [mul_apply, transpose_apply, diagonal_apply] at this
  rw [Finset.sum_eq_single l] at this
  · rw [Finset.sum_eq_single k] at this
    · simp only [if_true] at this
      have hJ : DegenerateAlternatingMatrix n k l ≠ 0 := by
        rw [symplecticFormMatrix_apply, if_pos hkl]; split_ifs <;> norm_num
      exact mul_right_cancel₀ hJ (show d.val.val k k * d.val.val l l * DegenerateAlternatingMatrix n k l = 1 * DegenerateAlternatingMatrix n k l by
        linear_combination this)
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

end diag

def pj (j : Fin n) : Fin (2 * n + 1) := ⟨j.val + 1, by omega⟩

lemma exp_arg_of_norm {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (Complex.arg z * Complex.I) = z := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at this; exact this

theorem const_on_diag {H : grp n False → ℂ} (hc : ∀ (a : SymplecticCasimirIndex n) g (t : ℝ), H (eg (isLie_casimirBasis a) t * g) = H g)
    (d : grp n False) (hd : d.val.val.IsDiag) : H d = H 1 := by
  set e : Fin (2 * n + 1) → ℂ := fun k => d.val.val k k with he
  set φ : Fin n → ℝ := fun j => Complex.arg (e (pj j)) with hφ
  set L : List (SymplecticCasimirIndex n × ℝ) := List.ofFn fun j => (((pj j, pj j, false) : SymplecticCasimirIndex n), 2 * φ j) with hL
  have key : d = (L.map fun q => eg (isLie_casimirBasis q.1) q.2).prod := by
    apply Subtype.ext; apply Subtype.ext
    show d.val.val = ((L.map fun q => eg (isLie_casimirBasis q.1) q.2).prod).val.val
    rw [list_val, hL, List.map_ofFn]
    have h1 : ∀ j : Fin n, ((fun q : SymplecticCasimirIndex n × ℝ => ex (SymplecticCasimirGenerator q.1) q.2) ∘ fun j => (((pj j, pj j, false) : SymplecticCasimirIndex n), 2 * φ j)) j =
        diagonal (fun k => Complex.exp (Complex.I * φ j * ((if k = pj j then 1 else 0) -
          (if k.val + (pj j).val = 2 * n + 1 then 1 else 0)))) := by
      intro j
      simp only [Function.comp]
      rw [casimirBasis_diag_eq_diagonal _ (by simp [pj]), ex_diagonal]
      congr 1; funext k; congr 1; simp only [dv]; push_cast; ring
    rw [show (List.ofFn ((fun q : SymplecticCasimirIndex n × ℝ => ex (SymplecticCasimirGenerator q.1) q.2) ∘ fun j => (((pj j, pj j, false) : SymplecticCasimirIndex n), 2 * φ j))) =
      (List.ofFn fun j => fun k => Complex.exp (Complex.I * φ j * ((if k = pj j then 1 else 0) -
          (if k.val + (pj j).val = 2 * n + 1 then 1 else 0)))).map diagonal by
      rw [List.map_ofFn]; congr 1; funext j; exact h1 j]
    rw [list_prod_diagonal, diag_eq d hd]
    congr 1; funext k
    rw [List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp]
    rw [← Complex.exp_sum]
    by_cases hk0 : k.val = 0
    · have : k = 0 := Fin.ext hk0
      subst this
      have h0 : ∀ j : Fin n, ((if (0 : Fin (2 * n + 1)) = pj j then (1 : ℂ) else 0) -
          (if (0 : Fin (2 * n + 1)).val + (pj j).val = 2 * n + 1 then 1 else 0)) = 0 := by
        intro j; rw [if_neg, if_neg]; · ring
        · simp [pj]; omega
        · intro h; have := congrArg Fin.val h; simp [pj] at this
      simp only [h0, mul_zero, Finset.sum_const_zero, Complex.exp_zero]
      rw [column_zero_apply]; simp
    · by_cases hkn : k.val ≤ n
      · set j0 : Fin n := ⟨k.val - 1, by omega⟩
        have hs : ∑ j : Fin n, Complex.I * φ j * ((if k = pj j then (1 : ℂ) else 0) -
            (if k.val + (pj j).val = 2 * n + 1 then 1 else 0)) = φ j0 * Complex.I := by
          rw [Finset.sum_eq_single j0]
          · rw [if_pos, if_neg]; · ring
            · simp [pj, j0]; omega
            · ext; simp [pj, j0]; omega
          · intro j _ hj; rw [if_neg, if_neg]; · ring
            · simp [pj]; omega
            · intro h; apply hj; ext; have := congrArg Fin.val h; simp [pj] at this; simp [j0]; omega
          · simp
        rw [hs, hφ]
        have hk : pj j0 = k := by ext; simp [pj, j0]; omega
        simp only [hk]
        exact (exp_arg_of_norm (diag_norm d hd k)).symm
      · set j0 : Fin n := ⟨2 * n - k.val, by omega⟩
        have hs : ∑ j : Fin n, Complex.I * φ j * ((if k = pj j then (1 : ℂ) else 0) -
            (if k.val + (pj j).val = 2 * n + 1 then 1 else 0)) = -(φ j0 * Complex.I) := by
          rw [Finset.sum_eq_single j0]
          · rw [if_neg, if_pos]; · ring
            · simp [pj, j0]; omega
            · intro h; have := congrArg Fin.val h; simp [pj, j0] at this; omega
          · intro j _ hj; rw [if_neg, if_neg]; · ring
            · simp [pj]; intro h; apply hj; ext; simp [j0]; omega
            · intro h; have := congrArg Fin.val h; simp [pj] at this; omega
          · simp
        rw [hs, Complex.exp_neg, hφ]
        simp only
        rw [exp_arg_of_norm (diag_norm d hd _)]
        have hp := diag_pair d hd (pj j0) k (by simp [pj, j0]; omega)
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hp)
  rw [key, ← mul_one ((L.map fun q => eg (isLie_casimirBasis q.1) q.2).prod), list_const hc]

theorem const_of_class {H : grp n False → ℂ} (hc : ∀ (a : SymplecticCasimirIndex n) g (t : ℝ), H (eg (isLie_casimirBasis a) t * g) = H g)
    (hcl : ∀ a g : grp n False, H (a * g * a⁻¹) = H g) (g : grp n False) : H g = H 1 := by
  obtain ⟨a, ha⟩ := ArtinGalois.MeanValueTheory.torusSp_holds n g
  rw [← hcl a g]; exact const_on_diag hc _ ha

end ArtinGaloisProofs.SymplecticWeylMoments
