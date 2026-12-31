import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.Recursion
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShintaniRecursion
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} {N : ℕ}

theorem inv_val_diag {s : GL (Fin N) (Fv k w)} {a : Fin N → Fv k w} (hs : s.val = diagonal a)
    (ha : ∀ i, a i ≠ 0) : (s⁻¹).val = diagonal fun i => (a i)⁻¹ := by
  have h1 : s.val * diagonal (fun i => (a i)⁻¹) = 1 := by
    rw [hs, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (ha i)
  calc (s⁻¹).val = (s⁻¹).val * (s.val * diagonal fun i => (a i)⁻¹) := by rw [h1, Matrix.mul_one]
    _ = diagonal fun i => (a i)⁻¹ := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem conj_apply {s : GL (Fin N) (Fv k w)} {a : Fin N → Fv k w} (hs : s.val = diagonal a)
    (ha : ∀ i, a i ≠ 0) (u : GL (Fin N) (Fv k w)) (i j : Fin N) :
    (s * u * s⁻¹).val i j = a i * u.val i j * (a j)⁻¹ := by
  rw [Units.val_mul, Units.val_mul, inv_val_diag hs ha, hs, mul_diagonal, diagonal_mul]

theorem conj_diag {s : GL (Fin N) (Fv k w)} {a : Fin N → Fv k w} (hs : s.val = diagonal a)
    (ha : ∀ i, a i ≠ 0) (g : GL (Fin N) (Fv k w)) {b : Fin N → Fv k w} (hg : g.val = diagonal b) :
    s * g * s⁻¹ = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [conj_apply hs ha, hg]
  by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq]; field_simp [ha i]
  · rw [diagonal_apply_ne _ hij]; ring

theorem fin_covBy {a b : Fin N} : a ⋖ b ↔ a.val + 1 = b.val := by
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

theorem norm_le_of {ψ : AddChar (Fv k w) Circle} {c c' : Fv k w} (hc0 : c ≠ 0)
    (h1 : ∀ y : Fv k w, ‖y‖ ≤ 1 → ψ (c * y) = 1) (h2 : ∃ y : Fv k w, ‖y‖ ≤ qv w ∧ ψ (c' * y) ≠ 1) :
    ‖c‖ ≤ ‖c'‖ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hy, hne⟩ := h2
  have hr : ‖c' / c‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hc0)]; exact hlt
  have hr' := (SymplecticTransfer.norm_lt_one_iff (v := w) (c' / c)).1 hr
  apply hne
  have e : c' * y = c * (c' / c * y) := by field_simp
  rw [e]
  apply h1
  rw [norm_mul]
  calc ‖c' / c‖ * ‖y‖ ≤ (qv w)⁻¹ * qv w := mul_le_mul hr' hy (norm_nonneg _) (inv_nonneg.2 (residueCard_pos₃ w).le)
    _ = 1 := inv_mul_cancel₀ (residueCard_pos₃ w).ne'

end ArtinGaloisProofs.ShintaniRecursion
