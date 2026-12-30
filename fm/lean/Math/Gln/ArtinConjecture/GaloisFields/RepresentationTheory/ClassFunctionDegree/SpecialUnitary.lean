import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.MonomialMatrix
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionDegree
open ArtinGalois.AW ArtinGalois.BalanceStatements

open Matrix in
theorem mem_grp_true (n : ℕ) (g : OddUnitaryGroup n) (h : g.val.det = 1) : g ∈ grp n True := by
  simp [grp, h]

theorem sign_sq {ι : Type} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem det_monomialMatrix_sign (n : ℕ) (π : Equiv.Perm (Fin (2 * n + 1))) :
    (MonomialMatrix π (fun _ => ((Equiv.Perm.sign π : ℤ) : ℂ))).det = 1 := by
  set c : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)
  have e : MonomialMatrix π (fun _ => c) = (Matrix.diagonal fun _ => c).submatrix π id := by
    ext a b
    simp [MonomialMatrix, Matrix.diagonal_apply]
  rw [e, Matrix.det_permute, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : c * c = 1 := sign_sq π
  calc ((Equiv.Perm.sign π : ℤ) : ℂ) * c ^ (2 * n + 1) = (c * c) ^ (n + 1) := by ring
    _ = 1 := by rw [hc, one_pow]

theorem psum_one {ι : Type} [Fintype ι] (y : ι → ℂ) (m : ℤ) : psum {1} y m = ∑ i, y i ^ m := by
  unfold psum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_coe_sort ({1} : Finset ℤˣ) (fun s : ℤˣ => y i ^ ((s : ℤ) * m)), Finset.sum_singleton]
  simp

theorem mem_traceSpan_of_isClass_specialUnitary (n : ℕ) (htor : ∀ g : grp n True, ∃ a : grp n True, (a * g * a⁻¹).val.val.IsDiag) :
    ∀ j, ∀ f ∈ Deg n True j, IsClass f → f ∈ TrSpan n True j := by
  refine classDeg_gen n True {g | g.val.val.IsDiag} (fun g i => g.val.val i i) {1}
    (Finset.mem_singleton_self 1) (fun a ha b hb => by simp_all) 0 ?_ ?_ ?_ ?_ ?_ htor
  · intro g hg i; exact diag_ne g.val hg i
  · intro a b
    by_cases hab : a = b
    · subst hab
      exact ⟨1, Pi.single a 1, by rw [deg_single]; rfl, fun g _ => by rw [laurentMonomial_single, zpow_one, one_mul]⟩
    · exact ⟨0, 0, by simp [deg], fun g hg => by rw [(hg : g.val.val.IsDiag) hab, zero_mul]⟩
  · intro a b
    by_cases hab : a = b
    · subst hab
      exact ⟨1, Pi.single a (-1), by rw [deg_single]; rfl, fun g hg => by
        rw [laurentMonomial_single, zpow_neg_one, one_mul, starRingEnd_apply]; exact diag_star g.val hg a⟩
    · exact ⟨0, 0, by simp [deg], fun g hg => by rw [(hg : g.val.val.IsDiag) hab, map_zero, zero_mul]⟩
  · intro π ε
    set c : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)
    have hs : ∀ _a : Fin (2 * n + 1), c * star c = 1 := fun _ => by
      have : star c = c := by simp [c]
      rw [this]; exact sign_sq π
    let w : grp n True := ⟨⟨MonomialMatrix π (fun _ => c), monomialMatrix_mem_unitaryGroup π _ hs⟩, mem_grp_true n _ (det_monomialMatrix_sign n π)⟩
    refine ⟨w, fun g hg => ?_⟩
    have hd : g.val.val = Matrix.diagonal (fun a => g.val.val a a) := (hg : g.val.val.IsDiag).diagonal_diag.symm
    have hconj : (w * g * w⁻¹).val.val = Matrix.diagonal (fun a => g.val.val (π a) (π a)) := by
      rw [conj_val, hd]
      show MonomialMatrix π (fun _ => c) * _ * star (MonomialMatrix π (fun _ => c)) = _
      rw [monomialMatrix_conj_diagonal]
      congr 1; funext a
      simp only [Matrix.diagonal_apply_eq]
      calc c * g.val.val (π a) (π a) * star c = (c * star c) * g.val.val (π a) (π a) := by ring
        _ = _ := by rw [hs a, one_mul]
    refine ⟨?_, fun i => ?_⟩
    · show (w * g * w⁻¹).val.val.IsDiag
      rw [hconj]; exact Matrix.isDiag_diagonal _
    · have he : ((ε i : ℤˣ) : ℤ) = 1 := by
        have := Finset.mem_singleton.mp (ε i).2
        rw [this]; rfl
      show (w * g * w⁻¹).val.val i i = _
      rw [hconj, he, zpow_one, Matrix.diagonal_apply_eq]
  · intro g hg m
    rw [trace_zpow_diag n True g hg, psum_one, zero_add]

end ArtinGaloisProofs.ClassFunctionDegree
