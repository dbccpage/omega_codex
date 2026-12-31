import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.AlexanderSpanierSubdivision
import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionHomotopyBoundary
open Classical ArtinGalois.FineTriangulation Finsupp
variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev lc {α M : Type} [AddCommGroup M] (f : α → M) : (α →₀ ℤ) →ₗ[ℤ] M := linearCombination ℤ f

theorem boundaryChain_eq_lc_boundarySimplex {k : ℕ} (c : (Fin (k + 2) → V) →₀ ℤ) : bdC c = lc bdS c :=
  (linearCombination_apply ℤ c).symm

theorem barycentricSubdivisionChain_eq_lc {k : ℕ} (c : (Fin (k + 1) → V) →₀ ℤ) : barycentricSubdivisionChain c = lc (sdS k) c :=
  (linearCombination_apply ℤ c).symm

theorem coneChain_eq_lmapDomain {k : ℕ} (b : V) (c : (Fin (k + 1) → V) →₀ ℤ) :
    coneC b c = lmapDomain ℤ ℤ (fun t => (Fin.cons b t : Fin (k + 2) → V)) c := rfl

theorem linearCombination_boundarySimplex {k : ℕ} {M : Type} [AddCommGroup M] (f : (Fin (k + 1) → V) → M) (t : Fin (k + 2) → V) :
    lc f (bdS t) = ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • f (t ∘ j.succAbove) := by
  simp [bdS, linearCombination_single]

theorem boundarySimplex_cons {k : ℕ} (b : V) (t : Fin (k + 2) → V) :
    bdS (Fin.cons b t : Fin (k + 3) → V) = single t 1 - coneC b (bdS t) := by
  have h0 : (Fin.cons b t : Fin (k + 3) → V) ∘ (0 : Fin (k + 3)).succAbove = t := by
    funext i; simp
  have hs : ∀ j : Fin (k + 2), (Fin.cons b t : Fin (k + 3) → V) ∘ j.succ.succAbove =
      Fin.cons b (t ∘ j.succAbove) := by
    intro j; funext i; cases i using Fin.cases <;> simp
  rw [bdS, Fin.sum_univ_succ, h0, coneChain_eq_lmapDomain, bdS, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs, lmapDomain_apply, mapDomain_single, ← single_neg, Fin.val_succ, pow_succ]
  simp

theorem boundarySimplex_cons_zero (b : V) (t : Fin 1 → V) :
    bdS (Fin.cons b t : Fin 2 → V) = single t 1 - single (fun _ => b) 1 := by
  have h0 : (Fin.cons b t : Fin 2 → V) ∘ (0 : Fin 2).succAbove = t := by
    funext i; simp
  have h1 : (Fin.cons b t : Fin 2 → V) ∘ (1 : Fin 2).succAbove = fun _ => b := by
    funext i; fin_cases i; simp
  rw [bdS, Fin.sum_univ_two, h0, h1, sub_eq_add_neg, ← single_neg]
  simp

theorem boundaryChain_coneChain {k : ℕ} (b : V) (z : (Fin (k + 2) → V) →₀ ℤ) :
    bdC (coneC b z) = z - coneC b (bdC z) := by
  simp only [boundaryChain_eq_lc_boundarySimplex, coneChain_eq_lmapDomain]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single t m =>
    rw [lmapDomain_apply, mapDomain_single, linearCombination_single, linearCombination_single, boundarySimplex_cons,
      map_smul, smul_sub, coneChain_eq_lmapDomain, smul_single, smul_eq_mul, mul_one]

theorem boundaryChain_coneChain_zero (b : V) (z : (Fin 1 → V) →₀ ℤ) :
    bdC (coneC b z) = z - lc (fun _ => single (fun _ => b) 1) z := by
  simp only [boundaryChain_eq_lc_boundarySimplex, coneChain_eq_lmapDomain]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single t m =>
    rw [lmapDomain_apply, mapDomain_single, linearCombination_single, linearCombination_single, boundarySimplex_cons_zero,
      smul_sub, smul_single, smul_eq_mul, mul_one]

theorem linearCombination_const_boundarySimplex (b : V) (t : Fin 2 → V) :
    lc (fun _ => single (fun _ : Fin 1 => b) (1 : ℤ)) (bdS t) = 0 := by
  rw [linearCombination_boundarySimplex, Fin.sum_univ_two]; simp

theorem bd_bd (k : ℕ) (t : Fin (k + 3) → V) : bdC (bdS t) = 0 := by
  induction k with
  | zero =>
    rw [← Fin.cons_self_tail t, boundarySimplex_cons]
    have h := boundaryChain_coneChain_zero (t 0) (bdS (Fin.tail t))
    rw [linearCombination_const_boundarySimplex, sub_zero, boundaryChain_eq_lc_boundarySimplex] at h
    rw [boundaryChain_eq_lc_boundarySimplex, map_sub, h, linearCombination_single, one_smul, sub_self]
  | succ k ih =>
    rw [← Fin.cons_self_tail t, boundarySimplex_cons]
    have h := boundaryChain_coneChain (t 0) (bdS (Fin.tail t))
    simp only [ih, coneChain_eq_lmapDomain, map_zero, sub_zero, boundaryChain_eq_lc_boundarySimplex] at h
    rw [boundaryChain_eq_lc_boundarySimplex, map_sub, coneChain_eq_lmapDomain, h, linearCombination_single, one_smul, sub_self]

theorem lc_bd_bd {k : ℕ} {M : Type} [AddCommGroup M] (f : (Fin (k + 1) → V) → M) (t : Fin (k + 3) → V) :
    ∑ j : Fin (k + 3), ((-1 : ℤ) ^ j.val) • lc f (bdS (t ∘ j.succAbove)) = 0 := by
  have h := bd_bd k t
  rw [boundaryChain_eq_lc_boundarySimplex, linearCombination_boundarySimplex] at h
  simpa only [map_sum, map_smul, map_zero] using congrArg (lc f) h

theorem sd_bd (k : ℕ) (t : Fin (k + 2) → V) : bdC (sdS (k + 1) t) = barycentricSubdivisionChain (bdS t) := by
  induction k with
  | zero =>
    have e : barycentricSubdivisionChain (bdS t) = bdS t := by
      rw [barycentricSubdivisionChain_eq_lc, linearCombination_boundarySimplex, bdS]; simp [sdS]
    rw [sdS, ← linearCombination_boundarySimplex, ← barycentricSubdivisionChain_eq_lc, e, boundaryChain_coneChain_zero, linearCombination_const_boundarySimplex, sub_zero]
  | succ k ih =>
    rw [sdS, boundaryChain_coneChain, ← linearCombination_boundarySimplex, ← barycentricSubdivisionChain_eq_lc]
    have hz : bdC (barycentricSubdivisionChain (bdS t)) = 0 := by
      rw [barycentricSubdivisionChain_eq_lc, linearCombination_boundarySimplex, boundaryChain_eq_lc_boundarySimplex, map_sum]
      simp only [map_smul, ← boundaryChain_eq_lc_boundarySimplex, ih]
      simp only [barycentricSubdivisionChain_eq_lc]
      exact lc_bd_bd _ t
    rw [hz, coneChain_eq_lmapDomain, map_zero, sub_zero]

theorem ho_bd (k : ℕ) (t : Fin (k + 2) → V) :
    bdC (hoS (k + 1) t) = sdS (k + 1) t - Finsupp.single t 1 -
      ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • hoS k (t ∘ j.succAbove) := by
  have key : bdC (sdS (k + 1) t - Finsupp.single t 1 -
      ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • hoS k (t ∘ j.succAbove)) = 0 := by
    induction k with
    | zero =>
      simp only [hoS, smul_zero, Finset.sum_const_zero, sub_zero]
      rw [boundaryChain_eq_lc_boundarySimplex, map_sub, ← boundaryChain_eq_lc_boundarySimplex, sd_bd, linearCombination_single, one_smul, barycentricSubdivisionChain_eq_lc, linearCombination_boundarySimplex, bdS]
      simp [sdS]
    | succ k ih =>
      have step : ∀ s : Fin (k + 2) → V, bdC (hoS (k + 1) s) =
          sdS (k + 1) s - Finsupp.single s 1 - lc (hoS k) (bdS s) := by
        intro s
        rw [hoS, boundaryChain_coneChain, ih s, coneChain_eq_lmapDomain, map_zero, sub_zero, linearCombination_boundarySimplex]
      rw [boundaryChain_eq_lc_boundarySimplex, map_sub, map_sub, map_sum, ← boundaryChain_eq_lc_boundarySimplex, sd_bd, linearCombination_single, one_smul]
      simp only [map_smul, ← boundaryChain_eq_lc_boundarySimplex, step, smul_sub, Finset.sum_sub_distrib]
      rw [lc_bd_bd, barycentricSubdivisionChain_eq_lc, linearCombination_boundarySimplex, bdS]
      simp
  rw [hoS, boundaryChain_coneChain, key, coneChain_eq_lmapDomain, map_zero, sub_zero]

end ArtinGaloisProofs.SubdivisionHomotopyBoundary

theorem ArtinGalois.FineTriangulation.hoBd_holds : ArtinGalois.FineTriangulation.HoBd := by
  intro V _ _ k t
  exact ArtinGaloisProofs.SubdivisionHomotopyBoundary.ho_bd k t
