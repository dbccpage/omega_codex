import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.AlexanderSpanierSubdivision
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.SubdivisionBoundary
open ArtinGalois.FineTriangulation

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem boundaryChain_eq_linearCombination {k : ℕ} (c : (Fin (k + 2) → V) →₀ ℤ) :
    bdC c = Finsupp.linearCombination ℤ bdS c := by
  rw [Finsupp.linearCombination_apply]; rfl

theorem barycentricSubdivisionChain_eq_linearCombination {k : ℕ} (c : (Fin (k + 1) → V) →₀ ℤ) :
    barycentricSubdivisionChain c = Finsupp.linearCombination ℤ (sdS k) c := by
  rw [Finsupp.linearCombination_apply]; rfl

theorem coneChain_eq_lmapDomain_cons {k : ℕ} (b : V) (c : (Fin (k + 1) → V) →₀ ℤ) :
    coneC b c = Finsupp.lmapDomain ℤ ℤ (fun t => (Fin.cons b t : Fin (k + 2) → V)) c := rfl

theorem boundarySimplex_cons_edge (b : V) (s : Fin 1 → V) :
    bdS (Fin.cons b s : Fin 2 → V) = Finsupp.single s 1 - Finsupp.single (fun _ => b) 1 := by
  have h0 : (Fin.cons b s : Fin 2 → V) ∘ (0 : Fin 2).succAbove = s := by
    ext i; simp
  have h1 : (Fin.cons b s : Fin 2 → V) ∘ (1 : Fin 2).succAbove = fun _ => b := by
    ext i; fin_cases i; simp
  simp [bdS, Fin.sum_univ_two, h1, sub_eq_add_neg]

theorem boundarySimplex_cons_eq_sub_cone {k : ℕ} (b : V) (s : Fin (k + 2) → V) :
    bdS (Fin.cons b s : Fin (k + 3) → V) = Finsupp.single s 1 - coneC b (bdS s) := by
  have h0 : (Fin.cons b s : Fin (k + 3) → V) ∘ (0 : Fin (k + 3)).succAbove = s := by
    ext i; simp
  have h1 : ∀ j : Fin (k + 2), (Fin.cons b s : Fin (k + 3) → V) ∘ j.succ.succAbove
      = Fin.cons b (s ∘ j.succAbove) := by
    intro j; funext i; refine Fin.cases ?_ ?_ i <;> simp
  unfold bdS
  rw [Fin.sum_univ_succ, h0, coneChain_eq_lmapDomain_cons, map_sum]
  simp only [Fin.val_zero, pow_zero, h1, Fin.val_succ, pow_succ, mul_neg, mul_one,
    Finsupp.single_neg, Finset.sum_neg_distrib, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, sub_eq_add_neg]

def eps {k : ℕ} : ((Fin (k + 1) → V) →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

theorem boundaryChain_coneChain_eq_sub_augmentation (b : V) (z : (Fin 1 → V) →₀ ℤ) :
    bdC (coneC b z) = z - eps z • Finsupp.single (fun _ => b) 1 := by
  induction z using Finsupp.induction_linear with
  | zero => simp [boundaryChain_eq_linearCombination, coneChain_eq_lmapDomain_cons]
  | add f g hf hg =>
    simp only [boundaryChain_eq_linearCombination, coneChain_eq_lmapDomain_cons, map_add] at hf hg ⊢
    rw [hf, hg, add_smul]; abel
  | single a m =>
    simp [boundaryChain_eq_linearCombination, coneChain_eq_lmapDomain_cons, eps, Finsupp.mapDomain_single, boundarySimplex_cons_edge, smul_sub]

theorem boundaryChain_coneChain_eq_sub {k : ℕ} (b : V) (z : (Fin (k + 2) → V) →₀ ℤ) :
    bdC (coneC b z) = z - coneC b (bdC z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [boundaryChain_eq_linearCombination, coneChain_eq_lmapDomain_cons]
  | add f g hf hg =>
    simp only [boundaryChain_eq_linearCombination, coneChain_eq_lmapDomain_cons, map_add] at hf hg ⊢
    rw [hf, hg]; abel
  | single a m =>
    simp [boundaryChain_eq_linearCombination, coneChain_eq_lmapDomain_cons, Finsupp.mapDomain_single, boundarySimplex_cons_eq_sub_cone, smul_sub]

theorem augmentation_boundarySimplex (t : Fin 2 → V) : eps (bdS t) = 0 := by
  simp [eps, bdS, Fin.sum_univ_two]

theorem boundaryChain_boundarySimplex : ∀ (k : ℕ) (t : Fin (k + 3) → V), bdC (bdS t) = 0
  | 0, t => by
    rw [← Fin.cons_self_tail t, boundarySimplex_cons_eq_sub_cone]
    have h := boundaryChain_coneChain_eq_sub_augmentation (t 0) (bdS (Fin.tail t))
    rw [augmentation_boundarySimplex] at h
    simp only [boundaryChain_eq_linearCombination, map_sub] at h ⊢
    rw [h]; simp
  | k + 1, t => by
    rw [← Fin.cons_self_tail t, boundarySimplex_cons_eq_sub_cone]
    have h := boundaryChain_coneChain_eq_sub (t 0) (bdS (Fin.tail t))
    rw [boundaryChain_boundarySimplex k] at h
    simp only [boundaryChain_eq_linearCombination, map_sub] at h ⊢
    rw [h]; simp [coneChain_eq_lmapDomain_cons]

theorem subdivisionSimplex_succ {k : ℕ} (t : Fin (k + 2) → V) :
    sdS (k + 1) t = coneC (bary t) (barycentricSubdivisionChain (bdS t)) := by
  rw [sdS]
  congr 1
  simp only [barycentricSubdivisionChain_eq_linearCombination, bdS, map_sum, Finsupp.linearCombination_single]

theorem barycentricSubdivisionChain_zero (c : (Fin 1 → V) →₀ ℤ) : barycentricSubdivisionChain c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [barycentricSubdivisionChain_eq_linearCombination]
  | add f g hf hg =>
    simp only [barycentricSubdivisionChain_eq_linearCombination, map_add] at hf hg ⊢
    rw [hf, hg]
  | single a m => simp [barycentricSubdivisionChain_eq_linearCombination, sdS]

theorem main : ∀ (k : ℕ) (t : Fin (k + 2) → V), bdC (sdS (k + 1) t) = barycentricSubdivisionChain (bdS t)
  | 0, t => by
    rw [subdivisionSimplex_succ, boundaryChain_coneChain_eq_sub_augmentation, barycentricSubdivisionChain_zero, augmentation_boundarySimplex]
    simp
  | k + 1, t => by
    have key : ∀ c : (Fin (k + 2) → V) →₀ ℤ, bdC (barycentricSubdivisionChain c) = barycentricSubdivisionChain (bdC c) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp [boundaryChain_eq_linearCombination, barycentricSubdivisionChain_eq_linearCombination]
      | add f g hf hg =>
        simp only [boundaryChain_eq_linearCombination, barycentricSubdivisionChain_eq_linearCombination, map_add] at hf hg ⊢
        rw [hf, hg]
      | single a m =>
        have h := main k a
        simp only [boundaryChain_eq_linearCombination, barycentricSubdivisionChain_eq_linearCombination] at h ⊢
        simp [h]
    rw [subdivisionSimplex_succ, boundaryChain_coneChain_eq_sub, key, boundaryChain_boundarySimplex]
    simp [coneChain_eq_lmapDomain_cons, barycentricSubdivisionChain_eq_linearCombination]

end ArtinGaloisProofs.SubdivisionBoundary

theorem ArtinGalois.FineTriangulation.sdBd_holds : ArtinGalois.FineTriangulation.SdBd := by
  unfold ArtinGalois.FineTriangulation.SdBd
  intro V _ _ k t
  exact ArtinGaloisProofs.SubdivisionBoundary.main k t
