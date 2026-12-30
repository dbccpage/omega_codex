import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.SummandMatrices
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.TriangularCharpoly
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem c3_sol_tri (x : Tay E (PlainUniversalRingEmpty O D n) R) (j : Fin n) (t : x.sol.t j = 0) (g : D.K.G) (i l : Fin (n + 1))
    (hl : l.1 ≤ j.1) (hi : j.1 < i.1) : x.sol.mat g i l = 0 := by
  rw [Sol.mat, toMat_apply]
  have hw : wt x.sol.t i l = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_pos ⟨hl, hi⟩]; exact t)
  rw [hw, zero_mul]

theorem c3_Q_dvd (x : Tay E (PlainUniversalRingEmpty O D n) R) (j : Fin n) (t : x.sol.t j = 0) (g : D.K.G) :
    ∃ P, (x.sol.mat g - 1).charpoly = ((x.comp (subSolutionHom O D n 0 j)).sol.mat g - 1).charpoly * P := by
  have hk : j.1 ≤ n := j.2.le
  obtain ⟨P, hP⟩ := c3_charpoly_tri (e := (sh 0 : Fin (j.1 + 1) → Fin (n + 1))) (c3_sh_val hk) (M := x.sol.mat g - 1)
    fun i l hl hi => by
      rw [Matrix.sub_apply, c3_sol_tri x j t g i l hl hi, Matrix.one_apply_ne (fun e => by rw [e] at hi; omega), sub_zero]
  refine ⟨P, ?_⟩
  rw [hP, c3_comp_sub_mat x hk g]
  congr 2
  ext a b
  simp [Matrix.sub_apply, Matrix.one_apply, (c3_e_inj (c3_sh_val hk)).eq_iff]

theorem c3_mat_tri {A : Type} [CommRing A] (P : RankInduction₂.Sol D.K n A) (j : Fin n) (hj : P.t j = 0) (g : D.K.G) (i l : Fin (n + 1))
    (hl : l.1 ≤ j.1) (hi : j.1 < i.1) : P.mat g i l = 0 := by
  rw [Sol.mat, toMat_apply]
  have hw : wt P.t i l = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_pos ⟨hl, hi⟩]; exact hj)
  rw [hw, zero_mul]

theorem c3_sep_sub (x : Tay E (PlainUniversalRingEmpty O D n) R) (j : Fin n) (t : x.sol.t j = 0) (g : D.K.G)
    (sep : (((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (x.pt a)).toSol.mat g).charpoly.Separable) :
    (((uP O D Empty j).map fun a => algebraMap E.Λ E.pt ((x.pt.comp (subSolutionHom O D n 0 j)) a)).toSol.mat g).charpoly.Separable := by
  have hk : j.1 ≤ n := j.2.le
  set φ : PlainUniversalRingEmpty O D n →+* E.κ := (algebraMap E.Λ E.κ).comp (x.pt : PlainUniversalRingEmpty O D n →+* E.Λ) with hφ
  have e1 : ((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (x.pt a)) = (uP O D Empty n).map φ := rfl
  have hj : ((uP O D Empty n).map φ).t j = 0 := by
    show φ ((uP O D Empty n).t j) = 0
    have h1 := x.res ((uP O D Empty n).t j)
    have h2 : x.f ((uP O D Empty n).t j) = 0 := t
    rw [h2, map_zero] at h1
    exact h1.symm
  have e2 : ((uP O D Empty j).map fun a => algebraMap E.Λ E.pt ((x.pt.comp (subSolutionHom O D n 0 j)) a)) =
      ((uP O D Empty n).sub 0 j).map φ := by
    rw [← universal_map_summand_eq_sub (by omega)]
    show Pl.map ⇑(φ.comp (subSolutionHom O D n 0 j : PlainUniversalRingEmpty O D j →+* PlainUniversalRingEmpty O D n)) (uP O D Empty j) =
      Pl.map ⇑φ (Pl.map ⇑(subSolutionHom O D n 0 j) (uP O D Empty j))
    exact Pl.co_inj.2 fun a => by rw [Pl.co_map, Pl.co_map, Pl.co_map]; rfl
  rw [e1] at sep
  rw [e2, toSol_mat_map, show ((uP O D Empty n).sub 0 j).toSol = (uP O D Empty n).toSol.sub 0 j from rfl, c3_sub_mat _ hk,
    ← Matrix.submatrix_map, ← toSol_mat_map]
  obtain ⟨P, hP⟩ := c3_charpoly_tri (e := (sh 0 : Fin (j.1 + 1) → Fin (n + 1))) (c3_sh_val hk)
    (M := ((uP O D Empty n).map φ).toSol.mat g) fun i l hl hi => c3_mat_tri _ j hj g i l hl hi
  rw [hP] at sep
  exact sep.of_mul_left
end ArtinAllFieldsProofs.KuranishiAtP
