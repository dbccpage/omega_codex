import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
set_option autoImplicit false
open Matrix Set
open ArtinGalois.Z
open scoped ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeRhamCocycleStokes

section alg
variable {n : ℕ} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem cons_sub (ψ : E [⋀^Fin (n + 1)]→L[ℝ] V) (a : E) (v : Fin n → E) :
    ψ (Fin.cons a fun i => v i - a) = ψ (Fin.cons a v) := by
  suffices h : ∀ S : Finset (Fin n), ψ (Fin.cons a fun i => if i ∈ S then v i - a else v i) = ψ (Fin.cons a v) by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have e : (Fin.cons a fun i => if i ∈ insert j S then v i - a else v i : Fin (n + 1) → E) =
        Function.update (Fin.cons a fun i => if i ∈ S then v i - a else v i) j.succ (v j - a) := by
      rw [← Fin.cons_update]
      congr 1; funext i
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e, ψ.map_update_sub, ψ.map_eq_zero_of_eq (Function.update _ j.succ a) (i := 0) (j := j.succ)
      (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (Fin.succ_ne_zero j).symm, sub_zero]
    rw [show Function.update (Fin.cons a fun i => if i ∈ S then v i - a else v i : Fin (n + 1) → E) j.succ (v j)
      = Fin.cons a fun i => if i ∈ S then v i - a else v i from Function.update_eq_self_iff.2 (by simp [hj]), ih]

theorem alt_sum (f : E [⋀^Fin n]→L[ℝ] V) (e : Fin (n + 1) → E) :
    ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val • f (e ∘ k.succAbove) = f (fun i => e i.succ - e 0) := by
  let ψ : (E × ℝ) [⋀^Fin (n + 1)]→L[ℝ] V := ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (f.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ)))
  have hψ : ∀ v, ψ v = ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val • ((v k).2 • f fun i => (v (k.succAbove i)).1) :=
    fun v => ContinuousAlternatingMap.alternatizeUncurryFin_apply _ v
  have h := cons_sub ψ (e 0, (1 : ℝ)) (fun i => (e i.succ, (1 : ℝ)))
  rw [hψ, hψ, Fin.sum_univ_succ] at h
  have e1 : ∀ k : Fin (n + 1), (Fin.cons (e 0, (1 : ℝ)) (fun i => (e i.succ, (1 : ℝ))) : Fin (n + 1) → E × ℝ) k
      = (e k, 1) := Fin.cases rfl fun i => rfl
  simp only [e1, one_smul] at h
  simp only [Fin.cons_zero, Fin.cons_succ, Prod.fst_sub, Prod.snd_sub, sub_self, zero_smul, smul_zero,
    Finset.sum_const_zero, add_zero, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_smul] at h
  exact h.symm

end alg

section geo
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {n : ℕ}

theorem hermitianMatrix_smul_add_smul (r s : ℝ) (x y : Fin N → Fin N → ℝ) : hm (r • x + s • y) = r • hm x + s • hm y := by
  ext a b
  simp [hm, Matrix.add_apply]
  ring

theorem cone_convex : Convex ℝ X.cone := by
  intro x hx y hy r s hr hs hrs σ
  rw [show (r • x + s • y) σ = r • x σ + s • y σ from rfl, hermitianMatrix_smul_add_smul]
  rcases hr.eq_or_lt with h | h
  · obtain rfl : s = 1 := by linarith
    simpa [← h] using hy σ
  · exact ((hx σ).smul h).add_posSemidef ((hy σ).posSemidef.smul hs)

theorem pt_mem {y : Fin (n + 1) → X.H} (hy : ∀ i, y i ∈ X.cone) {t : Fin n → ℝ} (ht : t ∈ Setup.simp n) :
    X.pt y t ∈ X.cone := by
  have e : X.pt y t = ∑ i, (Fin.cons (1 - ∑ j, t j) t : Fin (n + 1) → ℝ) i • y i := by
    simp only [Setup.pt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib,
      sub_smul, one_smul, Finset.sum_smul]
    abel
  rw [e]
  refine (cone_convex X).sum_mem (fun i _ => ?_) ?_ fun i _ => hy i
  · induction i using Fin.cases with
    | zero => simpa using ht.2
    | succ j => simpa using ht.1 j
  · simp [Fin.sum_univ_succ]

theorem pt_cont (y : Fin (n + 1) → X.H) : Continuous (X.pt y) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)

theorem pt_insert (y : Fin (n + 2) → X.H) (k : Fin (n + 1)) (τ : ℝ) (s : Fin n → ℝ) :
    X.pt y (k.insertNth τ s) = X.pt (y ∘ k.succ.succAbove) s + τ • (y k.succ - y 0) := by
  simp only [Setup.pt, Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Function.comp_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
  abel

theorem pt_top (y : Fin (n + 2) → X.H) (s : Fin n → ℝ) :
    X.pt y ((0 : Fin (n + 1)).insertNth (1 - ∑ i, s i) s) = X.pt (y ∘ Fin.succ) s := by
  simp only [Setup.pt, Fin.insertNth_zero', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
    smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
  abel

end geo
end ArtinGaloisProofs.DeRhamCocycleStokes
