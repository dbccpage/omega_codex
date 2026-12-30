import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.ActionOnForms02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.SemilinearMatrix02


namespace AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def sc_Law {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (e : ArithSemidirectProduct₂AtEveryPrime A) (N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) : Prop :=
  ∀ v ∈ M.V, ∀ i, form (z.c i) (M.ab (cjAtEveryPrime e v)) = chi p (glAtEveryPrime e) * ∑ j, N i j * glAtEveryPrime e • form (z.c j) (M.ab v)

theorem sc_law_row {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {e : ArithSemidirectProduct₂AtEveryPrime A} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (i : Fin (M.d + 1)) (r : Fin (M.d + 1) → ℂ_[p])
    (hr : ∀ v ∈ M.V, form (z.c i) (M.ab (cjAtEveryPrime e v)) = chi p (glAtEveryPrime e) * ∑ j, r j * glAtEveryPrime e • form (z.c j) (M.ab v)) :
    N i = r :=
  eq_of_sum_smul_form_ab_eq_atEveryPrime z (glAtEveryPrime e) (N i) r fun v hv => mul_left_cancel₀ (chi_absGalois_ne_zero _) ((h v hv i).symm.trans (hr v hv))

theorem sc_law_mul {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {e e' : ArithSemidirectProduct₂AtEveryPrime A} {N N' N'' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (h' : sc_Law z e' N') (h'' : sc_Law z (e * e') N'') (hk : ∀ v ∈ M.V, cjAtEveryPrime e' v ∈ M.V) :
    N'' = N * N'.map (glAtEveryPrime e • ·) := by
  funext i
  refine sc_law_row h'' i _ fun v hv => ?_
  rw [cj_mul_apply₃_atEveryPrime, h _ (hk v hv) i, gl_mul_semidirect_atEveryPrime, chi_mul_absGalois]
  simp only [h' v hv, padicAbsGalois_smul_mul₂, absGalois_smul_chi₂, padicAbsGalois_smul_sum, Matrix.mul_apply, Matrix.map_apply, padicAbsGalois_mul_smul₂,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem sc_law_one {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {e : ArithSemidirectProduct₂AtEveryPrime A} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (hl : e.left ∈ M.V) (hr : ∀ v ∈ M.V, A.ρ1 e.right v ∈ M.V ∧
      ∀ j, form (z.c j) (M.ab (A.ρ1 e.right v)) = chi p (glAtEveryPrime e) * glAtEveryPrime e • form (z.c j) (M.ab v)) : N = 1 := by
  funext i
  refine sc_law_row h i _ fun v hv => ?_
  simp only [cjAtEveryPrime]
  rw [mod_ab_conj_of_mem_atEveryPrime M hl (hr v hv).1, (hr v hv).2 i]
  simp [Matrix.one_apply]

theorem sc_law_conj {M : ModAtEveryPrime X} {z z' : PtAtEveryPrime M} {e : ArithSemidirectProduct₂AtEveryPrime A} {N N' P : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (hc : ∀ i, z'.c i = ∑ j, P i j • z.c j) (hP : P * N = N' * P.map (glAtEveryPrime e • ·)) :
    sc_Law z' e N' := by
  intro v hv i
  have h1 := congrFun (congrArg (fun Q => Q *ᵥ fun j => glAtEveryPrime e • form (z.c j) (M.ab v)) hP) i
  simp only [← Matrix.mulVec_mulVec] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
  simp only [hc, form_sum_smul₅, h v hv, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂]
  rw [← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem semilinearMatrix_rows_iota {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {e : ArithSemidirectProduct₂AtEveryPrime A}
    {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]} {N' : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (h' : sc_Law z' e N') (hk : ∀ v ∈ M'.V, cjAtEveryPrime e v ∈ M'.V) (a : Fin (M.d + 1)) :
    (∀ a', N' (s.ι a) (s.ι a') = N a a') ∧ ∀ j, j ∉ Set.range s.ι → N' (s.ι a) j = 0 := by
  have h1 : N' (s.ι a) = Function.extend s.ι (N a) 0 := sc_law_row h' _ _ fun v hv => by
    rw [sc_sum_emb]
    simp only [s.hc, ← s.hπ v hv, ← s.hπ _ (hk v hv)]
    exact h v ((s.hV v).1 hv).1 a
  rw [h1]
  exact ⟨fun a' => s.ι.injective.extend_apply _ _ _, fun j hj => Function.extend_apply' _ _ _ hj⟩

theorem sc_law_ex (hI : InAtEveryPrime p) {b : sc_B0 A} (L : sc_St b) {M' : ModAtEveryPrime X} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime L.z z')
    (hM' : M'.IsFull) (e : b.E0) : ∃ N, sc_Law z' (e : ArithSemidirectProduct₂AtEveryPrime A) N := by
  obtain ⟨y, hσ, hy⟩ := sc_sym hI hM' (sc_keep' hI L s.hV e.2)
  obtain ⟨N, hN⟩ := exists_semilinear_matrix_on_forms₇ hI z' y
  exact ⟨N, fun v hv i => by rw [← hy v hv, ← hσ]; exact hN v hv i⟩

end

end AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
