import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinSoluble Matrix
variable {A G ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]

theorem row_cramer {d : (ι → G) → A} {r : Unit ⊕ ι → A} {u : G → Unit ⊕ ι → A}
    (hd : ∀ g, d g = (fromRows (.of fun _ : Unit => r) (.of fun i => u (g i))).det)
    (Y : ι → Unit ⊕ ι → A) (hY : ∀ b, r ⬝ᵥ Y b = 0) (a : Unit ⊕ ι → A) (c : ι → G →₀ A) :
    (r ⬝ᵥ a) * (Matrix.of fun i b => C.Gal.val (c i) fun g => u g ⬝ᵥ Y b).det =
      C.Gal.app d c * (Matrix.of fun j k => Sum.elim (fun _ => a j) (fun b => Y b j) k : Matrix (Unit ⊕ ι) (Unit ⊕ ι) A).det := by
  rw [C.Gal.app_det u hd, ← det_mul]
  set L : ι → Unit ⊕ ι → A := fun i => Finsupp.linearCombination A u (c i) with hL
  have e : fromRows (.of fun _ : Unit => r) (.of L) * (Matrix.of fun j k => Sum.elim (fun _ => a j) (fun b => Y b j) k) =
      fromBlocks (.of fun _ _ : Unit => r ⬝ᵥ a) 0 (.of fun i _ => L i ⬝ᵥ a) (.of fun i b => L i ⬝ᵥ Y b) := by
    ext (i | i) (b | b)
    · rfl
    · exact hY b
    · rfl
    · rfl
  rw [e, det_fromBlocks_zero₁₂, det_unique (Matrix.of fun _ _ : Unit => r ⬝ᵥ a)]
  simp only [Matrix.of_apply]
  congr 2
  ext i b
  simp only [hL, Matrix.of_apply, C.Gal.val, Finsupp.linearCombination_apply, Finsupp.sum, sum_dotProduct, smul_dotProduct]

theorem row_cross {d : (Option ι → G) → A} {r : Unit ⊕ Option ι → A} {u : G → Unit ⊕ Option ι → A}
    (hd : ∀ g, d g = (fromRows (.of fun _ : Unit => r) (.of fun i => u (g i))).det)
    (y : Unit ⊕ Option ι → A) (hy : r ⬝ᵥ y = 0) (f : ι → G →₀ A) (hf : ∀ i, C.Gal.val (f i) (fun g => u g ⬝ᵥ y) = 0)
    {g₀ : G} (h0 : u g₀ ⬝ᵥ y ∈ nonZeroDivisors A) (g g' : G) :
    (u g ⬝ᵥ y) * C.Gal.app d (Option.elim' (.single g' 1) f) = (u g' ⬝ᵥ y) * C.Gal.app d (Option.elim' (.single g 1) f) := by
  set v : Unit ⊕ Option ι → A := fun j => (u g ⬝ᵥ y) * u g' j - (u g' ⬝ᵥ y) * u g j with hv
  let N : (Unit ⊕ Option ι → A) → Matrix (Unit ⊕ Option ι) (Unit ⊕ Option ι) A := fun w =>
    fromRows (.of fun _ : Unit => r) (.of fun o => Option.elim' w (fun i => Finsupp.linearCombination A u (f i)) o)
  have happ : ∀ g, C.Gal.app d (Option.elim' (.single g 1) f) = (N (u g)).det := fun g => by
    rw [C.Gal.app_det u hd]; congr 1; ext (i | (_ | i)) j <;> simp [N]
  have hN : ∀ w, N w = (N 0).updateRow (.inr none) w := fun w => by
    ext (i | (_ | i)) j <;> simp [N, updateRow_apply]
  have key : (N v).det = 0 := by
    have h : N v *ᵥ y = 0 := by
      funext k; rcases k with i | (_ | i)
      · exact hy
      · show v ⬝ᵥ y = 0
        rw [show v = (u g ⬝ᵥ y) • u g' - (u g' ⬝ᵥ y) • u g from rfl, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      · show Finsupp.linearCombination A u (f i) ⬝ᵥ y = 0
        rw [← hf i]
        simp only [C.Gal.val, Finsupp.linearCombination_apply, Finsupp.sum, sum_dotProduct, smul_dotProduct]
    have h2 := congrArg (fun x => u g₀ ⬝ᵥ ((N v).adjugate *ᵥ x)) h
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero, dotProduct_zero, dotProduct_smul, smul_eq_mul] at h2
    exact (mem_nonZeroDivisors_iff.1 h0).2 _ h2
  rw [hN, show v = (u g ⬝ᵥ y) • u g' + -(u g' ⬝ᵥ y) • u g from funext fun j => by simp [hv, sub_eq_add_neg],
    det_updateRow_add, det_updateRow_smul, det_updateRow_smul, ← hN, ← hN, ← happ, ← happ] at key
  linear_combination key

end ArtinAllFieldsProofs.RankOneLaplace
