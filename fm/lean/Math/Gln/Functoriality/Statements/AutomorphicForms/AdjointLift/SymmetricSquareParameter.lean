import Gln.Functoriality.SmallRank.LFunctions.Asai.WeilDeligneTensorSquare
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLift
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open Matrix Finset
open scoped Kronecker
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareParameter
variable (t : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ))
def outer (a b : Fin 3 → ℂ) : Fin 3 × Fin 3 → ℂ := fun p => a p.1 * b p.2
def elt (k l : Fin 3) : Fin 6 → ℂ := t (Pi.single k 1) (Pi.single l 1)
def phi : (Fin 3 × Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
  ∑ p : Fin 3 × Fin 3, (LinearMap.proj p).smulRight (elt t p.1 p.2)
theorem phi_apply (T : Fin 3 × Fin 3 → ℂ) : phi t T = ∑ p : Fin 3 × Fin 3, T p • elt t p.1 p.2 := by
  simp [phi, LinearMap.sum_apply]
theorem single_eq (a : Fin 3 → ℂ) : a = ∑ k, a k • Pi.single k (1 : ℂ) := by
  ext i; simp [Pi.single_apply]
theorem expand (a b : Fin 3 → ℂ) : t a b = ∑ k, ∑ l, (a k * b l) • elt t k l := by
  conv_lhs => rw [single_eq a, single_eq b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, elt]
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem phi_outer (a b : Fin 3 → ℂ) : phi t (outer a b) = t a b := by
  rw [phi_apply, expand, Fintype.sum_prod_type]; rfl
theorem kron_outer (A B : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3 → ℂ) :
    (A ⊗ₖ B) *ᵥ outer a b = outer (A *ᵥ a) (B *ᵥ b) := by
  ext ⟨i, j⟩
  simp only [outer, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
theorem kroneckerSum_mulVec_outer (N : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3 → ℂ) :
    (N ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ N) *ᵥ outer a b =
      outer (N *ᵥ a) b + outer a (N *ᵥ b) := by
  rw [add_mulVec, kron_outer, kron_outer, one_mulVec, one_mulVec]
theorem single_outer (k l : Fin 3) (x : ℂ) :
    (Pi.single (k, l) x : Fin 3 × Fin 3 → ℂ) = outer (Pi.single k x) (Pi.single l 1) := by
  ext ⟨i, j⟩
  simp only [outer, Pi.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all
theorem phi_int (f : (Fin 3 × Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 × Fin 3 → ℂ)) (B : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ a b, B *ᵥ phi t (outer a b) = phi t (f (outer a b))) (T : Fin 3 × Fin 3 → ℂ) :
    B *ᵥ phi t T = phi t (f T) := by
  have e : B.mulVecLin ∘ₗ phi t = phi t ∘ₗ f := by
    refine LinearMap.pi_ext fun p x => ?_
    obtain ⟨k, l⟩ := p
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [single_outer]
    exact h _ _
  exact LinearMap.congr_fun e T
theorem phi_G (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ a b, B *ᵥ t a b = t (A *ᵥ a) (A *ᵥ b)) (T : Fin 3 × Fin 3 → ℂ) :
    B *ᵥ phi t T = phi t ((A ⊗ₖ A) *ᵥ T) :=
  phi_int t (A ⊗ₖ A).mulVecLin B (fun a b => by
    rw [Matrix.mulVecLin_apply, kron_outer, phi_outer, phi_outer, h]) T
theorem phi_N (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ a b, B *ᵥ t a b = t (A *ᵥ a) b + t a (A *ᵥ b)) (T : Fin 3 × Fin 3 → ℂ) :
    B *ᵥ phi t T = phi t ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ A) *ᵥ T) :=
  phi_int t (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ A).mulVecLin B (fun a b => by
    rw [Matrix.mulVecLin_apply, kroneckerSum_mulVec_outer, map_add, phi_outer, phi_outer, phi_outer, h]) T
def symmetricArrays : Submodule ℂ (Fin 3 × Fin 3 → ℂ) where
  carrier := {T | ∀ k l, T (k, l) = T (l, k)}
  add_mem' ha hb k l := by simp [ha k l, hb k l]
  zero_mem' _ _ := rfl
  smul_mem' c T h k l := by simp [h k l]
open CyclicBaseChange.A.SymmSquareLocalExactness in
theorem symmetricArrays_le_range : symmetricArrays ≤ LinearMap.range SymSquareInclusion.mulVecLin := by
  intro T hT
  refine ⟨fun c => T (pa c, pb c), ?_⟩
  ext ⟨i, j⟩
  simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, SymSquareInclusion, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rcases pa_pb_symIndex i j with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b]; exact hT j i
theorem finrank_symmetricArrays_le : Module.finrank ℂ symmetricArrays ≤ 6 := by
  refine (Submodule.finrank_mono symmetricArrays_le_range).trans ?_
  exact (LinearMap.finrank_range_le _).trans (by simp)
theorem range_P (P : Matrix (Fin 3 × Fin 3) (Fin 6) ℂ) (hP : Function.Injective P.mulVec)
    (hPs : ∀ i j c, P (i, j) c = P (j, i) c) : LinearMap.range P.mulVecLin = symmetricArrays := by
  have le : LinearMap.range P.mulVecLin ≤ symmetricArrays := by
    rintro _ ⟨c, rfl⟩ k l
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, hPs k l]
  refine Submodule.eq_of_le_of_finrank_le le (finrank_symmetricArrays_le.trans ?_)
  rw [LinearMap.finrank_range_of_inj hP]
  simp
theorem key (hsp : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) (hsym : ∀ a b, t a b = t b a)
    (P : Matrix (Fin 3 × Fin 3) (Fin 6) ℂ) (hP : Function.Injective P.mulVec)
    (hPs : ∀ i j c, P (i, j) c = P (j, i) c) : ∃ X : GL (Fin 6) ℂ, ∀ c, X.val *ᵥ c = phi t (P *ᵥ c) := by
  set f := phi t ∘ₗ P.mulVecLin with hf
  have sur : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    have m : (1 / 2 : ℂ) • (outer a b + outer b a) ∈ LinearMap.range P.mulVecLin := by
      rw [range_P P hP hPs]
      intro k l
      simp only [Pi.smul_apply, Pi.add_apply, outer, smul_eq_mul]
      ring
    obtain ⟨c, hc⟩ := m
    refine ⟨c, ?_⟩
    rw [hf, LinearMap.comp_apply, hc, map_smul, map_add, phi_outer, phi_outer, hsym b a, ← two_smul ℂ (t a b),
      smul_smul]
    norm_num
  have inj : Function.Injective f := LinearMap.injective_iff_surjective.2 sur
  have e : ∀ c, LinearMap.toMatrix' f *ᵥ c = f c := fun c => LinearMap.toMatrix'_mulVec f c
  have u : IsUnit (LinearMap.toMatrix' f) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro c d h
    exact inj (by rw [← e, ← e, h])
  exact ⟨u.unit, fun c => e c⟩
theorem mul_eq_mul_of_intertwines {P : Matrix (Fin 3 × Fin 3) (Fin 6) ℂ} {X : GL (Fin 6) ℂ} (hX : ∀ c, X.val *ᵥ c = phi t (P *ᵥ c))
    {B C : Matrix (Fin 6) (Fin 6) ℂ} {F : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hF : ∀ T, B *ᵥ phi t T = phi t (F *ᵥ T)) (hC : F * P = P * C) : B * X.val = X.val * C := by
  refine Matrix.toLin'.injective (LinearMap.ext fun c => ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hX, hF]
  rw [Matrix.mulVec_mulVec, hC, ← Matrix.mulVec_mulVec]
end CompletedLFunctionTheory.SymmetricSquareParameter
end
end
section
open Matrix Polynomial
open scoped Kronecker
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareParameter
theorem aeval_lin {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (p : ℂ[X]) :
    aeval M.mulVecLin p = (aeval M p).mulVecLin :=
  aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toAlgHom M p
theorem aeval_zero {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    aeval M (minpoly ℂ M.mulVecLin) = 0 := by
  have h := minpoly.aeval ℂ M.mulVecLin
  rw [aeval_lin] at h
  exact Matrix.toLin'.injective (by rw [map_zero]; exact h)
theorem aeval_kronecker_one (g : Matrix (Fin 3) (Fin 3) ℂ) (p : ℂ[X]) :
    aeval (g ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) p = aeval g p ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    aeval ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ g) p = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ aeval g p := by
  have pw : ∀ m : ℕ, (g ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) ^ m = (g ^ m) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ g) ^ m = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (g ^ m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih.1, ih.2, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one]; exact ⟨rfl, rfl⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp.1, hp.2, hq.1, hq.2, add_kronecker, kronecker_add, and_self]
  | monomial m a =>
    simp only [aeval_monomial, (pw m).1, (pw m).2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_kronecker, kronecker_smul, and_self]
theorem isSemisimple_kronecker_self (g : Matrix (Fin 3) (Fin 3) ℂ) (h : Module.End.IsSemisimple g.mulVecLin) :
    Module.End.IsSemisimple (g ⊗ₖ g).mulVecLin := by
  have sq := h.minpoly_squarefree
  have h1 : Module.End.IsSemisimple (g ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVecLin := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero sq ?_
    rw [aeval_lin, (aeval_kronecker_one g _).1, aeval_zero, zero_kronecker]; simp
  have h2 : Module.End.IsSemisimple ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ g).mulVecLin := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero sq ?_
    rw [aeval_lin, (aeval_kronecker_one g _).2, aeval_zero, kronecker_zero]; simp
  have e1 : g ⊗ₖ g = (g ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ g) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have e2 : g ⊗ₖ g = ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ g) * (g ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have c : Commute (g ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVecLin ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ g).mulVecLin := by
    show _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← e1, ← e2]
  have := Module.End.IsSemisimple.mul_of_commute c h1 h2
  rwa [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← e1] at this
theorem isSemisimple_of_intertwining_leftInverse {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    {G : Matrix m m ℂ} (P : Matrix m n ℂ) (R : Matrix n m ℂ) (hRP : R * P = 1) (h : P * S = G * P)
    (hG : Module.End.IsSemisimple G.mulVecLin) : Module.End.IsSemisimple S.mulVecLin := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hG.minpoly_squarefree ?_
  have pw : ∀ k : ℕ, P * S ^ k = G ^ k * P := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← pow_succ]
  have e : ∀ p : ℂ[X], P * aeval S p = aeval G p * P := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial k a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_smul,
        Matrix.smul_mul, pw]
  have z : aeval S (minpoly ℂ G.mulVecLin) = 0 := by
    have := e (minpoly ℂ G.mulVecLin)
    rw [aeval_zero, Matrix.zero_mul] at this
    rw [← Matrix.one_mul (aeval S _), ← hRP, Matrix.mul_assoc, this, Matrix.mul_zero]
  rw [aeval_lin, z]; simp
end CompletedLFunctionTheory.SymmetricSquareParameter
end
end
section
open Matrix
open scoped Kronecker
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareParameter
open CyclicBaseChange.A.SymmSquareLocalExactness
def tS : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
  LinearMap.mk₂ ℂ (fun a b c => (a (pa c) * b (pb c) + a (pb c) * b (pa c)) / 2)
    (fun a a' b => by ext c; simp only [Pi.add_apply]; ring)
    (fun r a b => by ext c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun a b b' => by ext c; simp only [Pi.add_apply]; ring)
    (fun r a b => by ext c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
def sy (a b : Fin 3 → ℂ) : Fin 3 × Fin 3 → ℂ := (1 / 2 : ℂ) • (outer a b + outer b a)
theorem symProduct_eq_mulVec_symTensor (a b : Fin 3 → ℂ) : tS a b = R6 *ᵥ sy a b := by
  ext c
  simp only [tS, LinearMap.mk₂_apply, sy, outer, mulVec, dotProduct, R6, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring
theorem symTensor_mem_symmetricArrays (a b : Fin 3 → ℂ) : sy a b ∈ symmetricArrays := fun k l => by
  simp only [sy, outer, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
theorem mulVec_mulVec_eq_of_symmetric {s : Fin 3 × Fin 3 → ℂ} (h : s ∈ symmetricArrays) : SymSquareInclusion *ᵥ (R6 *ᵥ s) = s := by
  obtain ⟨c, hc⟩ := symmetricArrays_le_range h
  rw [← hc]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, R6_mul_symSquareInclusion, Matrix.one_mulVec]
theorem tS_comm₂ (a b : Fin 3 → ℂ) : tS a b = tS b a := by
  ext c; simp only [tS, LinearMap.mk₂_apply]; ring
theorem exists_single_eq_smul_tS (c : Fin 6) : ∃ r : ℂ, Pi.single c 1 = r • tS (Pi.single (pa c) 1) (Pi.single (pb c) 1) := by
  refine ⟨if pa c = pb c then 1 else 2, ?_⟩
  ext d
  fin_cases c <;> fin_cases d <;> simp [tS, pa, pb, Pi.single_apply]
theorem span_tS_eq_top : Submodule.span ℂ {c | ∃ a b, c = tS a b} = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  obtain ⟨r, hr⟩ := exists_single_eq_smul_tS c
  have e : (fun j => if c = j then (1 : ℂ) else 0) = Pi.single c 1 := by
    ext j; simp [Pi.single_apply, eq_comm]
  rw [e, hr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)
end CompletedLFunctionTheory.SymmetricSquareParameter
end
end
section
open Matrix
open scoped Kronecker
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareParameter
open CyclicBaseChange.A.SymmSquareLocalExactness
theorem kronecker_mulVec_symTensor (A : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3 → ℂ) : (A ⊗ₖ A) *ᵥ sy a b = sy (A *ᵥ a) (A *ᵥ b) := by
  simp only [sy, Matrix.mulVec_smul, Matrix.mulVec_add, kron_outer]
theorem kroneckerSum_mulVec_symTensor (N : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3 → ℂ) :
    (N ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ N) *ᵥ sy a b = sy (N *ᵥ a) b + sy a (N *ᵥ b) := by
  simp only [sy, Matrix.mulVec_smul, Matrix.mulVec_add, kroneckerSum_mulVec_outer]
  module
theorem exi {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) (V : LocalCorrespondence.WD x 3) : ∃ U : LocalCorrespondence.WD x 6, CompletedLFunctionResults.IsSymSquareWeilDeligne V U := by
  set W := M.fl V with hW
  have fss : (weilDeligneSymSquare W).IsFrobeniusSemisimple := fun w _ => isSemisimple_of_intertwining_leftInverse SymSquareInclusion R6 R6_mul_symSquareInclusion (sym_G W w).symm (isSemisimple_kronecker_self _ (V.ss (M.θ.symm w)))
  obtain ⟨U, hU⟩ := ((WeilDeligneDictionary.flat x M).2 6).2 (weilDeligneSymSquare W) fss
  have hN : U.N = R6 * (N2 W * SymSquareInclusion) := by
    have e : U.N = (weilDeligneSymSquare W).N := by rw [← hU]; rfl
    rw [e, sym_N, ← Matrix.mul_assoc, R6_mul_symSquareInclusion, Matrix.one_mul]
  have hG : ∀ w, U.ρ w = R6 * (G2 W (M.θ w) * SymSquareInclusion) := fun w => by
    have e : U.ρ w = (weilDeligneSymSquare W).ρ (M.θ w) := by rw [← hU]; simp [LocalCorrespondence.LocalFieldModel.fl]
    rw [e, sym_G, ← Matrix.mul_assoc, R6_mul_symSquareInclusion, Matrix.one_mul]
  have hG2 : ∀ w, G2 W (M.θ w) = V.ρ w ⊗ₖ V.ρ w := fun w => by simp [G2, hW, LocalCorrespondence.LocalFieldModel.fl]
  refine ⟨U, rfl, tS, span_tS_eq_top, fun a b => ⟨tS_comm₂ a b, ?_, fun w => ?_⟩⟩
  · rw [hN, symProduct_eq_mulVec_symTensor, symProduct_eq_mulVec_symTensor, symProduct_eq_mulVec_symTensor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_mulVec_eq_of_symmetric (symTensor_mem_symmetricArrays a b), N2, kroneckerSum_mulVec_symTensor,
      Matrix.mulVec_add]
    rfl
  · rw [hG, symProduct_eq_mulVec_symTensor, symProduct_eq_mulVec_symTensor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_mulVec_eq_of_symmetric (symTensor_mem_symmetricArrays a b), hG2, kronecker_mulVec_symTensor]
end CompletedLFunctionTheory.SymmetricSquareParameter
end
end
section
open Matrix
open scoped Kronecker
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareParameter
theorem uniq {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) (V : LocalCorrespondence.WD x 3) (U : LocalCorrespondence.WD x 6) (ψ : WeilDeligneTheory.Par M.pt)
    (hU : CompletedLFunctionResults.IsSymSquareWeilDeligne V U) (hS : CyclicBaseChange.A.IsSym2F M.pt (M.par V) ψ) : M.par U = ψ := by
  obtain ⟨-, t, hsp, ht⟩ := hU
  obtain ⟨V', U', P, fV', pV', pU', hP, hPs, hG, hN⟩ := hS
  have pf := LocalCoefficients.wlf.par
  obtain ⟨Y, hYN, hYρ⟩ := (pf.inj M.pt 3 V' (M.fl V)).2 fV' (((WeilDeligneDictionary.flat x M).2 3).1 V).1 pV'
  have cN : ∀ a, V.N *ᵥ (Y.val *ᵥ a) = Y.val *ᵥ (V'.N *ᵥ a) := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact congrArg (· *ᵥ a) hYN.symm
  have cG : ∀ w a, V.ρ (M.θ.symm w) *ᵥ (Y.val *ᵥ a) = Y.val *ᵥ (V'.ρ w *ᵥ a) := fun w a => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact congrArg (· *ᵥ a) (hYρ w).symm
  set t' := t.compl₁₂ Y.val.mulVecLin Y.val.mulVecLin with ht'
  have e' : ∀ a b, t' a b = t (Y.val *ᵥ a) (Y.val *ᵥ b) := fun a b => rfl
  have hsp' : Submodule.span ℂ {c | ∃ a b, c = t' a b} = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine Submodule.subset_span ⟨(Y⁻¹).val *ᵥ a, (Y⁻¹).val *ᵥ b, ?_⟩
    rw [e', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.one_mulVec]
  obtain ⟨X, hX⟩ := key t' hsp' (fun a b => by rw [e', e', (ht _ _).1]) P hP hPs
  have iso : U'.Iso (M.fl U) := by
    refine ⟨X, ?_, fun w => ?_⟩
    · refine (mul_eq_mul_of_intertwines t' hX (phi_N t' V'.N U.N fun a b => ?_) hN).symm
      rw [e', e', e', (ht _ _).2.1, cN, cN]
    · refine (mul_eq_mul_of_intertwines t' hX (phi_G t' (V'.ρ w) ((M.fl U).ρ w) fun a b => ?_) (hG w)).symm
      show U.ρ (M.θ.symm w) *ᵥ _ = _
      rw [e', e', (ht _ _).2.2, cG, cG]
  rw [← pU']
  exact ((pf.inj M.pt 6 U' (M.fl U)).1 iso).symm
end CompletedLFunctionTheory.SymmetricSquareParameter
namespace CompletedLFunctionTheory
theorem sqF : SqF := fun _ M V => ⟨SymmetricSquareParameter.exi M V, fun U ψ hU hS => SymmetricSquareParameter.uniq M V U ψ hU hS⟩
end CompletedLFunctionTheory
end
end
