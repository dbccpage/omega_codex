import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.LevelEvaluation
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

section lin
variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem fun_mul {a b : Type} [Fintype b] (π : K →ₗ[L] L) (A : Matrix a b L) (x : b → K) :
    (fun r => π ((A.map (algebraMap L K) *ᵥ x) r)) = A *ᵥ fun r => π (x r) := by
  funext r
  simp [Matrix.mulVec, dotProduct, ← Algebra.smul_def]

theorem descend {a b c : Type} [Fintype a] [Fintype b] [DecidableEq b] [Fintype c] {ι : Type}
    (D0 : Matrix b a L) (D1 : Matrix c b L) (N : ι → Matrix b b L) (M : Matrix b b L) (s : L)
    (h : ∀ y : b → L, D1 *ᵥ y = 0 → (∀ t, ∃ k : ℕ, ∃ w, N t ^ k *ᵥ y = D0 *ᵥ w) → ∃ v, M *ᵥ y - s • y = D0 *ᵥ v)
    (x : b → K) (hx : D1.map (algebraMap L K) *ᵥ x = 0)
    (hN : ∀ t, ∃ k : ℕ, ∃ w, (N t).map (algebraMap L K) ^ k *ᵥ x = D0.map (algebraMap L K) *ᵥ w) :
    ∃ v, M.map (algebraMap L K) *ᵥ x - algebraMap L K s • x = D0.map (algebraMap L K) *ᵥ v := by
  let β := Module.Free.chooseBasis L K
  let π : _ → K →ₗ[L] L := fun j => β.coord j
  have hj : ∀ j, ∃ v, M *ᵥ (fun r => π j (x r)) - s • (fun r => π j (x r)) = D0 *ᵥ v := by
    intro j
    refine h _ ?_ fun t => ?_
    · rw [← fun_mul (π j) D1 x, hx]; funext r; simp
    · obtain ⟨k, w, hw⟩ := hN t
      refine ⟨k, fun r => π j (w r), ?_⟩
      rw [← fun_mul (π j) D0 w, ← hw, ← fun_mul (π j) (N t ^ k) x]
      rw [show ((N t).map (algebraMap L K)) ^ k = (N t ^ k).map (algebraMap L K) from (Matrix.map_pow (N t) (algebraMap L K) k).symm]
  choose v hv using hj
  let z := M.map (algebraMap L K) *ᵥ x - algebraMap L K s • x
  let S := Finset.univ.biUnion fun r : b => (β.repr (z r)).support
  refine ⟨fun r => ∑ j ∈ S, algebraMap L K (v j r) * β j, ?_⟩
  funext r
  have h1 : ∀ j, β.repr (z r) j = (D0 *ᵥ v j) r := fun j => by
    have e1 := congrFun (fun_mul (π j) M x) r
    rw [← hv j]
    simp only [z, π, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply] at e1 ⊢
    rw [map_sub, Finsupp.sub_apply, e1, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h2 : z r = ∑ j ∈ S, β.repr (z r) j • β j := by
    conv_lhs => rw [← β.linearCombination_repr (z r), Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_subset (fun j hj => Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, hj⟩) fun j _ hj => ?_
    rw [Finsupp.notMem_support_iff.1 hj, zero_smul]
  show z r = _
  rw [h2]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1, Algebra.smul_def, Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring

theorem sub_mv {a b a' b' : Type} [Fintype b] [Fintype b'] (M : Matrix a b L) (e : a' ≃ a) (f : b' ≃ b) (x : b → L) :
    M.submatrix e f *ᵥ (x ∘ f) = (M *ᵥ x) ∘ e := by
  rw [Matrix.submatrix_mulVec_equiv]
  congr 1
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

theorem sub_pow {b b' : Type} [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b'] (M : Matrix b b L) (f : b' ≃ b) :
    ∀ k : ℕ, M.submatrix f f ^ k = (M ^ k).submatrix f f
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, sub_pow M f k, Matrix.submatrix_mul_equiv]

end lin

variable {B : Base} {D : Datum B} (c : Coef B) [CanP] {H : Type}

def fS {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : LevelWeightDiamondAlgebra D c n →+* Ql B.p := f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))

theorem hyp_scalar (C : Cx D c H) {n m : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (A : ∀ k, Matrix (Fin (C.rk k (m + 1))) (Fin (C.rk k (m + 1))) (LevelWeightDiamondAlgebra D c k)) (s : Ql B.p)
    (h : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) (m + 1),
      matrixFamilyAtPoint (f.comp (prT D c n)) A *ᵥ x - s • x ∈ C.Bc (f.comp (prT D c n)) (m + 1))
    (y : Fin (C.rk n (m + 1)) → Ql B.p) (hy : (C.d n (m + 1)).map (fS c f) *ᵥ y = 0)
    (hN : ∀ t, ∃ k : ℕ, ∃ w, ((C.opT n t (m + 1)).map (fS c f) - f t • 1) ^ k *ᵥ y = (C.d n m).map (fS c f) *ᵥ w) :
    ∃ v, (A n).map (fS c f) *ᵥ y - s • y = (C.d n m).map (fS c f) *ᵥ v := by
  let e : ∀ i, Fin (rankAtPoint (f.comp (prT D c n)) fun k => C.rk k i) ≃ Fin (C.rk n i) := fun i =>
    finCongr (ArtinGaloisProofs.F8E_7a.rankAtPoint_comp_levelProj_padic f fun k => C.rk k i)
  have hd : ∀ i, matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.d k i) = ((C.d n i).map (fS c f)).submatrix (e (i + 1)) (e i) :=
    fun i => ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic f fun k => C.d k i
  have hA : ∀ M : ∀ k, Matrix (Fin (C.rk k (m + 1))) (Fin (C.rk k (m + 1))) (LevelWeightDiamondAlgebra D c k),
      matrixFamilyAtPoint (f.comp (prT D c n)) M = ((M n).map (fS c f)).submatrix (e (m + 1)) (e (m + 1)) :=
    fun M => ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic f M
  have hx : y ∘ e (m + 1) ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) (m + 1) := by
    refine ⟨?_, fun t => ?_⟩
    · show matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.d k (m + 1)) *ᵥ (y ∘ e (m + 1)) = 0
      rw [hd, sub_mv, hy]; rfl
    · obtain ⟨k, w, hw⟩ := hN (t.at n)
      refine ⟨k, w ∘ e m, ?_⟩
      show matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.d k m) *ᵥ (w ∘ e m) = _
      rw [hd, sub_mv, ← hw, hA]
      have : (f.comp (prT D c n)) t = f (t.at n) := rfl
      rw [this, ← sub_mv (((C.opT n (t.at n) (m + 1)).map (fS c f) - f (t.at n) • 1) ^ k) (e (m + 1)) (e (m + 1)) y, ← sub_pow]
      congr 2
      ext a b
      simp [Matrix.one_apply, (e (m + 1)).injective.eq_iff]
  obtain ⟨w, hw⟩ := h _ hx
  refine ⟨w ∘ (e m).symm, ?_⟩
  have h2 : matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.d k m) *ᵥ w =
      matrixFamilyAtPoint (f.comp (prT D c n)) A *ᵥ (y ∘ e (m + 1)) - s • (y ∘ e (m + 1)) := hw
  rw [hd, hA, sub_mv, Matrix.submatrix_mulVec_equiv] at h2
  funext r
  have := congrFun h2 ((e (m + 1)).symm r)
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, Equiv.apply_symm_apply] at this
  exact this.symm

theorem acts (hS : WeightRingProperties) (C : Cx D c H) {n m : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hn : χ.Lev n)
    (A : ∀ k, Matrix (Fin (C.rk k (m + 1))) (Fin (C.rk k (m + 1))) (LevelWeightDiamondAlgebra D c k)) (s : Ql B.p)
    (h : ∀ f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ φ f → ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) (m + 1),
      matrixFamilyAtPoint (f.comp (prT D c n)) A *ᵥ x - s • x ∈ C.Bc (f.comp (prT D c n)) (m + 1)) :
    ActsBy C.loci m n ((A n).map (toBreveLevelRing D c n)) χ φ (algebraMap (Ql B.p) ℂ_[B.p] s) := by
  intro e f he hf x hx hN
  have hm : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c n)),
      (M.map (toBreveLevelRing D c n)).map e = (M.map (fS c f)).map (algebraMap (Ql B.p) ℂ_[B.p]) := fun M => by
    ext i j
    exact eval_toCompletedUnramified_of_form c hS hn he hf _
  change Fin (C.rk n (m + 1)) → ℂ_[B.p] at x
  suffices h0 : ∃ y : Fin (C.rk n m) → ℂ_[B.p], (((A n).map (toBreveLevelRing D c n)).map e *ᵥ x : Fin (C.rk n (m + 1)) → ℂ_[B.p]) -
      (algebraMap (Ql B.p) ℂ_[B.p] s • x : Fin (C.rk n (m + 1)) → ℂ_[B.p]) = ((C.d n m).map (toBreveLevelRing D c n)).map e *ᵥ y from h0
  rw [hm, hm]
  refine descend ((C.d n m).map (fS c f)) ((C.d n (m + 1)).map (fS c f))
    (fun t => (C.opT n t (m + 1)).map (fS c f) - f t • 1) _ s (hyp_scalar c C f A s (h f hf)) x ?_ fun t => ?_
  · rw [← hm]; exact hx
  · obtain ⟨k, w, hw⟩ := hN t
    refine ⟨k, w, ?_⟩
    rw [← hm]
    refine Eq.trans ?_ hw
    congr 2
    rw [Matrix.map_sub _ (map_sub _), ← hm]
    congr 1
    ext i j
    show algebraMap (Ql B.p) ℂ_[B.p] (f t * (1 : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Ql B.p)) i j) =
      algebraMap (Ql B.p) ℂ_[B.p] (f t) * (1 : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) ℂ_[B.p]) i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end ArtinGaloisProofs.F8_blocks
