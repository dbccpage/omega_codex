import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.LengthInduction
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Main
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

theorem quot_crys {E k : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [Algebra E A] [Algebra k A] [Algebra E k]
    [IsScalarTower E k A] (hEk : ∀ e : E, ((algebraMap E k e : k) : PadicAlgClosure p) = (e : PadicAlgClosure p)) {m ℓ ℓk : ℕ}
    (b : Basis (Fin ℓ) E A) (bk : Basis (Fin ℓk) k A) (H : Subgroup (Γ p)) (W : Γ p → GL (Fin m) A)
    (σ : LocalGaloisMatrixFunction p (m * ℓ)) (hσ : ∀ g ∈ H, (σ g).val = rl E b (W g).val) (hc : IsCrystallineRep H σ)
    (σk : LocalGaloisMatrixFunction p (m * ℓk)) (hσk : ∀ g ∈ H, (σk g).val = rl k bk (W g).val) : IsCrystallineRep H σk := by
  let Q0 : Matrix (Fin m × Fin ℓk) (Fin m × Fin ℓ) (PadicAlgClosure p) := Matrix.of fun x y =>
    if x.1 = y.1 then ((bk.repr (b y.2) x.2 : k) : PadicAlgClosure p) else 0
  let S0 : Matrix (Fin m × Fin ℓ) (Fin m × Fin ℓk) (PadicAlgClosure p) := Matrix.of fun y x =>
    if y.1 = x.1 then ((b.repr (bk x.2) y.2 : E) : PadicAlgClosure p) else 0
  have key : ∀ (x : A) (c : Fin ℓk), ∑ a, ((b.repr x a : E) : PadicAlgClosure p) * ((bk.repr (b a) c : k) : PadicAlgClosure p) =
      ((bk.repr x c : k) : PadicAlgClosure p) := by
    intro x c
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum, Finsupp.finset_sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : bk.repr ((b.repr x a) • b a) = (b.repr x a) • bk.repr (b a) :=
      LinearMap.map_smul_of_tower bk.repr.toLinearMap _ _
    rw [hs, Finsupp.smul_apply, Algebra.smul_def, IntermediateField.coe_mul, hEk]
  have hQS : Q0 * S0 = 1 := by
    ext ⟨i, c⟩ ⟨i', c'⟩
    simp only [Q0, S0, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases h : i = i'
    · subst h
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply, Prod.mk.injEq, true_and]
      rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
      simp only [if_true]
      have e := key (bk c') c
      simp only [bk.repr_self, Finsupp.single_apply] at e
      rw [Finset.sum_congr rfl (fun a _ => mul_comm _ _), e]
      by_cases hc : c = c'
      · subst hc; simp
      · simp [hc, Ne.symm hc]
    · simp [h, Matrix.one_apply]
  have hQσ : ∀ M : Matrix (Fin m) (Fin m) A, Q0 * (blk b M).map (fun e => (e : PadicAlgClosure p)) =
      (blk bk M).map (fun c => (c : PadicAlgClosure p)) * Q0 := by
    intro M
    ext ⟨i, c⟩ ⟨j, a⟩
    simp only [Q0, blk, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero,
      Matrix.map_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_eq']
    have h1 := key (M i j * b a) c
    simp only [Algebra.leftMulMatrix_eq_repr_mul] at h1 ⊢
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp),
      Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    simp only [if_true]
    rw [Finset.sum_congr rfl (fun a _ => mul_comm _ _), h1]
    have h2 := congrFun (Algebra.leftMulMatrix_mulVec_repr bk (M i j) (b a)) c
    simp only [Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul] at h2
    rw [← h2]
    push_cast
    rfl
  have hrl : ∀ (F : LocalLiftingRing.Cf p) {l : ℕ} [Algebra F A] (bb : Basis (Fin l) F A) (M : Matrix (Fin m) (Fin m) A),
      rl F bb M = reindex finProdFinEquiv finProdFinEquiv ((blk bb M).map (fun e => (e : PadicAlgClosure p))) :=
    fun _ _ _ _ _ => rfl
  refine (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (ρ := σ) (τ := σk) (q := reindex finProdFinEquiv finProdFinEquiv Q0)
    (s := reindex finProdFinEquiv finProdFinEquiv S0) (S := Set.univ) ?_ ?_ ⟨hc, fun _ _ _ => trivial⟩).1
  · simp only [reindex_apply]
    rw [submatrix_mul_equiv, hQS, submatrix_one_equiv]
  · intro g hg
    rw [hσ g hg, hσk g hg, hrl, hrl]
    simp only [reindex_apply]
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hQσ]

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
