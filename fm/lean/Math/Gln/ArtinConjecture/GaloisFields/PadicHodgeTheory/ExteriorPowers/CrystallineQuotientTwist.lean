import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
open scoped Matrix Kronecker
open DworkFamily.St Matrix
noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistOverAlgebra
variable {p : ℕ} [Fact p.Prime]

def kU {a b : ℕ} (X : GL (Fin a) (PadicAlgClosure p)) (Y : GL (Fin b) (PadicAlgClosure p)) : GL (Fin (a * b)) (PadicAlgClosure p) where
  val := reindex finProdFinEquiv finProdFinEquiv (X.val ⊗ₖ Y.val)
  inv := reindex finProdFinEquiv finProdFinEquiv (X⁻¹.val ⊗ₖ Y⁻¹.val)
  val_inv := by
    simp only [reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one,
      submatrix_one_equiv]
  inv_val := by
    simp only [reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, Units.inv_mul, one_kronecker_one,
      submatrix_one_equiv]

def tp {d : ℕ} (σ : LocalGaloisMatrixFunction p d) : (k : ℕ) → LocalGaloisMatrixFunction p (d ^ k)
  | 0 => 1
  | k + 1 => fun g => kU (tp σ k g) (σ g)

def ff (d : ℕ) : (k : ℕ) → Fin (d ^ k) ≃ (Fin k → Fin d)
  | 0 => { toFun := fun _ => Fin.elim0, invFun := fun _ => ⟨0, by simp⟩,
           left_inv := fun x => Fin.ext (by have := x.2; simp only [pow_zero] at this; simp; omega),
           right_inv := fun f => funext fun j => j.elim0 }
  | k + 1 => finProdFinEquiv.symm.trans ((Equiv.prodCongr (ff d k) (Equiv.refl _)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin d)))

theorem ff_succ_eq_snoc (d k : ℕ) (x : Fin (d ^ k)) (a : Fin d) :
    ff d (k + 1) (finProdFinEquiv (x, a)) = Fin.snoc (α := fun _ => Fin d) (ff d k x) a := by
  change (Fin.snocEquiv fun _ => Fin d) (Equiv.prodComm (Fin k → Fin d) (Fin d) (Equiv.prodCongr (ff d k) (Equiv.refl _)
    (finProdFinEquiv.symm (finProdFinEquiv (x, a))))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem tensorPower_val_apply {d : ℕ} (σ : LocalGaloisMatrixFunction p d) (k : ℕ) (g : Γ p) (x y : Fin (d ^ k)) :
    (tp σ k g).val x y = ∏ j, (σ g).val (ff d k x j) (ff d k y j) := by
  induction k with
  | zero =>
    have : x = y := Fin.ext (by have := x.2; have := y.2; simp only [pow_zero] at *; omega)
    subst this
    simp [tp]
  | succ k ih =>
    obtain ⟨⟨x', a⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨y', c⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [ff_succ_eq_snoc, ff_succ_eq_snoc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← ih]
    simp [tp, kU, reindex_apply]

theorem crystalline_tensorPower {d : ℕ} {H : Subgroup (Γ p)} {σ : LocalGaloisMatrixFunction p d} (h : IsCrystallineRep H σ) : ∀ k, IsCrystallineRep H (tp σ k)
  | 0 => ((PadicHodge.local_admissibility_laws p).triv 1 H h.1.1).1
  | k + 1 => ((PadicHodge.local_admissibility_laws p).tens _ _ H (tp σ k) σ (tp σ (k + 1)) (fun _ _ => rfl)).1 (crystalline_tensorPower h k) h

theorem desc {a b : ℕ} {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p a} (hρ : IsCrystallineRep H ρ)
    (q : Matrix (Fin b) (Fin a) (PadicAlgClosure p)) (s : Matrix (Fin a) (Fin b) (PadicAlgClosure p)) (hs : q * s = 1)
    (Λ : Γ p → Matrix (Fin b) (Fin b) (PadicAlgClosure p)) (hΛ : ∀ g ∈ H, q * (ρ g).val = Λ g * q) (c : ℕ) :
    ∃ τ : LocalGaloisMatrixFunction p b, IsCrystallineRep H τ ∧ ∀ g ∈ H, (τ g).val = ((localCyclotomicCharacter g : PadicAlgClosure p) ^ c) • Λ g := by
  have key : ∀ g ∈ H, q * (ρ g).val * s = Λ g := fun g hg => by
    rw [hΛ g hg, Matrix.mul_assoc, hs, Matrix.mul_one]
  obtain ⟨τ0, -, e0⟩ := PerfectRingCohomology.PhiModuleAlgebra.ex_rep hρ.1 q s hs fun x hx y hy => by
    rw [key x hx, key y hy, ← Matrix.mul_assoc q, hΛ x hx, Matrix.mul_assoc (Λ x), Matrix.mul_assoc (Λ x),
      key y hy]
  have c1 : PerfectRingCohomology.IsCrystallineWithWeights H τ0 Set.univ := PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (q := q) (s := s) hs
    (fun g hg => by rw [e0 g hg, key g hg, hΛ g hg]) ⟨hρ, fun _ _ _ => trivial⟩
  let τ : LocalGaloisMatrixFunction p b := fun g =>
    Units.map (algebraMap (PadicAlgClosure p) (Matrix (Fin b) (Fin b) (PadicAlgClosure p))).toMonoidHom (localCyclotomicCharacter g ^ c) * τ0 g
  have hτ : ∀ g ∈ H, (τ g).val = ((localCyclotomicCharacter g ^ (c : ℤ) : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) • (τ0 g).val := fun g hg => by
    simp only [τ, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, zpow_natCast]
    rw [← Algebra.smul_def]
  refine ⟨τ, ((PadicHodge.local_admissibility_laws p).twist b H τ0 τ c hτ).1 c1.1, fun g hg => ?_⟩
  rw [hτ g hg, e0 g hg, key g hg, zpow_natCast, Units.val_pow_eq_pow_val]

end ArtinGaloisProofs.ExteriorTwistOverAlgebra
