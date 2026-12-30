import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.TensorBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc
noncomputable section
namespace ArtinGaloisProofs.B3large
variable {p : ℕ} [Fact p.Prime]

section core
variable {E E' : Cf p} {A : Type} [CommRing A] [Algebra E A] [Algebra E' A] [Algebra E E']
  [IsScalarTower E E' A]

def qq {n m m' : ℕ} (b : Module.Basis (Fin m) E A) (b' : Module.Basis (Fin m') E' A) :
    Matrix (Fin (n * m')) (Fin (n * m)) (Ql p) := Matrix.of fun x y =>
  if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 then
    ((b'.repr (b (finProdFinEquiv.symm y).2) (finProdFinEquiv.symm x).2 : E') : Ql p) else 0

def ss {n m m' : ℕ} (b : Module.Basis (Fin m) E A) (b' : Module.Basis (Fin m') E' A) :
    Matrix (Fin (n * m)) (Fin (n * m')) (Ql p) := Matrix.of fun y x =>
  if (finProdFinEquiv.symm y).1 = (finProdFinEquiv.symm x).1 then
    ((b.repr (b' (finProdFinEquiv.symm x).2) (finProdFinEquiv.symm y).2 : E) : Ql p) else 0

variable (hEE : ∀ x : E, ((algebraMap E E' x : E') : Ql p) = (x : Ql p))
include hEE

theorem rep_sum {m m' : ℕ} (b : Module.Basis (Fin m) E A) (b' : Module.Basis (Fin m') E' A) (v : A)
    (a' : Fin m') : ∑ d, ((b'.repr (b d) a' : E') : Ql p) * ((b.repr v d : E) : Ql p) =
      ((b'.repr v a' : E') : Ql p) := by
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum, Finsupp.finsetSum_apply]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← algebraMap_smul E' (b.repr v d) (b d), map_smul, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  rw [hEE, mul_comm]

theorem changeOfBasis_product_eq_one {n m m' : ℕ} (b : Module.Basis (Fin m) E A) (b' : Module.Basis (Fin m') E' A) :
    qq (n := n) b b' * ss (n := n) b b' = (1 : Matrix (Fin (n * m')) (Fin (n * m')) (Ql p)) := by
  ext x x'
  obtain ⟨⟨i, a'⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨i', c'⟩, rfl⟩ := finProdFinEquiv.surjective x'
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [qq, ss, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [if_true]
  by_cases hii : i = i'
  · subst hii
    simp only [if_true]
    rw [rep_sum hEE, Module.Basis.repr_self, Matrix.one_apply]
    by_cases h : a' = c'
    · subst h; simp
    · simp [Finsupp.single_apply, Ne.symm h, h, Prod.ext_iff]
  · simp [hii, Matrix.one_apply, Prod.ext_iff]

theorem rep_mul {m' : ℕ} (b' : Module.Basis (Fin m') E' A) (x v : A) (a' : Fin m') :
    ∑ e, ((Algebra.leftMulMatrix b' x a' e : E') : Ql p) * ((b'.repr v e : E') : Ql p) =
      ((b'.repr (x * v) a' : E') : Ql p) := by
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  simp [Matrix.mulVec, dotProduct]

theorem q_inter {n m m' : ℕ} (b : Module.Basis (Fin m) E A) (b' : Module.Basis (Fin m') E' A)
    (M : Matrix (Fin n) (Fin n) A) (σ : Matrix (Fin (n * m)) (Fin (n * m)) (Ql p))
    (τ' : Matrix (Fin (n * m')) (Fin (n * m')) (Ql p))
    (hσ : ∀ i j a c, σ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b (M i j) a c : E) : Ql p))
    (hτ : ∀ i j a c, τ' (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b' (M i j) a c : E') : Ql p)) :
    qq (n := n) b b' * σ = τ' * qq (n := n) b b' := by
  ext x y
  obtain ⟨⟨i, a'⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [qq, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, zero_mul, mul_ite, mul_zero, hσ, hτ]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp),
    Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp only [if_true]
  rw [rep_mul hEE]
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  exact rep_sum hEE b b' _ a'

theorem crystalline_extend_coefficients {n : ℕ} [FiniteDimensional E' A] {H : Subgroup (DworkFamily.St.Γ p)}
    {ρ : DworkFamily.St.Γ p → GL (Fin n) A} (h : IsCrystallineOverFiniteAlgebra E A H ρ) : IsCrystallineOverFiniteAlgebra E' A H ρ := by
  obtain ⟨m, b, σ, hσ, hform⟩ := h
  let b' := Module.finBasis E' A
  let Φ : Matrix (Fin n) (Fin n) A →* Matrix (Fin (n * Module.finrank E' A))
      (Fin (n * Module.finrank E' A)) (Ql p) :=
    (RingHom.mapMatrix (algebraMap E' (Ql p))).toMonoidHom.comp (ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrixHom₃ b')
  let σ' : DworkFamily.St.LocalGaloisMatrixFunction p (n * Module.finrank E' A) := fun g => Units.map Φ (ρ g)
  have hσ' : ∀ g i j a c, (σ' g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b' ((ρ g).val i j) a c : E') : Ql p) := fun g i j a c => by
    show (algebraMap E' (Ql p)) (ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix b' (ρ g).val _ _) = _
    rw [ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix_apply]; rfl
  refine ⟨_, b', σ', ?_, fun g _ i j a c => hσ' g i j a c⟩
  exact (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (changeOfBasis_product_eq_one hEE b b')
    (fun g hg => q_inter hEE b b' (ρ g).val _ _ (hform g hg) (hσ' g))
    (S := Set.univ) ⟨hσ, fun _ _ _ => trivial⟩).1

end core

theorem crys_up {E E' : Cf p} (hE : E ≤ E') (fd : FiniteDimensional ℚ_[p] E)
    (fd' : FiniteDimensional ℚ_[p] E') {D D' : Type} [CommRing D] [CommRing D'] [Algebra (OE E) D]
    [Algebra (OE E') D'] (φ : D →+* D')
    (hφ : ∀ o : OE E, φ (algebraMap _ D o) = algebraMap (OE E') D' (LocalLiftingRing.inc hE o)) {n : ℕ} {k : Fld}
    {P : Ideal Zb} {ρ : Rep n D} (h : IsCrystallineArtinianQuotients E D k P ρ) : IsCrystallineArtinianQuotients E' D' k P (push φ ρ) := by
  intro A _ _ _ f hf
  letI : Algebra E E' := (IntermediateField.inclusion hE).toRingHom.toAlgebra
  letI : Algebra E A := ((algebraMap E' A).comp (algebraMap E E')).toAlgebra
  haveI : IsScalarTower E E' A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ_[p] E E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite ℚ_[p] E E'
  haveI : FiniteDimensional E A := Module.Finite.trans E' A
  have h1 := h A (f.comp φ) (fun o => by
    rw [RingHom.comp_apply, hφ, hf]; rfl)
  intro j hj
  have e : push f (push φ ρ) = push (f.comp φ) ρ := funext fun g => LocalLiftingRing.push_push _ _ _ g
  rw [e]
  exact crystalline_extend_coefficients (fun _ => rfl) (h1 j hj)
end ArtinGaloisProofs.B3large
