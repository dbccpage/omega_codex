import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.TensorBasis
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Criterion

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open scoped Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc
noncomputable section
namespace ArtinGaloisProofs.GermRepresentationCrystalline
variable {p : ℕ} [Fact p.Prime] {E E' : Cf p} {B A : Type} [CommRing B] [Algebra E B] [CommRing A] [Algebra E' A]

def qq {n m m' k : ℕ} (ι : B →+* A) (b : Module.Basis (Fin m) E B) (b' : Module.Basis (Fin m') E' A) (a : Fin k → A) :
    Matrix (Fin (n * m')) (Fin ((n * m) * k)) (Ql p) := Matrix.of fun x y =>
  if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 then
    ((b'.repr (ι (b (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2) * a (finProdFinEquiv.symm y).2)
      (finProdFinEquiv.symm x).2 : E') : Ql p) else 0

def ss {n m m' : ℕ} (b : Module.Basis (Fin m) E B) :
    Matrix (Fin ((n * m) * m')) (Fin (n * m')) (Ql p) := Matrix.of fun y x =>
  if (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 = (finProdFinEquiv.symm x).1 ∧
      (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm x).2 then
    ((b.repr 1 (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 : E) : Ql p) else 0

variable (hle : E ≤ E') (ι : B →+* A) (hι : ∀ x : E, ι (algebraMap E B x) = algebraMap E' A (IntermediateField.inclusion hle x))
include hι

theorem rep_sum {m m' : ℕ} (b : Module.Basis (Fin m) E B) (b' : Module.Basis (Fin m') E' A) (v : B) (w : A) (a' : Fin m') :
    ∑ d, ((b'.repr (ι (b d) * w) a' : E') : Ql p) * ((b.repr v d : E) : Ql p) =
      ((b'.repr (ι v * w) a' : E') : Ql p) := by
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Algebra.smul_def, ι.map_mul, hι, mul_assoc, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  rw [IntermediateField.coe_inclusion, mul_comm]

theorem scalarChangeMatrix_one {n m m' : ℕ} (b : Module.Basis (Fin m) E B) (b' : Module.Basis (Fin m') E' A) :
    qq (n := n) ι b b' b' * ss (n := n) (m' := m') b = 1 := by
  ext x x'
  obtain ⟨⟨i, a'⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨i', l'⟩, rfl⟩ := finProdFinEquiv.surjective x'
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [qq, ss, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i' (fun j _ hj => by simp [hj]) (by simp)]
  rw [Finset.sum_comm, Finset.sum_eq_single l' (fun j _ hj => by simp [hj]) (by simp)]
  by_cases hii : i = i'
  · subst hii
    simp only [and_self, if_true]
    rw [rep_sum hle ι hι, map_one, one_mul, Module.Basis.repr_self, Matrix.one_apply]
    by_cases h : a' = l'
    · subst h; simp
    · simp [Finsupp.single_apply, Ne.symm h, h, Prod.ext_iff]
  · simp [hii, Matrix.one_apply, Prod.ext_iff]

theorem q_inter {n m m' k : ℕ} (b : Module.Basis (Fin m) E B) (b' : Module.Basis (Fin m') E' A) (a : Fin k → A)
    (M : Matrix (Fin n) (Fin n) B) (σ : Matrix (Fin (n * m)) (Fin (n * m)) (Ql p))
    (hσ : ∀ i j a c, σ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b (M i j) a c : E) : Ql p)) :
    qq (n := n) ι b b' a * Matrix.reindex finProdFinEquiv finProdFinEquiv (σ ⊗ₖ (1 : Matrix (Fin k) (Fin k) (Ql p))) =
      (ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix b' (M.map ι)).map (algebraMap E' (Ql p)) * qq (n := n) ι b b' a := by
  ext x y
  obtain ⟨⟨i, a'⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨yy, l⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective yy
  simp only [Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [qq, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.symm_apply_apply, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.map_apply, ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix_apply, hσ]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp),
    Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp only [if_true]
  have e1 : ∀ d : Fin m, ∑ l' : Fin k, ((b'.repr (ι (b d) * a l') a' : E') : Ql p) *
      (((Algebra.leftMulMatrix b (M i j) d c : E) : Ql p) * (1 : Matrix (Fin k) (Fin k) (Ql p)) l' l) =
      ((b'.repr (ι (b d) * a l) a' : E') : Ql p) * ((Algebra.leftMulMatrix b (M i j) d c : E) : Ql p) := fun d => by
    rw [Finset.sum_eq_single l (fun e _ he => by simp [he]) (by simp), Matrix.one_apply_eq, mul_one]
  rw [Finset.sum_congr rfl fun d _ => e1 d]
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  rw [rep_sum hle ι hι, ι.map_mul, mul_assoc]
  simp only [← Algebra.leftMulMatrix_eq_repr_mul]
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  simp [Matrix.mulVec, dotProduct]

theorem crysA_of_conj_map {n : ℕ} [FiniteDimensional E' A] {H : Subgroup (DworkFamily.St.Γ p)} {r : DworkFamily.St.Γ p → GL (Fin n) B}
    {ρ : DworkFamily.St.Γ p → GL (Fin n) A} (P : GL (Fin n) A)
    (hρ : ∀ g ∈ H, (ρ g).val = P.val * (r g).val.map ι * (P⁻¹).val)
    (h : IsCrystallineOverFiniteAlgebra E B H r) : IsCrystallineOverFiniteAlgebra E' A H ρ := by
  obtain ⟨m, b, σ, hσ, hform⟩ := h
  let b' := Module.finBasis E' A
  let Φ : Matrix (Fin n) (Fin n) A →* Matrix (Fin (n * Module.finrank E' A)) (Fin (n * Module.finrank E' A)) (Ql p) :=
    (RingHom.mapMatrix (algebraMap E' (Ql p))).toMonoidHom.comp (ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrixHom₃ b')
  let σ' : DworkFamily.St.LocalGaloisMatrixFunction p (n * Module.finrank E' A) := fun g => Units.map Φ (ρ g)
  have hσ' : ∀ g i j a c, (σ' g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b' ((ρ g).val i j) a c : E') : Ql p) := fun g i j a c => by
    show (algebraMap E' (Ql p)) (ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix b' (ρ g).val _ _) = _
    rw [ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix_apply]; rfl
  choose τ hτ using fun g => show IsUnit (Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((σ g).val ⊗ₖ (1 : Matrix (Fin (Module.finrank E' A)) (Fin (Module.finrank E' A)) (Ql p)))) by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (σ g).isUnit).pow _
  have ct := ((PadicHodge.local_admissibility_laws p).tens (n * m) (Module.finrank E' A) H σ 1 τ fun g _ => hτ g).1 hσ
    ((PadicHodge.local_admissibility_laws p).triv (Module.finrank E' A) H hσ.1.1).1
  refine ⟨_, b', σ', ?_, fun g _ i j a c => hσ' g i j a c⟩
  let Qm : Matrix (Fin (n * Module.finrank E' A)) (Fin ((n * m) * Module.finrank E' A)) (Ql p) := Φ P.val * qq (n := n) ι b b' b'
  let Sm : Matrix (Fin ((n * m) * Module.finrank E' A)) (Fin (n * Module.finrank E' A)) (Ql p) := ss (n := n) (m' := Module.finrank E' A) b * Φ (P⁻¹).val
  have hQS : Qm * Sm = 1 := by
    show Φ P.val * qq (n := n) ι b b' b' * (ss (n := n) (m' := Module.finrank E' A) b * Φ (P⁻¹).val) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (qq ι b b' b'), scalarChangeMatrix_one hle ι hι, Matrix.one_mul, ← map_mul, Units.mul_inv, map_one]
  refine (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (q := Qm) (s := Sm) ?_
    (fun g hg => ?_) (S := Set.univ) ⟨ct, fun _ _ _ => trivial⟩).1
  · exact hQS
  · have e : Φ P.val * ((ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix b' ((r g).val.map ι)).map (algebraMap E' (Ql p))) = Φ (ρ g).val * Φ P.val := by
      rw [← map_mul Φ (ρ g).val, hρ g hg, Matrix.mul_assoc _ _ P.val, Units.inv_mul, Matrix.mul_one, map_mul]; rfl
    show Φ P.val * qq ι b b' b' * (τ g).val = Φ (ρ g).val * (Φ P.val * qq ι b b' b')
    rw [hτ, Matrix.mul_assoc, q_inter hle ι hι b b' b' _ _ (hform g hg), ← Matrix.mul_assoc, e, Matrix.mul_assoc]

end ArtinGaloisProofs.GermRepresentationCrystalline
