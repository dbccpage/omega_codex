import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.CyclicSpan
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam Matrix

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {c : Fin n → ℕ} {B : ℕ}

def RationalGeneralLinearSet (L : Type) [Field L] [CharZero L] (n : ℕ) : Set (GL (Fin n) L) :=
  {h | ∃ g' : Matrix (Fin n) (Fin n) ℚ, h.val = (Rat.castHom L).mapMatrix g'}

theorem FF_mapMatrix_ratCast (g' : Matrix (Fin n) (Fin n) ℚ) (J : Fin (mm c B) → Fin n) :
    BlockMinorProduct ((Rat.castHom L).mapMatrix g') J = ((BlockMinorProduct g' J : ℚ) : L) := by
  rw [BlockMinorProduct, BlockMinorProduct, ← eq_ratCast (Rat.castHom L), map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [RingHom.map_det]
  rfl

theorem Qr_rat (k : ℕ) (h : GL (Fin n) L) (hh : h ∈ RationalGeneralLinearSet L n) : HasAllRationalCoords (tensorPowerDetRep L n (mm c B) k h (vv c B)) := by
  obtain ⟨g', hg⟩ := hh
  intro J
  refine ⟨(g'.det) ^ (-(k : ℤ)) * BlockMinorProduct g' J, ?_⟩
  rw [coord_tensorPowerDetRep_lowestWeightVector, hg, FF_mapMatrix_ratCast]
  have : ((Rat.castHom L).mapMatrix g').det = ((g'.det : ℚ) : L) := by
    rw [← RingHom.map_det]
    rfl
  rw [this]
  push_cast
  rfl

def BlockMinorProductPoly (J : Fin (mm c B) → Fin n) : MvPolynomial (Fin n × Fin n) L :=
  ∏ β, Matrix.det (Matrix.of fun (p q : BlockColumns c B β) => (MvPolynomial.X (J (ee c B ⟨β, p⟩), q.1) : MvPolynomial (Fin n × Fin n) L))

theorem mvPolynomial_eval_FFP (A : Matrix (Fin n) (Fin n) L) (J : Fin (mm c B) → Fin n) :
    MvPolynomial.eval (fun ij => A ij.1 ij.2) (BlockMinorProductPoly (c := c) (B := B) J) = BlockMinorProduct A J := by
  rw [BlockMinorProductPoly, map_prod, BlockMinorProduct]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [RingHom.map_det]
  congr 1
  funext p q
  simp [BlockMinorMatrix]

def genericDetPolynomial (L : Type) [Field L] (n : ℕ) : MvPolynomial (Fin n × Fin n) L :=
  Matrix.det (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) L))

theorem eval_genericDetPolynomial (A : Matrix (Fin n) (Fin n) L) : MvPolynomial.eval (fun ij => A ij.1 ij.2) (genericDetPolynomial L n) = A.det := by
  rw [genericDetPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp

theorem functional_lowestWeightVector_orbit_eq_eval (k : ℕ) (φ : Module.Dual L (TensorPowerDetModel L n (mm c B))) (h : GL (Fin n) L) :
    φ (tensorPowerDetRep L n (mm c B) k h (vv c B)) = h.val.det ^ (-(k : ℤ)) *
      MvPolynomial.eval (fun ij => h.val ij.1 ij.2) (∑ J, MvPolynomial.C (φ (BB L n (mm c B) J)) * BlockMinorProductPoly (c := c) (B := B) J) := by
  conv_lhs => rw [← sum_co (tensorPowerDetRep L n (mm c B) k h (vv c B))]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, smul_eq_mul, coord_tensorPowerDetRep_lowestWeightVector, map_mul, MvPolynomial.eval_C, mvPolynomial_eval_FFP]
  ring

theorem dense (k : ℕ) (g : GL (Fin n) L) :
    tensorPowerDetRep L n (mm c B) k g (vv c B) ∈ Submodule.span L ((fun h => tensorPowerDetRep L n (mm c B) k h (vv c B)) '' RationalGeneralLinearSet L n) := by
  by_contra hn
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  set Q : MvPolynomial (Fin n × Fin n) L := ∑ J, MvPolynomial.C (φ (BB L n (mm c B) J)) * BlockMinorProductPoly (c := c) (B := B) J
  have hinf : (Set.range fun q : ℚ => (q : L)).Infinite :=
    Set.infinite_range_of_injective (fun a b e => by exact_mod_cast e)
  have hP : Q * genericDetPolynomial L n = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun q : ℚ => (q : L)) (fun _ => hinf) fun x hx => ?_
    rw [map_zero]
    have hx' : ∀ ij, ∃ q : ℚ, (q : L) = x ij := fun ij => hx ij (Set.mem_univ _)
    choose r hr using hx'
    set A : Matrix (Fin n) (Fin n) L := (Rat.castHom L).mapMatrix (Matrix.of fun i j => r (i, j))
    have hxA : x = fun ij => A ij.1 ij.2 := by
      funext ij
      simp [A, hr]
    rw [hxA, map_mul, eval_genericDetPolynomial]
    by_cases hd : A.det = 0
    · rw [hd, mul_zero]
    · set h : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero A hd
      have hmem : φ (tensorPowerDetRep L n (mm c B) k h (vv c B)) = 0 := by
        have : φ (tensorPowerDetRep L n (mm c B) k h (vv c B)) ∈ (Submodule.span L ((fun h => tensorPowerDetRep L n (mm c B) k h (vv c B)) '' RationalGeneralLinearSet L n)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨h, ⟨_, rfl⟩, rfl⟩)
        rw [hφ0] at this
        exact this
      rw [functional_lowestWeightVector_orbit_eq_eval] at hmem
      have hdh : h.val.det ≠ 0 := hd
      have : MvPolynomial.eval (fun ij => h.val ij.1 ij.2) Q = 0 := by
        rcases mul_eq_zero.1 hmem with h1 | h1
        · exact absurd h1 (zpow_ne_zero _ hdh)
        · exact h1
      rw [show (fun ij : Fin n × Fin n => A ij.1 ij.2) = fun ij => h.val ij.1 ij.2 from rfl, this, zero_mul]
  apply hφ
  rw [functional_lowestWeightVector_orbit_eq_eval]
  have := congrArg (MvPolynomial.eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2)) hP
  rw [map_mul, eval_genericDetPolynomial, map_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [h1, mul_zero]
  · exact absurd h1 (g.isUnit.map Matrix.detMonoidHom).ne_zero

end ArtinGaloisProofs.WeylModuleTensorBasis
