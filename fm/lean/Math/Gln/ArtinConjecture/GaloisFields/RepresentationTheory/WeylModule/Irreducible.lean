import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.RationalDensity
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam Matrix

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {c : Fin n → ℕ} {B : ℕ}

theorem tensorBasis_mem_tensorPowerLattice {m : ℕ} (J : Fin m → Fin n) :
    BB L n m J ∈ (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m)) := by
  refine Submodule.subset_span ⟨fun j => fb L n m j ((eqv n m).symm J j), fun q r => ?_, ?_, tensorBasis_eq_tprod J⟩
  · show (Pi.basisFun L (Fin n)) (J q) r ∈ (algebraMap ℚ L).range
    rw [Pi.basisFun_apply]
    by_cases h : J q = r
    · subst h
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_apply, Ne.symm h]⟩
  · show (Module.Basis.singleton Unit L) () ∈ (algebraMap ℚ L).range
    exact ⟨1, by simp⟩

theorem Qr_R {m : ℕ} (x : TensorPowerDetModel L n m) (hx : HasAllRationalCoords x) :
    x ∈ Submodule.span ℚ (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m)) := by
  rw [← sum_co x]
  refine Submodule.sum_mem _ fun J _ => ?_
  obtain ⟨q, hq⟩ := hx J
  rw [← hq, show ((q : L)) • BB L n m J = q • BB L n m J by rw [← eq_ratCast (algebraMap ℚ L), algebraMap_smul]]
  exact Submodule.smul_mem _ q (Submodule.subset_span (tensorBasis_mem_tensorPowerLattice J))

theorem lowestWeightCyclicSpan_le_span_inter (k : ℕ) (P : TensorPowerDetModel L n (mm c B) → Prop) (hP : ∀ h ∈ RationalGeneralLinearSet L n, P (tensorPowerDetRep L n (mm c B) k h (vv c B))) :
    WW c B L k ≤ Submodule.span L ((WW c B L k : Set (TensorPowerDetModel L n (mm c B))) ∩ {x | P x}) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  refine Submodule.span_mono ?_ (dense k g)
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨Submodule.subset_span ⟨h, rfl⟩, hP h hh⟩

theorem WW_span_rational_points (k : ℕ) : WW c B L k = Submodule.span L ((WW c B L k : Set (TensorPowerDetModel L n (mm c B))) ∩
    Submodule.span ℚ (TensorPowerLattice L n (mm c B) (algebraMap ℚ L).range : Set (TensorPowerDetModel L n (mm c B)))) :=
  le_antisymm (lowestWeightCyclicSpan_le_span_inter k _ fun h hh => Qr_R _ (Qr_rat k h hh))
    (Submodule.span_le.2 Set.inter_subset_left)

theorem lowestWeightCyclicSpan_irreducible (hc : Monotone c) (k : ℕ) (S' : Submodule L (TensorPowerDetModel L n (mm c B))) (hS' : S' ≤ WW c B L k)
    (hst : ∀ g, ∀ x ∈ S', tensorPowerDetRep L n (mm c B) k g x ∈ S') : S' = ⊥ ∨ S' = WW c B L k :=
  eq_bot_or_eq_lowestWeightCyclicSpan_of_stable hc k (lowestWeightCyclicSpan_le_span_inter k HasAllRationalCoords fun h hh => Qr_rat k h hh) S' hS' hst

end ArtinGaloisProofs.WeylModuleTensorBasis
