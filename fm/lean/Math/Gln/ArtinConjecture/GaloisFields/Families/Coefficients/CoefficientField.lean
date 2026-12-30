import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Continuity
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical IntermediateField
noncomputable section
namespace ArtinGaloisProofs.DescendedFormCoefficients
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem mem_Oof {B : Base} {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} {x : Ql B.p} :
    x ∈ Oof B Ep ↔ x ∈ Ep ∧ ‖x‖ ≤ 1 := by
  simp [Oof, Subring.mem_inf, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  try rfl

theorem fld_char {p : ℕ} [Fact p.Prime] {H : Subgroup AbsGaloisRat} (hH : IsOpen (H : Set AbsGaloisRat)) {f : AbsGaloisRat → Ql p}
    (hm : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (hc : ContinuousOn f H) :
    ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, f g ∈ E := by
  let j : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  have hc' : Continuous fun g : H => f g := hc.domRestrict
  obtain ⟨y, h0, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : Qb => {g : H | f g ∈ ℚ_[p]⟮j y⟯}) (fun y => by
      have hcl : IsClosed (ℚ_[p]⟮j y⟯ : Set (Ql p)) :=
        @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ ℚ_[p]⟮j y⟯.toSubalgebra.toSubmodule
          (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
      exact hcl.preimage hc') (Set.eq_univ_of_forall fun g => by
      obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun _ : Unit => f g
      obtain ⟨y, rfl⟩ := LarsenPink.cofinal j E
      exact Set.mem_iUnion.2 ⟨y, hE ()⟩)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : H => (fun g => x⁻¹ * g) ⁻¹' interior _)
    (fun x => isOpen_interior.preimage (by fun_prop))
    (fun g _ => Set.mem_iUnion.2 ⟨g * h0⁻¹, by simpa using hy⟩)
  obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun x : T => f x
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (j y))
  refine ⟨E ⊔ ℚ_[p]⟮j y⟯, inferInstance, fun g hg => ?_⟩
  obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
  have h2 := interior_subset h1
  have e : f g = f x * f (x⁻¹ * ⟨g, hg⟩ : H) := by
    rw [← hm _ x.2 _ (Subtype.prop _)]; simp
  rw [e]
  exact mul_mem ((le_sup_left : E ≤ _) (hE ⟨x, hx⟩)) ((le_sup_right : _ ≤ E ⊔ _) h2)

theorem fld_conj {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] :
    ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ (σ : K →+* Ql p) x, σ x ∈ E := by
  let b := Module.finBasis ℚ K
  obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : (K →+* Ql p) × Fin (Module.finrank ℚ K) => c.1 (b c.2)
  refine ⟨E, fd, fun σ x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem E _) (hE (σ, i))

variable {B : Base} {D : Datum B} (A : F0 D)

theorem norm_psi {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) : ‖(A.ψ g).val 0 0‖ = 1 := by
  rw [show (A.ψ g).val 0 0 = 1 + ((A.ψ g).val 0 0 - 1) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (A.prop g hg).ne'), norm_one,
    max_eq_left (A.prop g hg).le]

theorem exists_coef : ∃ c : Coef B, A.ValIn c ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep := by
  have hm : Continuous fun X : Matrix (Fin 1) (Fin 1) (Ql B.p) => X 0 0 :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  obtain ⟨E1, fd1, h1⟩ := fld_char (ArtinGaloisProofs.DescentLocalParameters.open_H A) (f := fun g => (A.ψ g).val 0 0)
    (fun a ha b hb => by
      show (A.ψ (a * b)).val 0 0 = _
      rw [A.rep.1 a ha b hb, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one])
    (hm.comp_continuousOn A.rep.2)
  obtain ⟨E2, fd2, h2⟩ := fld_conj (p := B.p) D.K
  refine ⟨⟨E1 ⊔ E2, IntermediateField.finiteDimensional_sup _ _⟩, fun g hg => ?_, fun σ x => ?_⟩
  · exact mem_Oof.2 ⟨(le_sup_left : E1 ≤ E1 ⊔ E2) (h1 g hg), (norm_psi A hg).le⟩
  · exact (le_sup_right : E2 ≤ E1 ⊔ E2) (h2 σ x)

end ArtinGaloisProofs.DescendedFormCoefficients
