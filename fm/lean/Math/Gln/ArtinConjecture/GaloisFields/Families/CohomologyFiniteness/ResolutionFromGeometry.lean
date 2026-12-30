import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.StabilisersShapiro
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.HeightGeometry
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.HeightsAndCountability
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.ProperDiscontinuity
import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.Cell
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.Orientation
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.ShortVectors
import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.HoroballConvexity
import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.CompactCore
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GeometricDatumPullback
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ArithmeticGroupTypeFP
open ArtinGalois.Fam

theorem geoGL' : ArtinGalois.RCt.GeneralLinearGeometryStatement :=
  ArtinGalois.RCt.geoOf_holds ArtinGalois.RCt.htAll_holds (ArtinGalois.RCt.lfinOf_holds ArtinGalois.RCt.htAll_holds) ArtinGalois.RCt.propAll_holds
    ArtinGalois.RCt.cosetCountability_holds ArtinGalois.RCt.cellG_holds ArtinGalois.RCt.cell_orientation_holds (ArtinGalois.RCt.smallOf_holds ArtinGalois.RCt.htAll_holds)
    ArtinGalois.RCt.horoballConvexity_holds (ArtinGalois.RCt.coreOf_holds ArtinGalois.RCt.htAll_holds)

section
variable {B : Base} (D : Datum B)

theorem totCx : IsTotallyComplex D.K := by
  let _ : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E D.K

theorem eq_one_of_diagonalEmbedding_at_place (w : RamanujanSelberg.Pl D.K) (γ : GL (Fin D.N) D.K) (h : atW D w (iK D γ) = 1) : γ = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h2 := congrArg (fun x : GL (Fin D.N) (w.adicCompletion D.K) => x.val i j) h
  have e : (atW D w (iK D γ)).val i j = algebraMap D.K (w.adicCompletion D.K) (γ.val i j) := rfl
  have h3 : algebraMap D.K (w.adicCompletion D.K) (γ.val i j) =
      algebraMap D.K (w.adicCompletion D.K) ((1 : GL (Fin D.N) D.K).val i j) := by
    rw [← e, show (atW D w (iK D γ)).val i j = (1 : GL (Fin D.N) (w.adicCompletion D.K)).val i j from h2]
    by_cases hij : i = j <;> simp [hij]
  exact (algebraMap D.K (w.adicCompletion D.K)).injective h3

theorem conj_pow' {G : Type} [Group G] (g x : G) (n : ℕ) : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

theorem neat_of_torsionFreeLocalFactor (U : Subgroup (FiniteAdelicGL₁₁ D)) (hTF : HasTorsionFreeLocalFactor U) : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U := by
  obtain ⟨w, hw⟩ := hTF
  intro g γ hg hfin
  obtain ⟨k, hk, hγk⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hu : atW D w (g⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * g) = 1 := by
    refine hw _ hg k hk ?_
    rw [← map_pow, conj_pow', ← map_pow, hγk]
    simp
  apply eq_one_of_diagonalEmbedding_at_place D w
  have e : iK D γ = g * (g⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * g) * g⁻¹ := by
    show ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ = _
    group
  rw [e, map_mul, map_mul, hu, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem mem_stab (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) (γ : GL (Fin D.N) D.K) :
    γ ∈ arithmeticStabiliser D U g ↔ γ • IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U g = IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U g := by
  show g⁻¹ * iK D γ * g⁻¹⁻¹ ∈ U ↔ (QuotientGroup.mk (iK D γ * g) : FiniteAdelicGL₁₁ D ⧸ U) = QuotientGroup.mk g
  rw [QuotientGroup.eq, inv_inv, ← U.inv_mem_iff]
  simp [mul_assoc]

theorem coh_punit {Γ Λ N : Type} [Group Γ] [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (ρ : Representation Λ Γ N) (j : ℕ)
    (h : Subsingleton (groupCohomology (ArithmeticGroupCohomology.funRep PUnit.{1} (Rep.of ρ)) j)) :
    Subsingleton (groupCohomology (Rep.of ρ) j) := by
  let e : Rep.of ρ ≅ ArithmeticGroupCohomology.funRep PUnit.{1} (Rep.of ρ) :=
    Rep.mkIso (Representation.Equiv.mk (LinearEquiv.funUnique PUnit.{1} Λ N).symm (fun g => by
      ext v x; rfl))
  let f := (groupCohomology.functor Λ Γ j).mapIso e
  refine ⟨fun a b => ?_⟩
  have hab := @Subsingleton.elim _ h (f.hom a) (f.hom b)
  have ha : f.inv (f.hom a) = a := CategoryTheory.Iso.hom_inv_id_apply f a
  have hb : f.inv (f.hom b) = b := CategoryTheory.Iso.hom_inv_id_apply f b
  rw [← ha, ← hb, hab]

variable {D} in
theorem fp_of_geo (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) {n : ℕ}
    (X : IntegralDuality.HoroballGeometricDatum (ArithmeticGroupCohomology.Top.Cos (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U) (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep D.K (Fin D.N))).spanDownwardFamily n) :
    Nonempty (IntegralDuality.FiniteFreeGroupRingResolution (arithmeticStabiliser D U g) PUnit) ∧ ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N]
      (ρ : Representation Λ (arithmeticStabiliser D U g) N) (j : ℕ), n < j → Subsingleton (groupCohomology (Rep.of ρ) j) := by
  classical
  letI : MulAction (arithmeticStabiliser D U g) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep D.K (Fin D.N))) := MulAction.compHom _ (arithmeticStabiliser D U g).subtype
  let 𝒮' : IntegralDuality.InvariantDownwardFamily (arithmeticStabiliser D U g) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep D.K (Fin D.N))) :=
    (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep D.K (Fin D.N))).spanDownwardFamily.comap (arithmeticStabiliser D U g).subtype id (fun _ _ => rfl)
  let j : PUnit.{1} → ArithmeticGroupCohomology.Top.Cos (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U := fun _ => IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U g
  have hfin : ∀ σ : ArithmeticGroupCohomology.Top.Cos (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U, ∃ F : Set (GL (Fin D.N) D.K × PUnit.{1}), F.Finite ∧
      ∀ (γ : GL (Fin D.N) D.K) (σ' : PUnit.{1}), j σ' = γ • σ →
        ∃ δ : arithmeticStabiliser D U g, ((arithmeticStabiliser D U g).subtype δ * γ, δ • σ') ∈ F := by
    intro σ
    by_cases h : ∃ γ0 : GL (Fin D.N) D.K, j PUnit.unit = γ0 • σ
    · obtain ⟨γ0, h0⟩ := h
      refine ⟨{(γ0, PUnit.unit)}, Set.finite_singleton _, fun γ σ' hγ => ?_⟩
      have hm : γ0 * γ⁻¹ ∈ arithmeticStabiliser D U g := by
        rw [mem_stab]
        have hγ' : j PUnit.unit = γ • σ := hγ
        show (γ0 * γ⁻¹) • j PUnit.unit = j PUnit.unit
        rw [mul_smul]
        conv_lhs => rw [hγ']
        rw [inv_smul_smul, ← h0]
      refine ⟨⟨γ0 * γ⁻¹, hm⟩, ?_⟩
      simp
    · exact ⟨∅, Set.finite_empty, fun γ σ' hγ => absurd ⟨γ, hγ⟩ h⟩
  obtain ⟨X', -⟩ := IntegralDuality.geometricDatum_pullback_holds _ _ _ _ _ _ _ 𝒮' n X (arithmeticStabiliser D U g).subtype id j Subtype.val_injective
    Function.bijective_id (fun _ _ => rfl) (fun γ _ => ((mem_stab D U g γ.1).1 γ.2).symm) (fun _ => Iff.rfl)
    inferInstance hfin
  refine ⟨IntegralDuality.fpRes IntegralDuality.Top.dual IntegralDuality.piH IntegralDuality.mapLaw X', fun Λ N _ _ _ ρ i hi => ?_⟩
  exact coh_punit ρ i (IntegralDuality.cdLe_of_mapLaw_homT_cohFin IntegralDuality.Top.dual IntegralDuality.piH IntegralDuality.mapLaw IntegralDuality.groupHomology_finsupp_equiv_kerIm IntegralDuality.cohFin X' Λ N ρ i hi).1
end
end ArtinGaloisProofs.ArithmeticGroupTypeFP
