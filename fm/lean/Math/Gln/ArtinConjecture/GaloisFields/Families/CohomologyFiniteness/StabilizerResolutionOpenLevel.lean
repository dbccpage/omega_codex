import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.TorsionFreeLevels
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.PrincipalCongruenceLevel
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerDimension
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.HeightGeometry
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.HeightsAndCountability
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.ProperDiscontinuity
import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.Cell
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.Orientation
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.ShortVectors
import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.HoroballConvexity
import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.CompactCore
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ArithmeticGroupFiniteComplex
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

theorem eq_one_of_localComponent_diagonalEmbedding (w : RamanujanSelberg.Pl D.K) (γ : GL (Fin D.N) D.K) (h : atW D w (iK D γ) = 1) : γ = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h2 := congrArg (fun x : GL (Fin D.N) (w.adicCompletion D.K) => x.val i j) h
  have e : (atW D w (iK D γ)).val i j = algebraMap D.K (w.adicCompletion D.K) (γ.val i j) := rfl
  have h3 : algebraMap D.K (w.adicCompletion D.K) (γ.val i j) =
      algebraMap D.K (w.adicCompletion D.K) ((1 : GL (Fin D.N) D.K).val i j) := by
    rw [← e, show (atW D w (iK D γ)).val i j = (1 : GL (Fin D.N) (w.adicCompletion D.K)).val i j from h2]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  exact (algebraMap D.K (w.adicCompletion D.K)).injective h3

theorem conj_pow' {G : Type} [Group G] (g x : G) (n : ℕ) : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

theorem neat_of_hasTorsionFreeLocalFactor (U : Subgroup (FiniteAdelicGL₁₁ D)) (hTF : HasTorsionFreeLocalFactor U) : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U := by
  obtain ⟨w, hw⟩ := hTF
  intro g γ hg hfin
  obtain ⟨k, hk, hγk⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hu : atW D w (g⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * g) = 1 := by
    refine hw _ hg k hk ?_
    rw [← map_pow, conj_pow', ← map_pow, hγk]
    simp
  apply eq_one_of_localComponent_diagonalEmbedding D w
  have e : iK D γ = g * (g⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * g) * g⁻¹ := by
    show ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ = _
    group
  rw [e, map_mul, map_mul, hu, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem mem_arithmetic_stabilizer_iff_conj_mem (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) (γ : GL (Fin D.N) D.K) :
    γ ∈ arithmeticStabiliser D U g ↔ g⁻¹ * iK D γ * g ∈ U := by
  simp [arithmeticStabiliser]

theorem mem_stab (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) (γ : GL (Fin D.N) D.K) :
    γ ∈ arithmeticStabiliser D U g ↔ γ ∈ MulAction.stabilizer (GL (Fin D.N) D.K) (IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) U g) := by
  rw [mem_arithmetic_stabilizer_iff_conj_mem, MulAction.mem_stabilizer_iff]
  show _ ↔ (QuotientGroup.mk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * g) : FiniteAdelicGL₁₁ D ⧸ U) = QuotientGroup.mk g
  rw [QuotientGroup.eq, ← U.inv_mem_iff]
  have e : (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * g)⁻¹ * g = (g⁻¹ * iK D γ * g)⁻¹ := by
    show (iK D γ * g)⁻¹ * g = _
    group
  rw [e]

theorem main (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) (hO : IsOpen (U : Set (FiniteAdelicGL₁₁ D))) (hC : IsCompact (U : Set (FiniteAdelicGL₁₁ D)))
    (hT : HasTorsionFreeLocalFactor U) : ∃ (_ : IntegralDuality.FiniteFreeGroupRingResolution (arithmeticStabiliser D U g) PUnit) (nn : ℕ), ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N]
      [Module Λ N] (ρ : Representation Λ (arithmeticStabiliser D U g) N) (j : ℕ), nn < j →
      Subsingleton (groupCohomology (Rep.of ρ) j) := by
  obtain ⟨h, hh⟩ := conj_cpt (N := D.N) (K := D.K) U hC
  set K' : Subgroup (FiniteAdelicGL₁₁ D) := U.comap (MulAut.conj h).toMonoidHom with hK'
  have hK'mem : ∀ x, x ∈ K' ↔ h * x * h⁻¹ ∈ U := fun x => by
    rw [hK', Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hK'o : IsOpen (K' : Set (FiniteAdelicGL₁₁ D)) := by
    have e : (K' : Set (FiniteAdelicGL₁₁ D)) = (fun x => h * x * h⁻¹) ⁻¹' (U : Set (FiniteAdelicGL₁₁ D)) := Set.ext fun x => hK'mem x
    rw [e]; exact hO.preimage (by fun_prop)
  have hLev : IntegralDuality.IsGeneralLinearLevel K' := by
    refine ⟨fun x hx => mem_prodGL.2 fun w => AutomorphicRepresentationsGL.Loc.mem_Kf.1 ?_ w, open_lev K' hK'o⟩
    have := hh _ ((hK'mem x).1 hx)
    have e : h⁻¹ * (h * x * h⁻¹) * h = x := by group
    rwa [e] at this
  have hyp226 : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) K' := by
    intro x γ hx hfin
    refine neat_of_hasTorsionFreeLocalFactor D U hT (x * h⁻¹) γ ?_ hfin
    have := (hK'mem _).1 hx
    have e : h * (x⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * x) * h⁻¹ = (x * h⁻¹)⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * (x * h⁻¹) := by group
    rwa [e] at this
  have hst : arithmeticStabiliser D U g = arithmeticStabiliser D K' (g * h) := by
    ext γ
    rw [mem_arithmetic_stabilizer_iff_conj_mem, mem_arithmetic_stabilizer_iff_conj_mem, hK'mem]
    have e : h * ((g * h)⁻¹ * iK D γ * (g * h)) * h⁻¹ = g⁻¹ * iK D γ * g := by group
    rw [e]
  have hN : 0 < D.N := by
    have := B.h7
    show 0 < B.p
    omega
  haveI := totCx D
  obtain ⟨X, -⟩ := geoGL' D.K D.N K' hN hLev hyp226
  have hst2 : arithmeticStabiliser D U g = MulAction.stabilizer (GL (Fin D.N) D.K) (IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) K' (g * h)) := by
    rw [hst]; ext γ; exact mem_stab D K' (g * h) γ
  rw [hst2]
  obtain ⟨⟨Fr⟩, hcd⟩ := pt_fin X (IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) K' (g * h))
  exact ⟨Fr, _, hcd⟩
end
end ArtinGaloisProofs.ArithmeticGroupFiniteComplex

theorem ArtinGalois.Fam.compactOpenStabiliserTypeFPInfinity_holds : ArtinGalois.Fam.CompactOpenStabiliserTypeFPInfinity := by
  unfold ArtinGalois.Fam.CompactOpenStabiliserTypeFPInfinity
  intro B D U g hO hC hT
  exact ArtinGaloisProofs.ArithmeticGroupFiniteComplex.main D U g hO hC hT
