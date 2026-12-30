import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.MaximalIdealComparison
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

def AdjoinedTranscendental : Ω⟮M.t⟯ := ⟨M.t, mem_adjoin_simple_self Ω M.t⟩

def EvalTranscendentalInClosure : Polynomial Ω →+* AlgebraicClosure Ω⟮M.t⟯ :=
  (algebraMap Ω⟮M.t⟯ (AlgebraicClosure Ω⟮M.t⟯)).comp (aeval (AdjoinedTranscendental M)).toRingHom

theorem coe_aeval_adjoinedTranscendental (q : Polynomial Ω) :
    ((aeval (AdjoinedTranscendental M) q : Ω⟮M.t⟯) : F) = aeval M.t q :=
  (Polynomial.aeval_algebraMap_apply F (AdjoinedTranscendental M) q).symm

theorem exists_embedding_eq_of_charpoly_root (x : F) (P : Polynomial (Polynomial Ω)) (hX : IsIntegralGenerator M x P)
    (G : Polynomial (Polynomial Ω)) (z : AlgebraicClosure Ω⟮M.t⟯)
    (hz : (((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis
      (AdjoinRoot.mk P G)).charpoly).map (EvalTranscendentalInClosure M)).eval z = 0) :
    ∃ σ : F →ₐ[Ω⟮M.t⟯] AlgebraicClosure Ω⟮M.t⟯, σ (EvalAtGenerators M x G) = z := by
  have : Module.Free (Polynomial Ω) (AdjoinRoot P) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' hX.1).basis
  have : Module.Finite (Polynomial Ω) (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hX.1).basis
  have hch : (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis
      (AdjoinRoot.mk P G)).charpoly = (LinearMap.mulLeft (Polynomial Ω) (AdjoinRoot.mk P G)).charpoly := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]; rfl
  rw [hch] at hz
  obtain ⟨ψ, hψc, hψD⟩ := (specializedCharpolyRootsAreValues_holds (Polynomial Ω) (AdjoinRoot P) (AlgebraicClosure Ω⟮M.t⟯) (EvalTranscendentalInClosure M)
    (AdjoinRoot.mk P G) z).1 hz
  set ζ := ψ (AdjoinRoot.root P)
  have hζP : (P.map (EvalTranscendentalInClosure M)).eval ζ = 0 := by
    have h1 := congrArg ψ (AdjoinRoot.eval₂_root P)
    rw [Polynomial.hom_eval₂, map_zero, ← AdjoinRoot.algebraMap_eq, hψc] at h1
    rw [Polynomial.eval_map]; exact h1
  have hzG : z = G.eval₂ (EvalTranscendentalInClosure M) ζ := by
    rw [← hψD, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂, hψc]
  set PK : Polynomial Ω⟮M.t⟯ := P.map (aeval (AdjoinedTranscendental M)).toRingHom with hPK
  have hPKm : PK.Monic := hX.1.map _
  have hcomp : (algebraMap Ω⟮M.t⟯ F).comp (aeval (AdjoinedTranscendental M)).toRingHom =
      (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom := by
    ext q
    · exact coe_aeval_adjoinedTranscendental M _
    · exact coe_aeval_adjoinedTranscendental M _
  have hPKx : aeval x PK = 0 := by
    rw [aeval_def, hPK, eval₂_map, hcomp]; exact hX.2.2.1
  have hxint : IsIntegral Ω⟮M.t⟯ x := ⟨PK, hPKm, hPKx⟩
  have htop : (Ω⟮M.t⟯)⟮x⟯ = ⊤ := by
    apply eq_top_iff.2
    intro y _
    have : y ∈ ((Ω⟮M.t⟯)⟮x⟯).restrictScalars Ω := by
      rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, hX.2.2.2]; trivial
    exact this
  have hmin : minpoly Ω⟮M.t⟯ x = PK := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxint) hPKm
      (minpoly.dvd Ω⟮M.t⟯ x hPKx) ?_).symm
    rw [hPK, hX.1.natDegree_map, hX.2.1, ← IntermediateField.adjoin.finrank hxint, htop,
      IntermediateField.finrank_top']
  have hζmin : aeval ζ (minpoly Ω⟮M.t⟯ x) = 0 := by
    rw [hmin, aeval_def, hPK, eval₂_map]
    rw [Polynomial.eval_map] at hζP
    exact hζP
  set pbx := IntermediateField.adjoin.powerBasis hxint
  have hgen : minpoly Ω⟮M.t⟯ pbx.gen = minpoly Ω⟮M.t⟯ x := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  set σ0 := pbx.lift ζ (by rw [hgen]; exact hζmin)
  set e : F ≃ₐ[Ω⟮M.t⟯] (Ω⟮M.t⟯)⟮x⟯ := IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm)
  refine ⟨σ0.comp e.toAlgHom, ?_⟩
  have hex : e x = pbx.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen]; rfl
  have hσx : (σ0.comp e.toAlgHom) x = ζ := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hex, PowerBasis.lift_gen]
  have hσt : (σ0.comp e.toAlgHom).toRingHom.comp (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom =
      EvalTranscendentalInClosure M := by
    ext q
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← coe_aeval_adjoinedTranscendental M]; exact (σ0.comp e.toAlgHom).commutes _
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← coe_aeval_adjoinedTranscendental M]; exact (σ0.comp e.toAlgHom).commutes _
  rw [hzG, EvalAtGenerators]
  have := Polynomial.hom_eval₂ G (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom
    (σ0.comp e.toAlgHom).toRingHom x
  rw [hσt] at this
  rw [← hσx]
  exact this

end
end PadicSections.G.LocalCurveModels
