import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.Coordinates
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.FlathParts
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.FlathFixedSpaces
open ArtinGalois.HarmonicCochainModel ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section md
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)

set_option maxHeartbeats 800000 in
theorem finiteDimensional_PUp (p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) : FiniteDimensional ℂ (PUp M p0) := by
  obtain ⟨J, hJo, -, hJK, hJχ⟩ := (ArtinGaloisProofs.ReproducedFormModerateGrowth.zLev M.u M.hLev).2
  obtain ⟨W, hW, hWmem⟩ := M.u.harm.hm.2.1.2 J hJo
  have hle : X3 M D.β ≤ W := by
    intro y hy
    apply hWmem
    intro j hj
    have h3 := (Submodule.mem_iInf _).1 hy.2 ⟨j, hJK hj⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hJχ j hj] at h3
    simpa using h3
  have := hW
  exact Submodule.finiteDimensional_of_le (Submodule.map_mono hle : PUp M p0 ≤ W.map (cochainEntry M p0))

set_option maxHeartbeats 800000 in
theorem localHeckeResCorIdentity_M {U : Subgroup (FiniteAdelicGL₁₁ D)} (hLev : Lev D U Uw S) (w : RamanujanSelberg.Pl D.K) (tw : GL (Fin D.N) (w.adicCompletion D.K)) :
    ∃ T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w, IsLocalHeckeOnFixed M w (cG M.hN _ tw) T := by
  obtain ⟨ho, hc⟩ := hLev.2.2.2.1 w
  obtain ⟨h1, h2⟩ := isOpen_and_isCompact_map_cG M.hN _ (Uw w) ho hc
  obtain ⟨T, hT⟩ := localHeckeResCorIdentity_ex (M.Pi.loc w).π (TransportedLocalLevel M w) h1 h2 (cG M.hN _ tw)
  exact ⟨T, hT⟩

set_option maxHeartbeats 800000 in
theorem stab_M (hP : CuspidalCohomologyHypothesesFlath) (p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (w : RamanujanSelberg.Pl D.K) (hw : w ∈ S)
    (tw : GL (Fin D.N) (w.adicCompletion D.K)) (z : M.u.d.g.π.E) (hz : z ∈ PUp M p0) :
    finiteAdelicHeckeAction M (hkG M w tw) z ∈ PUp M p0 := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
  rw [← crd_asAlgebraHom]
  exact Submodule.mem_map_of_mem (ArtinGalois.HarmonicCochainModel.c3stab_holds hP D Uw S A M w hw tw y hy)

set_option maxHeartbeats 800000 in
theorem comm_M (w w' : RamanujanSelberg.Pl D.K) (hne : w ≠ w') (tw : GL (Fin D.N) (w.adicCompletion D.K))
    (tw' : GL (Fin D.N) (w'.adicCompletion D.K)) (z : M.u.d.g.π.E) :
    finiteAdelicHeckeAction M (hkG M w tw) (finiteAdelicHeckeAction M (hkG M w' tw') z) = finiteAdelicHeckeAction M (hkG M w' tw') (finiteAdelicHeckeAction M (hkG M w tw) z) := by
  have hc : Commute (hkG M w tw) (hkG M w' tw') := by
    unfold hkG ArithmeticGroupCohomology.dbl
    apply comm_finsum_left; intro h; apply comm_finsum_left; intro _
    apply comm_finsum_right; intro h'; apply comm_finsum_right; intro _
    have hc0 := (ArtinGaloisProofs.l1a.loc_comm (Ne.symm hne) (Quotient.out h) (Quotient.out h')).map
      (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm.toMonoidHom
    rw [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    congr 1
  have key : ∀ a b v, finiteAdelicHeckeAction M a (finiteAdelicHeckeAction M b v) = finiteAdelicHeckeAction M (a * b) v := by
    intro a b v; simp only [finiteAdelicHeckeAction, map_mul, Module.End.mul_apply]
  rw [key, key, hc.eq]

end md
end ArtinGaloisProofs.FlathFixedSpaces
