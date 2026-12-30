import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.UnlinkedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.SingleOperatorReduction
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.CongruenceLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.CyclotomicCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.RootsOfUnity
import Gln.Functoriality.SmallRank.NumberFields.RootsOfUnity.PowerSumCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.IwahoriCongruences.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
section

namespace LocalGlobalTorsion
namespace T

theorem galois_eigenvector_statement_holds : GaloisIwahoriEigenvectorWeilRep := fun l _ ι F _ _ Pi r w P ϖ χ y U hUn hCoh hAtt hOv hlP hs hϖ hχ hy0 hy hU hunl =>
  IwahoriEigenvector.ps_gen TameTaylorWilesSystems.jac TameTaylorWilesSystems.T.principalSeriesOfTraces_holds UnitaryTraceFormula.Top.galoisPrincipalSeriesSplit_holds₉ AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds ι F (by norm_num) Pi r w P ϖ χ y U hUn
    ⟨⟨_, hCoh.2.2⟩, hCoh.2.1⟩ hAtt.1 hAtt.2.1 hAtt.2.2 hOv hlP hs hϖ hχ hy0 hy hU hunl

theorem galoisIwahoriU1EigenvectorWeilRep_holds : GaloisIwahoriU1EigenvectorWeilRep := IwahoriEigenvector.galU1_of AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds galois_eigenvector_statement_holds

end T
end LocalGlobalTorsion
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems TameTaylorWilesSystems.S1 NumberField
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)

namespace LocalGlobalTorsion.T.LocalGlobalInterpolation
noncomputable section
open SymplecticTransfer SymplecticTransfer.LB
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.P1

theorem exists_iwahori_tame_eigenvector (x : WeilDeligneTheory.Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) (χ : Fin a → Fv x.v → ℂ) (ϖ : (Fv x.v)ˣ)
    (hg : ρ.Good) (hχ : ∀ j, IsTameChar x.v (χ j)) (hϖ : Unif ϖ)
    (hne : Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) ≠ ⊥) :
    ∃ y ∈ Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ), y ≠ 0 ∧ ∃ u : ℂ,
      hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS a 1)) y = u • y := by
  set I := Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) with hI
  have hs := hg.1
  have had : Admis ρ.π := (LocalHarmonicAnalysis.Jac.glD x.v (Fin a)).irr_adm hs hg.2
  have hJ : I ≤ fx ρ.π (PrincipalCongruenceSubgroupGL x.v (Fin a) 1) := fun y hy g hgJ => by
    rw [(mem_Iso ρ.π).1 hy _ (principalCongruenceSubgroupGL_le_iwahori hgJ), blockCharacter_eq_one_of_mem_principalCongruence hχ hgJ, one_smul]
  have : FiniteDimensional ℂ (fx ρ.π (PrincipalCongruenceSubgroupGL x.v (Fin a) 1)) := fd_adm had (principalCongruenceSubgroupGL_open 1)
  have : FiniteDimensional ℂ I := Submodule.finiteDimensional_of_le hJ
  let n : Fin a → ℤ := fun i => if i ∈ firstS a 1 then (1 : ℤ) else 0
  have hu := fun (m) (hm : m ∈ I) =>
    uComm ParahoricHeckeTheory.finIdx x.k x.v a ℂ ρ.Y ρ.π χ ϖ n n hχ hϖ (anti_first a 1) (anti_first a 1) m hm
  let T : Module.End ℂ ρ.Y := hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ n)
  let f : Module.End ℂ I := T.restrict fun m hm => (hu m hm).1
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨m, hm⟩ := hc.exists_hasEigenvector
  refine ⟨m, m.2, fun e => hm.2 (Subtype.ext e), c, ?_⟩
  exact congrArg Subtype.val hm.apply_eq_smul

theorem exists_attached_rep {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {F : Fld} [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
    (hCoh : UnitaryTraceFormula.Coh 0 Pi) : ∃ r : Rep 4 (Ol l), IsAttachedGaloisRep ι Pi r := by
  obtain ⟨r, h1, h2, -, h4⟩ := UnitaryTraceFormula.Top.galW F l ι 4 Pi (by norm_num) ⟨⟨_, hCoh.2.2⟩, hCoh.2.1⟩
  exact ⟨r, h1, h2, h4⟩

theorem trace_pow_eq_trace_conj_pow {l : ℕ} [Fact l.Prime] (X : GL (Fin 4) (Ql l)) (M : GL (Fin 4) (Ql l)) (n : ℕ) :
    (M.val ^ n).trace = (((X * M * X⁻¹) ^ n : GL (Fin 4) (Ql l)).val).trace := by
  rw [conj_pow, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem trIn {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
    (r : Rep 4 (Ol l)) (w : Pl F) (P : Ideal Zb) (χ : Fin 4 → Fv w → Ql l) (hUn : AutomorphicTensorProduct.IsUnramifiedCMField F) (hCoh : UnitaryTraceFormula.Coh 0 Pi)
    (hAtt : IsAttachedGaloisRep ι Pi r) (hOv : TameTaylorWilesSystems.Ov w P) (hlP : (l : Zb) ∉ P) (hs : cP (E := F) w ≠ w)
    (hχ : ∀ i, IsTameChar w (χ i)) (hreg : ∀ i j, i ≠ j → ∃ z, Valued.v z = 1 ∧ χ i z ≠ χ j z)
    (hne : Iso (Pi.loc w).π (IwahoriSubgroup₃ w 4) (chB w (fun i => i.val) fun i z => ι (χ i z)) ≠ ⊥) :
    ∀ g ∈ Ine P ⊓ Gal F, ∀ n : ℕ, ((gen r g).val ^ n).trace = ∑ i, χ i (rc w P g) ^ n := by
  obtain ⟨ϖ, hϖ⟩ := TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w
  have hP := hOv.1
  obtain rfl : (PolarisedDeformation.pt F P hP).v = w := place_eq_of_over hOv hP
  obtain ⟨hgood, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds F 4 Pi (PolarisedDeformation.pt F P hP).v (by norm_num)
  obtain ⟨y, hy, hy0, u, hu⟩ := exists_iwahori_tame_eigenvector (PolarisedDeformation.pt F P hP) 4 (Pi.loc _) (fun i z => ι (χ i z)) ϖ hgood
    (fun i => tame_map ι (hχ i)) hϖ hne
  obtain ⟨c, -, X, hX, -⟩ := galoisIwahoriU1EigenvectorWeilRep_holds l ι F Pi r _ P ϖ χ y (ι.symm u) hUn hCoh hAtt hOv hlP hs hϖ hχ hy0 hy
    (by rw [ι.apply_symm_apply]; exact hu) hreg
  intro g hg n
  rw [trace_pow_eq_trace_conj_pow X (gen r g) n]
  have e := hX g hg
  simp only [cj] at e
  rw [Units.val_pow_eq_pow_val, e, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

end
end LocalGlobalTorsion.T.LocalGlobalInterpolation
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T

theorem iwahoriInertiaTraceCongruence_ok (hfs : FsI) : IwahoriInertiaTraces.IwahoriInertiaTraceCongruence := by
  intro l _ ι F _ _ Pi r w P χ hl hBs hUn hov hCoh hSph hS0 hAtt hOv hlP hs hq hχ hb hx hne g hg n
  obtain ⟨S0, hS0⟩ := hS0
  obtain ⟨κ, k1, k2, k3⟩ := LocalGlobalInterpolation.kap (l := l) w hq
  obtain ⟨S, hwS, hcS, hoS, hSS⟩ := LocalGlobalInterpolation.exS (l := l) Pi w S0 hS0
  have hwo := LocalGlobalInterpolation.not_mem_places_over_l hOv hlP
  obtain ⟨y₁, hy₁, hy₁'⟩ := k3
  obtain ⟨J, fJ, Pi', ζ, b, b₀, hb₀, hj, hQ⟩ := hfs l ι F Pi w χ (LocalGlobalInterpolation.aa χ) κ S hBs hUn hov hCoh hSph hs hwo hχ hb hne
    k1 ⟨y₁, hy₁, by rw [hy₁']; exact one_ne_zero⟩ k2 hwS hcS hoS hSS
  letI := Fintype.ofFinite J
  choose r' hr' using fun j => LocalGlobalInterpolation.exists_attached_rep ι (Pi' j) (hj j).1
  have hζl : ∀ j, (ζ j : Ql l) ^ l = 1 := fun j => by
    have := congrArg (fun x : Ol l => (x : Ql l)) (hj j).2.2.2.2.1
    simpa using this
  have hζ1 : ∀ j, (ζ j : Ql l) ≠ 1 := fun j e => (hj j).2.2.2.2.2.1 (Subtype.ext (by simpa using e))
  have hgG : g ∈ Gal F := (Subgroup.mem_inf.1 hg).2
  have htr : ∀ j, ((gen (r' j) g).val ^ n).trace = ∑ i, LocalGlobalInterpolation.tw χ (LocalGlobalInterpolation.aa χ) κ (ζ j) i (TameTaylorWilesSystems.rc w P g) ^ n :=
    fun j => LocalGlobalInterpolation.trIn ι F (Pi' j) (r' j) w P _ hUn (hj j).1 (hr' j) hOv hlP hs
      (fun i => LocalGlobalInterpolation.tame_tw hχ k1 k2 _ (hζl j) i) (LocalGlobalInterpolation.sep hχ hb hx ⟨y₁, hy₁, hy₁'⟩ (hζl j) (hζ1 j))
      (hj j).2.2.2.2.2.2 g hg n
  set z := TameTaylorWilesSystems.rc w P g with hz
  let c : Fin 4 → Ol l := fun i => ⟨χ i z ^ n, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i z))⟩
  let e : Fin 4 → ℕ := fun i => LocalGlobalInterpolation.aa χ i * (κ z).val * n
  have htr' : ∀ j, (r' j (g ^ n)).val.trace = ∑ i, c i * ζ j ^ e i := fun j => by
    apply Subtype.ext
    rw [← UnitarySimilitudeShimura.Cg.tr_pow (hr' j).1.1 hgG n, htr j]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LocalGlobalInterpolation.tw, c, e, mul_pow, ← pow_mul]
  have key := LocalGlobalInterpolation.lim ι hAtt hoS hSS hr' (fun j => (hj j).2.2.1) ζ b b₀ hb₀ (fun j => (hj j).2.2.2.1) hQ
    (pow_mem hgG n) c e htr'
  obtain ⟨x, hx'⟩ := LocalGlobalInterpolation.dvd_of_norm key
  refine ⟨x, ?_⟩
  rw [UnitarySimilitudeShimura.Cg.tr_pow hAtt.1.1 hgG n, ← hx']
  push_cast
  rfl

end LocalGlobalTorsion.T
end
end
section

namespace LocalGlobalTorsion.T
theorem galoisInertiaSeparatedBlocks_main : GaloisInertiaSeparatedBlocks :=
  galoisInertiaSeparatedBlocks_of ModularityOverCMFields.rtU inertiaEigenvaluesRootsOfUnity_holds (iwahoriInertiaTraceCongruence_ok (ModularityOverCMFields.fsI UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.cAR UnitaryTraceFormula.Top.up UnitaryTraceFormula.Top.down))
end LocalGlobalTorsion.T
end
