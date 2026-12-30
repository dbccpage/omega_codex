import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions WeilDeligneTheory SymmetricPowerDeduction.AutomorphicData
section
variable {k k' : Fld} [NumberField k] [NumberField k']
def PlaceLiesOver₆ (h : k ≤ k') (v : AdelicSymplecticBasics.Pl k) (w : AdelicSymplecticBasics.Pl k') : Prop :=
  w.asIdeal.comap (RingOfIntegers.mapRingHom (incl h)) = v.asIdeal
theorem finite_placeLiesOver (h : k ≤ k') (v : AdelicSymplecticBasics.Pl k) : {w | PlaceLiesOver₆ h v w}.Finite := by
  let _ := (incl h).toAlgebra
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 k')).preimage
    (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ e => HeightOneSpectrum.ext e).subset fun w hw => ?_
  exact ⟨w.isPrime, ⟨Eq.symm hw⟩⟩
def indP (x y : Pt) (s : G) (φ : Par y) : Par x :=
  φ.bind fun a => (induceIndecomposable x y s a.1).map fun c => (c, a.2)
def indFin (h : k ≤ k') (φ : ∀ w, Par (ptV k' w)) (v : AdelicSymplecticBasics.Pl k) : Par (ptV k v) :=
  ∑ w ∈ (finite_placeLiesOver h v).toFinset, indP (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) (φ w)
end
def weilInductionComplexReal (φ : Multiset (ℤ × ℂ)) : Multiset (SymmetricPowerDeduction.RI × ℝ) :=
  φ.bind fun a => (SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)
def AutomorphicInductionCM [Fact CharCusp] : Prop := ∀ (F : SymmetricPowerDeduction.TotallyRealSubfield) (K : Fld) [NumberField K] [IsCMField K] (h : F.K ≤ K)
  (N : ℕ) (π : Cusp K (Fin N)), 0 < N → π.Unitary → ∃ S : W0.IsobaricSumRealShifts F, Unitary S ∧
    (∀ v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace F, isobaricParameter S (.inl v) = indFin h (fun w => π.par (ptV K w)) v) ∧
    ∀ v : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace F, reP (isobaricParameter S) v =
      ∑ w : CP K with w.1.comap (incl h) = v, weilInductionComplexReal (π.parC w)
end AutomorphicRepresentationsGL
