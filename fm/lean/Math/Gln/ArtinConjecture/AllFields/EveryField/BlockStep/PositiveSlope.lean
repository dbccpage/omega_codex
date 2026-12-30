import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.CayleyHamiltonEnd
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Lift
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Subquotients
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.ApproximateSurjection
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Hensel
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.PolynomialRelation
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.PolynomialFactor
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules Sh IsLocalRing HomologicalComplex
variable {𝔒 L : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] [Field L] [Algebra 𝔒 L] [IsFractionRing 𝔒 L]
  {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄]

variable (𝔒 𝔄) in
structure Act where
  Y : CyclicPatchedModules.Cx (DiscRing₂ 𝔒)
  op : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y
  flat : ∀ i, Module.Flat (DiscRing₂ 𝔒) (Y.X i)
  above : ∃ b, ∀ i > b, Subsingleton (Y.X i)

abbrev Act.Hom (Y Z : Act 𝔒 𝔄) := {f : Y.Y ⟶ Z.Y // Carries f Y.op Z.op}

variable (L) in
def Act.at_ (Y : Act 𝔒 𝔄) (w : 𝔄) (k : ℤ) := (homologyMap ((ArtinAllFields.OperatorCalculus.tens ((algebraMap 𝔒 L).comp MvPowerSeries.constantCoeff)).cx.map (Y.op w)) k).hom

theorem exists_slope (𝕄 : Tail 𝔒) {ϖ c : 𝔒} (irr : Irreducible ϖ) (hc : c ≠ 0) {B B' W X C' C : Act 𝔒 𝔄} (i : B.Hom W) (q : W.Hom X) (i' : B'.Hom X) (q' : X.Hom C') (r : C'.Hom C)
    (sp : IsSplit i.1 q.1) (sp' : IsSplit i'.1 q'.1) (near : Near (residue 𝔒) ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.map r.1))
    (fin : ∃ r, Betti (.C c : DiscRing₂ 𝔒) B.Y r) (fin' : ∃ r, Betti (.C c : DiscRing₂ 𝔒) B'.Y r) (perf : Perf c ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.obj C.Y)) {z : 𝔄} (nil : NilOn (.span {(.C ϖ : DiscRing₂ 𝔒)}) (𝕄.cx.map q.1) (𝕄.cx.map (X.op z))) :
    ∃ (Q : Polynomial 𝔒) (d : ℕ), Q.map (residue 𝔒) = .X ^ d ∧ ∀ w, (∀ k, B.at_ L w k = 0 ∧ B'.at_ L w k = 0) →
      ∀ k, IsNilpotent (C.at_ L (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w) k) := by
  classical
  obtain ⟨P, hP, hrel⟩ := ArtinAllFieldsProofs.FiniteSlopeHomology.rel hc perf (C.op z)
  obtain ⟨Q, R, d, hQ, hR, rfl⟩ := ArtinAllFieldsProofs.FiniteSlopeHomology.hensel P hP
  refine ⟨Q, d, hQ, fun w hw k => ?_⟩
  obtain ⟨PB, nB, cB, hcB, hPB, nullB⟩ := ArtinAllFieldsProofs.FiniteSlopeHomology.ends (L := L) hc fin B.above B.op w (fun k => (hw k).1)
    (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒))) {k, k + 1, k + 2}
  obtain ⟨PB', nB', cB', hcB', hPB', nullB'⟩ := ArtinAllFieldsProofs.FiniteSlopeHomology.ends (L := L) hc fin' B'.above B'.op w (fun k => (hw k).2)
    (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒))) {k, k + 1, k + 2}
  have e : Polynomial.aeval (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w) (PB * PB') =
      Polynomial.aeval (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w) PB *
        Polynomial.aeval (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w) PB' := map_mul _ _ _
  have hT : ∀ j m, k - 1 ≤ m → m ≤ k + 1 → ∀ y ∈ cyc (𝕄.cx.obj C'.Y) (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j) m,
      ∃ n : ℕ, ((𝕄.cx.map (C'.op (z ^ n * w * (Polynomial.aeval (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w) (PB * PB') *
        Polynomial.aeval (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w) (PB * PB'))))).f m).hom y ∈
        boundary₂ (𝕄.cx.obj C'.Y) (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j) m := by
    intro j m h1 h2 y hy
    have hm : m + 1 ∈ ({k, k + 1, k + 2} : Finset ℤ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact ArtinAllFieldsProofs.FiniteSlopeHomology.lift_nil 𝕄 _ sp sp' i.2 q.2 i'.2 q'.2 _ z m (by rw [e]; exact (nullB (m + 1) hm _).2)
      (by rw [e]; exact (nullB' (m + 1) hm _).1) nil w j y hy
  obtain ⟨ε, hε, hrelk⟩ := hrel k
  exact ArtinAllFieldsProofs.FiniteSlopeHomology.finish hc irr C.flat perf C.op z w Q R hR k ε hε
    (fun j v hv => hrelk _ (ArtinAllFieldsProofs.FiniteSlopeHomology.I_le_J ϖ j) v hv) (PB * PB') (nB + nB') (cB * cB') (mul_ne_zero hcB hcB')
    (by rw [Polynomial.map_mul, hPB, hPB', pow_add, Polynomial.C_mul]; ring)
    (fun j a v hv => ArtinAllFieldsProofs.FiniteSlopeHomology.near_chase irr r.1 near r.2 _ k j
      (fun a v hv => ArtinAllFieldsProofs.FiniteSlopeHomology.transfer 𝕄 irr C'.flat C'.op _ k j (hT j) a v hv) a v hv)

end ArtinAllFields.EF.BlockStep₂
