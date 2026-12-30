import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def tC {K : Type} [Field K] [NumberField K] {n : ℕ} (t : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) : AutomorphicRepresentationsGL.GA K (Fin n) :=
  (MonoidHom.inl _ _) ((MonoidHom.inr _ _) t)
def IsInDiagonalUnitaryTorus {N : ℕ} (t : GL (Fin N) ℂ) : Prop := t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) ∧ ∀ a b, a ≠ b → t.val a b = 0
def chT {N : ℕ} (k : Fin N → ℤ) (t : GL (Fin N) ℂ) : ℂ := ∏ a, (t.val a a) ^ (k a)
def IsTorusProjection {K : Type} [Field K] [NumberField K] {N : ℕ} (w0 : AutomorphicRepresentationsGL.CP K) (k : Fin N → ℤ)
    (P : (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)) : Prop :=
  ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M →
    (∀ t, IsInDiagonalUnitaryTorus t → ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M) →
    (∀ F ∈ M, P F ∈ M) ∧ (∀ F ∈ M, ∀ t, IsInDiagonalUnitaryTorus t → P (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F) = chT k t • P F) ∧
    (∀ F ∈ M, (∀ t, IsInDiagonalUnitaryTorus t → SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F = chT k t • F) → P F = F) ∧
    ∀ F ∈ M, ∀ g : AutomorphicRepresentationsGL.GA K (Fin N), (∀ t, IsInDiagonalUnitaryTorus t → g * AutomorphicRepresentationsGL.jC w0 t = AutomorphicRepresentationsGL.jC w0 t * g) → SymplecticTransfer.rt g F ∈ M →
      P (SymplecticTransfer.rt g F) = SymplecticTransfer.rt g (P F)
def TorProj : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (w0 : AutomorphicRepresentationsGL.CP K) (k : Fin N → ℤ),
  ∃ P, IsTorusProjection w0 k P
def UnitaryGroupMaschke : Prop := ∀ (n : ℕ) (W Z : Submodule ℂ (GL (Fin n) ℂ → ℂ)), FiniteDimensional ℂ W → (∀ F ∈ W, Continuous F) →
  (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ∀ F ∈ W, (fun g => F (g * t)) ∈ W) → Z ≤ W →
  (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ∀ F ∈ Z, (fun g => F (g * t)) ∈ Z) →
  ∃ C ≤ W, (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ∀ F ∈ C, (fun g => F (g * t)) ∈ C) ∧ Z ⊓ C = ⊥ ∧ Z ⊔ C = W
def OnePlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N)) (w0 : AutomorphicRepresentationsGL.CP K)
  (k : Fin N → ℤ) (u : Fin N → ℂ), Pi.Unitary → Pi.parC w0 = Finset.univ.val.map (fun a => (k a, u a)) →
  (∀ a, (u a).re = 0) → ∀ P, IsTorusProjection w0 k P → ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M →
  (∀ F ∈ M, F ∈ Pi.fin) → (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M) → M ≠ ⊥ → ∃ F ∈ M, P F ≠ 0
def PiInf : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N)) (k : AutomorphicRepresentationsGL.CP K → Fin N → ℤ)
  (u : AutomorphicRepresentationsGL.CP K → Fin N → ℂ), Pi.Unitary → (∀ w, Pi.parC w = Finset.univ.val.map (fun a => (k w a, u w a))) →
  (∀ w a, (u w a).re = 0) →
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (E : (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] Y),
    ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M → (∀ F ∈ M, F ∈ Pi.fin) →
      (∀ t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ, (∀ w, t w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) → ∀ F ∈ M, SymplecticTransfer.rt (tC t) F ∈ M) →
      (∀ F ∈ M, ∀ t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ, (∀ w, IsInDiagonalUnitaryTorus (t w)) →
        E (SymplecticTransfer.rt (tC t) F) = (∏ w, chT (k w) (t w)) • E F) ∧ (M ≠ ⊥ → ∃ F ∈ M, E F ≠ 0)
def PiPar : Prop := CuspidalCohomologyHypothesesFlath → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
  (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) → ∀ ν, IsTopDualWeight D j ρi ν →
  ∀ (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)), RamanujanSelberg.IsAdelicModelComparison e → Pi.Unitary →
    ArtinGalois.AutomorphyLiftingGlobalData.Rel e (hn ▸ f.φ) Pi → ∀ w : AutomorphicRepresentationsGL.CP D.K, ∃ (k : Fin D.N → ℤ) (u : Fin D.N → ℂ),
      Pi.parC w = Finset.univ.val.map (fun a => (k a, u a)) ∧ (∀ a, (u a).re = 0) ∧
      Finset.univ.val.map k = Finset.univ.val.map (fun a => if Phi D j (AutomorphicRepresentationsGL.coE w) then (SumPositiveRoots D + ν) (AutomorphicRepresentationsGL.coE w) a
        else -((SumPositiveRoots D + ν) (cj D (AutomorphicRepresentationsGL.coE w)) a))
def OnePlaceOf : Prop := UnitaryGroupMaschke → PiLoc → OnePlace
def PiInfOf : Prop := TorProj → OnePlace → PiInf
def PiFrobOf2 : Prop := ArtinGalois.Fam.StrongMultiplicityOneHypothesis → PiMod → PiPar → PiInf → PiFrob
end ArtinGalois.HarmonicFormComparison
