import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismGlobal
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.UnramifiedTwists
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Dual
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.SmoothDual.TransposeInverse
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedTestFunction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalParameterIdentity
open LocalCorrespondence (lf)

theorem par_cast {x : LocalCorrespondence.LF} {n n' : ℕ} (h : n = n') (V : LocalCorrespondence.WD x n) :
    ArtinGaloisProofs.LocalParameterResInd.par (h ▸ V : LocalCorrespondence.WD x n') = ArtinGaloisProofs.LocalParameterResInd.par V := by
  subst h; rfl

theorem sum_par {x : LocalCorrespondence.LF} {N : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, LocalCorrespondence.WD x (d i)) (U : LocalCorrespondence.WD x N) :
    LocalCorrespondence.WD.IsSum V (fun _ => 0) U ↔ ArtinGaloisProofs.LocalParameterResInd.par U = ∑ i, ArtinGaloisProofs.LocalParameterResInd.par (V i) := by
  have := ArtinGaloisProofs.LocalParameterResInd.sum_iff V (fun _ => 0) U
  simp only [Complex.ofReal_zero] at this
  rw [this]
  simp [SymmetricPowerDeduction.Loc.shift]

theorem dualParameter_sum₂ {l : SymmetricPowerDeduction.Loc} {ι : Type} [Fintype ι] (p : ι → l.Par) :
    SymmetricPowerDeduction.Loc.dualP (∑ i, p i) = ∑ i, SymmetricPowerDeduction.Loc.dualP (p i) :=
  map_sum (Multiset.mapAddMonoidHom _) p Finset.univ

section glob
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sat_eq_near (hn : 0 < n) {φ ψ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (hψ : RamanujanSelberg.IsCuspForm ψ)
    (H : ∀ᶠ u in cofinite, ∃ c, RamanujanSelberg.Sat u φ c ∧ RamanujanSelberg.Sat u ψ c) (w : RamanujanSelberg.Pl F) (a b : Multiset ℂ)
    (ha : RamanujanSelberg.Sat w φ a) (hb : RamanujanSelberg.Sat w ψ b) : a = b := by
  obtain ⟨π, -, hL⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin n), π.Unitary ∧ RamanujanSelberg.Link φ π := RamanujanSelberg.down F ⟨n, hn, φ, hφ⟩
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp F (Fin n), π'.Unitary ∧ RamanujanSelberg.Link ψ π' := RamanujanSelberg.down F ⟨n, hn, ψ, hψ⟩
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [H] with u ⟨c, h1, h2⟩
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π u hL).1 c h1).2.trans
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π' u hL').1 c h2).2.symm
  have sm := RamanujanSelberg.strongMultiplicityOneSatake_holds F n π π' hn hsat w
  exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π w hL).1 a ha).2.symm.trans
    (sm.2.2.trans ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π' w hL').1 b hb).2)

end glob
end ArtinGaloisProofs.GlobalParameterIdentity
