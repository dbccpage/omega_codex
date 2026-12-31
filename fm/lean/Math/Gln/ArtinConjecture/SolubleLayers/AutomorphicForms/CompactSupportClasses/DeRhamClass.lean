import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CompactSupportClasses.BoundaryCocycle
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CompactSupportClasses.Whitney
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListCuspClasses
noncomputable section
namespace ArtinSoluble.X.Z4
open NumberField ArtinSoluble.L.Op ArtinSoluble.X.CuspidalCohomology

theorem Bd.eulerAt_self (f : Z.Form) : eulerAt f.K f = f.euler := funext fun w => by
  obtain ⟨v, rfl : f.pl v = w⟩ := C.Zeta.place_surjective_of_field f.K w
  obtain ⟨u, h, e⟩ := Classical.epsilon_spec (p := fun H => ∃ u, ArtinGalois.Z.Under f.K u (f.pl v) ∧ H = f.euler (f.pl u)) ⟨_, v, rfl, rfl⟩
  exact e.trans (congrArg _ (IsDedekindDomain.HeightOneSpectrum.ext h.symm))

theorem deRhamCompactRepresentative_holds : ArtinGalois.FundamentalChainEigenclass.DeRhamCompactRepresentative := by
  intro K _ _ N X E _ _ e Φ 𝒱 k eq M std f η wt h
  obtain ⟨P, hE⟩ : ∃ P : AutomorphicRepresentationsGL.Cusp K (Fin N), ∀ᶠ w in Filter.cofinite, ∀ j ≤ N, L.Op.eigen w (eulerAt K f w) j = UnitaryTraceFormula.ev w N j (RamanujanSelberg.satR P w) := by
    obtain ⟨a, b, -⟩ := wt
    clear * - a b
    obtain rfl : f.K = K := (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans ((congrArg _ a).trans (InfiniteGalois.fixedField_fixingSubgroup _))
    subst b
    rw [Bd.eulerAt_self]
    exact ⟨_, eigen_eq_ev f.exists_isCusp.choose_spec⟩
  obtain ⟨θ, c, rel, ex⟩ := Bd.exists_rel X.pos (RepresentationWeight.isWt 𝒱 e k) hE h { isOpen := X.opn, compact := X.cptU, free := X.neat }
  obtain ⟨w, cl, ex'⟩ := exists_closed K N X E e Φ 𝒱 k eq M std θ c.1 c.2.2 (by rw [M.2.2.2.1]; exact c.2.1) rel
  exact ⟨w, cl, (congrArg (Exact _) (funext₃ fun s a j => sub_add_sub_cancel (η s a j) (θ s a j) _)).mp (((Cl.cx _ X.U).map Cl.cochainCoboundaryEnd).add_mem ex ex')⟩

end ArtinSoluble.X.Z4
