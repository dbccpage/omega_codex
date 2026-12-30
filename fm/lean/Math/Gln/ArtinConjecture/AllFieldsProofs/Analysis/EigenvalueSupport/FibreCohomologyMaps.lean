import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Defs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.Locus
open CategoryTheory

variable {R : Type} [CommRing R] {Q : ArtinAllFields.OperatorCalculus.Cx R} {K : Type} [Field K] (g : R →+* K)

noncomputable abbrev fib (Q : ArtinAllFields.OperatorCalculus.Cx R) : ArtinAllFields.OperatorCalculus.Cx K := (ArtinAllFields.OperatorCalculus.tens g).cx.obj Q

noncomputable def act (n : ℤ) : (Q ⟶ Q) →+ Module.End K ((fib g Q).homology n) where
  toFun f := (HomologicalComplex.homologyMap ((ArtinAllFields.OperatorCalculus.tens g).cx.map f) n).hom
  map_zero' := by simp
  map_add' f f' := by simp [Functor.map_add, HomologicalComplex.homologyMap_add]

theorem act_apply (n : ℤ) (f : Q ⟶ Q) :
    act g n f = (HomologicalComplex.homologyMap ((ArtinAllFields.OperatorCalculus.tens g).cx.map f) n).hom := rfl

theorem act_id (n : ℤ) : act g n (𝟙 Q) = 1 := by
  simp [act_apply]
  rfl

theorem tensorComplex_map_smul (r : R) (f : Q ⟶ Q) :
    (ArtinAllFields.OperatorCalculus.tens g).cx.map (r • f) = g r • (ArtinAllFields.OperatorCalculus.tens g).cx.map f := by
  ext1 i
  exact (ArtinAllFields.OperatorCalculus.tens g).smul r (f.f i)

theorem act_smul (n : ℤ) (r : R) (f : Q ⟶ Q) : act g n (r • f) = g r • act g n f := by
  simp only [act_apply, tensorComplex_map_smul]
  exact congrArg ModuleCat.Hom.hom (ShortComplex.homologyMap_smul
    ((HomologicalComplex.shortComplexFunctor (ModuleCat K) (ComplexShape.up ℤ) n).map ((ArtinAllFields.OperatorCalculus.tens g).cx.map f)) (g r))

theorem act_comp (n : ℤ) (f f' : Q ⟶ Q) : act g n (f ≫ f') = act g n f' * act g n f := by
  simp only [act_apply, Functor.map_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem act_htpy (n : ℤ) {f f' : Q ⟶ Q} (h : ArtinAllFields.OperatorCalculus.Htpy f f') : act g n f = act g n f' :=
  congrArg ModuleCat.Hom.hom (((ArtinAllFields.OperatorCalculus.tens g).F.mapHomotopy h.some).homologyMap_eq n)

theorem act_commute (n : ℤ) {f f' : Q ⟶ Q} (h : ArtinAllFields.OperatorCalculus.Htpy (f ≫ f') (f' ≫ f)) :
    Commute (act g n f) (act g n f') := by
  have e := act_htpy g n h
  rw [act_comp, act_comp] at e
  exact e.symm

theorem homology_finite (hQ : FinFree Q) (n : ℤ) : Module.Finite K ((fib g Q).homology n) := by
  let := g.toAlgebra
  have := hQ.fin n
  have : Module.Finite K ((fib g Q).X n) := inferInstanceAs (Module.Finite K (TensorProduct R K (Q.X n)))
  have : Module.Finite K ((fib g Q).cycles n) :=
    FiniteDimensional.of_injective ((fib g Q).iCycles n).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective ((fib g Q).homologyπ n).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)

theorem homology_subsingleton {n : ℤ} (h : Subsingleton (Q.X n)) : Subsingleton ((fib g Q).homology n) := by
  let := g.toAlgebra
  have : Subsingleton ((fib g Q).X n) := inferInstanceAs (Subsingleton (TensorProduct R K (Q.X n)))
  have : Subsingleton ((fib g Q).cycles n) :=
    Function.Injective.subsingleton ((ModuleCat.mono_iff_injective ((fib g Q).iCycles n)).1 inferInstance)
  exact Function.Surjective.subsingleton ((ModuleCat.epi_iff_surjective ((fib g Q).homologyπ n)).1 inferInstance)

theorem iInf_finset {L M ι : Type} [Field L] [AddCommGroup M] [Module L M] [FiniteDimensional L M]
    (W : ι → Submodule L M) : ∃ F : Finset ι, F.inf W ≤ ⨅ a, W a := by
  classical
  obtain ⟨m, ⟨F, rfl⟩, hm⟩ := IsArtinian.set_has_minimal (Set.range fun F : Finset ι => F.inf W) ⟨_, ∅, rfl⟩
  refine ⟨F, le_iInf fun a => ?_⟩
  by_contra hn
  refine hm _ ⟨insert a F, rfl⟩ (lt_of_le_of_ne (Finset.inf_mono (Finset.subset_insert a F)) fun e => hn ?_)
  exact e.ge.trans (Finset.inf_le (Finset.mem_insert_self a F))

end ArtinAllFieldsProofs.InducedTowerSupport.Locus
