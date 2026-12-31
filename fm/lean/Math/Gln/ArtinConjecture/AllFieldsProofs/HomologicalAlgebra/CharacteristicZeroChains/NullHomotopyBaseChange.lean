import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open ArtinAllFields.EF

section nullBC
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {I M M' : Type}
  [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M] [AddCommGroup M'] [Module R' M'] [ArtinAllFields.Ch.DifferentialGrading M']

theorem s2NullBC_liftComm (e : DGBaseChange (algebraMap R R') M M') (a : I → Module.End R M)
    (a' : I → Module.End R' M') (ha : ∀ i z, e.η (a i z) = a' i (e.η z)) (u : FreeAlgebra R I) (z : M) :
    FreeAlgebra.lift R' a' (toAlg R R' I u) (e.η z) = e.η (FreeAlgebra.lift R a u z) := by
  induction u using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    simp only [AlgHom.commutes, IsScalarTower.algebraMap_apply R R' (FreeAlgebra R' I),
      Module.algebraMap_end_apply, LinearMap.map_smulₛₗ]
  | grade1 i => simp [toAlg, ha]
  | mul u v hu hv => simp only [map_mul, Module.End.mul_apply, hu, hv]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

theorem s2NullBC_homog (hM : ArtinAllFields.Ch.IsDifferentialGraded R M) (hM' : ArtinAllFields.Ch.IsDifferentialGraded R' M') (e : DGBaseChange (algebraMap R R') M M')
    (n : ℤ) (y : M') (hy : y ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M') n) :
    y ∈ Submodule.span R' (e.η '' (ArtinAllFields.Ch.DifferentialGrading.X (M := M) n : Set M)) := by
  obtain ⟨ι, b, b', hb⟩ := e.bc
  let _ := hM'.internal.chooseDecomposition
  let N : ℤ → Submodule R' M' := fun m => Submodule.span R' (e.η '' (ArtinAllFields.Ch.DifferentialGrading.X (M := M) m : Set M))
  let G : AddSubmonoid M' :=
    { carrier := {y | ∀ m, ((DirectSum.decompose (ArtinAllFields.Ch.DifferentialGrading.X (M := M')) y m : M') ∈ N m)}
      zero_mem' := fun m => by simp
      add_mem' := fun {x y} hx hy m => by
        simp only [DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add]
        exact (N m).add_mem (hx m) (hy m) }
  have hhom : ∀ (c : R') (m : ℤ), ∀ x ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) m, c • e.η x ∈ G := by
    intro c m x hx j
    have hm : c • e.η x ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M') m := hM'.smul_mem c (e.deg m x hx)
    by_cases hmj : m = j
    · subst hmj
      rw [DirectSum.decompose_of_mem_same _ hm]
      exact (N m).smul_mem c (Submodule.subset_span ⟨x, hx, rfl⟩)
    · rw [DirectSum.decompose_of_mem_ne _ hm hmj]
      exact (N j).zero_mem
  have hall : ∀ (c : R') (x : M), c • e.η x ∈ G := by
    intro c x
    let _ := hM.internal.chooseDecomposition
    rw [← DirectSum.sum_support_decompose (ArtinAllFields.Ch.DifferentialGrading.X (M := M)) x, map_sum, Finset.smul_sum]
    exact G.sum_mem fun i _ => hhom c i _ (SetLike.coe_mem _)
  have hyG : y ∈ G := by
    rw [← b'.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    refine G.sum_mem fun k _ => ?_
    rw [← hb k]
    exact hall _ _
  have h2 : ((DirectSum.decompose (ArtinAllFields.Ch.DifferentialGrading.X (M := M')) y n : M') ∈ N n) := hyG n
  rwa [DirectSum.decompose_of_mem_same _ hy] at h2

theorem s2NullBC_core (hM : ArtinAllFields.Ch.IsDifferentialGraded R M) (hM' : ArtinAllFields.Ch.IsDifferentialGraded R' M') (e : DGBaseChange (algebraMap R R') M M')
    (a : I → Module.End R M) (a' : I → Module.End R' M') (ha : ∀ i z, e.η (a i z) = a' i (e.η z))
    (u : FreeAlgebra R I) (k : ℤ) (hu : IsNullHomotopicAt (FreeAlgebra.lift R a u) k) :
    IsNullHomotopicAt (FreeAlgebra.lift R' a' (toAlg R R' I u)) k := by
  obtain ⟨h, hdeg, hid⟩ := hu
  obtain ⟨ι, b, b', hb⟩ := e.bc
  let h' : Module.End R' M' := b'.constr R' fun j => e.η (h (b j))
  have hh' : ∀ z, h' (e.η z) = e.η (h z) := by
    have hcomp : (h'.comp e.η : M →ₛₗ[algebraMap R R'] M') = e.η.comp h :=
      b.ext fun j => by simp [h', hb, Module.Basis.constr_basis]
    intro z
    exact LinearMap.congr_fun hcomp z
  refine ⟨h', ?_, ?_⟩
  · intro n z hz
    have hzN := s2NullBC_homog hM hM' e n z hz
    clear hz
    induction hzN using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hh']
      exact e.deg _ _ (hdeg n x hx)
    | zero => simp
    | add y w _ _ hy hw => rw [map_add]; exact add_mem hy hw
    | smul c y _ hy => rw [map_smul]; exact hM'.smul_mem c hy
  · intro z hz
    have hzN := s2NullBC_homog hM hM' e k z hz
    clear hz
    induction hzN using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      rw [s2NullBC_liftComm e a a' ha, hid x hx, map_add, ← e.d x, hh', hh', e.d]
    | zero => simp
    | add y w _ _ hy hw => simp only [map_add, hy, hw]; abel
    | smul c y _ hy => simp only [map_smul, hM'.d_smul, hy, smul_add]

end nullBC

theorem s2NullBC_holds : S2NullBC := by
  intro R R' _ _ _ I M M' _ _ _ _ _ _ hM hM' e a a' ha _ u k hu
  exact s2NullBC_core hM hM' e a a' ha u k hu

end ThetaMeasures.EfAuto.CharacteristicZeroChains
