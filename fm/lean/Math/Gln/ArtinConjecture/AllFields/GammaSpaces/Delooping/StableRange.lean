import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.HomologyTheory
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.TheoryDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (R : Type) [CommRing R]

theorem Reduced.iteratedDeloop {X : GSp} (h : Reduced X) (N : ℕ) : Reduced ((iteratedDeloop N).obj X) := by
  induction N with
  | zero => exact h
  | succ N ih => exact StableRange.reduced_T ih

theorem exists_raise_deloop : ∃ τ : ch R ⋙ StableRange.raise R ⟶ deloop ⋙ ch R, ∀ X, QuasiIso (τ.app X) := StableRange.exists_raise_T R

theorem exists_raises_iteratedDeloop (N : ℕ) : ∃ τ : ch R ⋙ StableRange.raises R N ⟶ iteratedDeloop N ⋙ ch R, ∀ X, QuasiIso (τ.app X) := 
  StableRange.exists_raises R _ (exists_raise_deloop R) N

theorem IsEqv.iteratedDeloop {X Y : GSp} {f : X ⟶ Y} (h : IsEqv R f) (N : ℕ) : IsEqv R ((iteratedDeloop N).map f) := by
  have (W : MorphismProperty GSp) (h : W f) (hT : ∀ {X Y} {f : X ⟶ Y}, W f → W (StableRange.T.map f)) : W ((GammaSpaceModel.iteratedDeloop N).map f) := by
    induction N with
    | zero => exact h
    | succ N ih => exact hT ih
  exact this (fun _ _ => IsEqv R) h (StableRange.isEqv_T R)

theorem exists_stableRange : ∃ σ : reducedChains R ⟶ ch R, ∀ N X i, i + 1 < 2 * N → QuasiIsoAt (σ.app ((iteratedDeloop N).obj X)) i := 
  (StableRange.exists_range R).imp fun _ h N X _ => h (StableRange.addBelow_iteratedDeloop R X N)

theorem isEqv_toDeloopSphere (N : ℕ) {X : GSp} (h : Reduced X) : IsEqv R (toDeloopSphere N h) := 
  StableRange.isEquivalence_of_smashAssembly R (.of_hasPushout _ _) _ (pushout.inl_desc _ _ (StableRange.smashAssembly_subcomplex h (SSet.boundary N)))

theorem Reduced.deloopSphere {X : GSp} (h : Reduced X) (N : ℕ) : Reduced ((deloopSphere N).obj X) := fun n => (h n).map
  ((X.obj n).mapIso (X := .nil) (Y := (StableRange.sm (SSet.boundary N)).obj n .nil)
    ⟨FinPt.null _ _, FinPt.null _ _, by simp, FinPt.hom_ext fun k => k.2.elim⟩).toEquiv.uniqueCongr

theorem exists_stableRangeS : ∃ σ : reducedChains R ⟶ ch R, (∀ X : GSp, (∀ n, StableRange.Lin (X.obj n)) → QuasiIso (σ.app X)) ∧
    ∀ N X i, i + 1 < 2 * N → QuasiIsoAt (σ.app ((deloopSphere N).obj X)) i := 
  (StableRange.exists_range R).imp fun _ h => ⟨fun _ hX => ⟨fun i => h (StableRange.addBelow_of_lin R hX (i + 2)) (by omega)⟩,
    fun N X _ _ => h ((StableRange.addBelow_zero R X).shift N) (by omega)⟩

theorem isIso_homology_assembly_deloopSphere {X : GSp} (h : Reduced X) {N i : ℕ} (h0 : i ≠ 0) (hi : i + 1 < 2 * N) :
    IsIso ((H R i).map (assembly.app ((deloopSphere N).obj X))) := 
  ((StableRange.addBelow_zero R X).shift N).isIso_homology_assembly_of_additive_below R (h.deloopSphere N) h0 (by omega)

theorem exists_stableTheory {p : ℕ} [Fact p.Prime] (h : Tr.HomologyTheory p) :
    ∃ E : StableTheory p, ∀ i, Nonempty (h.H i ≅ free ⋙ E.H i) := by
  obtain ⟨E⟩ := StableRange.nonempty_extension₂ h
  obtain ⟨S, e⟩ := E.exists_theory
  exact ⟨S, e ▸ E.free_iso⟩

theorem exists_stableRangeL : ∃ σ : reducedChains R ⟶ ch R, (∀ X : GSp, (∀ n, StableRange.Lin (X.obj n)) → QuasiIso (σ.app X)) ∧
    ∀ N X i, i + 1 < 2 * N → QuasiIsoAt (σ.app ((iteratedDeloop N).obj X)) i :=
  (StableRange.exists_range R).imp fun _ h => ⟨fun _ hX => ⟨fun i => h (StableRange.addBelow_of_lin R hX (i + 2)) (by omega)⟩,
    fun N X _ => h (StableRange.addBelow_iteratedDeloop R X N)⟩

end ArtinAllFields.GammaSpaceModel
