import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.MinimalModel.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.EF.Sh

theorem rankAt_of_fibre {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (Y : ArtinAllFields.OperatorCalculus.Cx R)
    (free : ∀ n, Module.Free R (Y.X n)) (bd : ∃ b : ℤ, ∀ n > b, Subsingleton (Y.X n)) (r : ℤ → ℕ)
    (fib : ∀ n, Module.Finite (ResidueField R) (((ArtinAllFields.OperatorCalculus.tens (residue R)).cx.obj Y).homology n) ∧
      Module.finrank (ResidueField R) (((ArtinAllFields.OperatorCalculus.tens (residue R)).cx.obj Y).homology n) ≤ r n) :
    ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id R) (𝟙 Y) n (r n) := by
  intro n
  have := free n
  have := free (n + 1)
  obtain ⟨a, b, s, t, h⟩ := ArtinAllFieldsProofs.ArtinianMinimalModel.key (δ := (Y.d (n - 1) n).hom) (d := (Y.d n (n + 1)).hom)
    (fun z => by simp [← LinearMap.comp_apply, ← ModuleCat.hom_comp]) (r n)
    (fun W hW hD => ArtinAllFieldsProofs.ArtinianMinimalModel.finite_of_homology Y n (r n) (fib n) W hW hD)
  refine ⟨1, isUnit_one, ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.ofHom s, ModuleCat.ofHom t, ?_⟩
  convert zero_mem (RingHom.ker (RingHom.id R) • (⊤ : Submodule R (Y.X n ⟶ Y.X n)))
  ext y
  have hy := h y
  simp only [one_smul, ModuleCat.hom_sub, LinearMap.sub_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
    LinearMap.id_apply, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  rw [hy, sub_self]

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
