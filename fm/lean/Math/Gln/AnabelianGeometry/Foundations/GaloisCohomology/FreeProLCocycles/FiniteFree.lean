import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.FreeOnGenerators
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.AdicModules

namespace PadicSections
namespace G
namespace CocyclesFiniteFree

open ApproximateCocycles

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {M : Type} [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M]

theorem free_finite (hPL : CgProL l D) {d : ℕ} {x : Fin d → D} (hx : CgFreeOn l x)
    (σ : Representation O D M)
    (hσ : ∀ c, ∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, ∀ v, σ u v - v ∈ J O M l c)
    (Z : Submodule O (D → M))
    (hZ : ∀ z, z ∈ Z ↔ (∀ g h, z (g * h) = z g + σ g (z h)) ∧
      ∀ c, ∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, z u ∈ J O M l c) :
    Module.Free O Z ∧ Module.Finite O Z := by
  have : ∀ c, Finite (M ⧸ J O M l c) := fun c => AdicFiniteModuleBasics.finite_quot l O M c
  have hH := AdicFiniteModuleBasics.hausdorff l O M
  have hP := AdicFiniteModuleBasics.precomplete l O M
  let ev : Z →ₗ[O] (Fin d → M) :=
    { toFun := fun z i => z.1 (x i)
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl }
  have hbij : Function.Bijective ev := by
    constructor
    · intro a b hab
      have ha := (hZ a.1).mp a.2
      have hb := (hZ b.1).mp b.2
      exact Subtype.ext (CocyclesFreeOnGenerators.uniq hx.1 σ l hH a.1 b.1 ha.1 hb.1 ha.2 hb.2
        (fun i => congrFun hab i))
    · intro f
      obtain ⟨z, hz1, hz2, hz3⟩ := CocyclesFreeOnGenerators.exists_cocycle_eq_on_generators l hPL hx σ hσ hH hP f
      exact ⟨⟨z, (hZ z).mpr ⟨hz1, hz2⟩⟩, funext hz3⟩
  let e := LinearEquiv.ofBijective ev hbij
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

end CocyclesFiniteFree
end G
end PadicSections
