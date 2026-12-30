import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.Main
namespace ArtinAllFields.Tr
open CategoryTheory AlgebraicTopology IsLocalRing
open scoped TensorProduct

theorem lef_cyclic_shift_eq {W : Type} [CommRing W] [IsDomain W] [CharZero W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    {M N : SimplicialObject (ModuleCat.{0} W)} [∀ m, Module.Free W (M.obj m)] (hM : FiniteCoh ((alternatingFaceMapComplex _).obj M))
    {r : ℕ} (e : ∀ m, (⨂[W] _ : Fin (r + 1), M.obj m) ≃ₗ[W] N.obj m)
    (he : ∀ m m' (φ : m ⟶ m') (x : Fin (r + 1) → M.obj m), N.map φ (e m (⨂ₜ[W] i, x i)) = e m' (⨂ₜ[W] i, M.map φ (x i)))
    (f : M ⟶ M) (F : N ⟶ N) (hF : ∀ m (x : Fin (r + 1) → M.obj m),
      F.app m (e m (⨂ₜ[W] i, x i)) = e m (⨂ₜ[W] i, if i = Fin.last r then f.app m (x 0) else x (i + 1))) :
    FiniteCoh ((alternatingFaceMapComplex _).obj N) ∧
      lefschetzNumber ((alternatingFaceMapComplex _).map F) = lefschetzNumber ((alternatingFaceMapComplex _).map f) :=
  ArtinAllFieldsProofs.DoldKanSimplicialTraces.finiteCoh_and_lefschetz_shift_eq hM e he f F hF

end ArtinAllFields.Tr
