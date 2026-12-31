import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble
variable {p : ℕ} [Fact p.Prime]

theorem Tor.zpFinite {K : LimitField p} {S : Set (Place p)} (c : 𝔾 p) (hS : IsPrimeSet K S) :
    IsFiniteZpModule p (Tor K.toSubgroup c S) := by
  have : IsFiniteZpModule p (Cl K.toSubgroup S) := by
    refine ⟨Fact.out, inferInstance, inferInstance, inferInstance,
      fun U g => (Cl.exists_pow_mem U).imp fun _ h => h g, (Cl.fg hS).imp fun s h => ?_⟩
    exact dense_iff_closure_eq.2 (congrArg SetLike.coe h)
  exact .of_surjective (Tor.ofCl K.toSubgroup c S) Tor.ofCl_surjective

namespace R.Setting
variable (D : Setting p)

instance zpFinite_Γ : IsFiniteZpModule p D.Γ := Tor.zpFinite _ (isLevel_pPlaces _).toIsPrimeSet
theorem zpFinite_T {S : Set (Place p)} (hS : IsPrimeSet D.K S) : IsFiniteZpModule p (D.T S) := Tor.zpFinite _ hS

def θ₀ : D.W →* (MvPowerSeries (Fin D.d) (ZMod p))ˣ :=
  (Units.map (Iwasawa.coords (p := p) (ZMod p) (ContinuousMulEquiv.refl D.W)).toRingEquiv.toMonoidHom).comp
    (Iwasawa.univChar (ZMod p) D.W)

theorem coe_θ₀ (x : D.W) : (D.θ₀ x : MvPowerSeries (Fin D.d) (ZMod p)) =
    Iwasawa.coords (p := p) (ZMod p) (ContinuousMulEquiv.refl D.W) (Iwasawa.of (ZMod p) x) := rfl

theorem θ₀_single (i : Fin D.d) :
    (D.θ₀ (.ofAdd (Pi.single i 1)) : MvPowerSeries (Fin D.d) (ZMod p)) = 1 + MvPowerSeries.X i :=
  Iwasawa.coords_of_basis (p := p) (A := ZMod p) (ContinuousMulEquiv.refl D.W) i

abbrev V₀ : MatRep D.GK (ZMod p) (MvPowerSeries (Fin D.d) (ZMod p)) := D.V D.θ₀

end R.Setting
end ArtinSoluble
