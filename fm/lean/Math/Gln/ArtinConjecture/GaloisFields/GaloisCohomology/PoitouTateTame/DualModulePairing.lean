import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.PlacesAbovePAndQ
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Pontryagin
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Newton
open scoped Pointwise NumberField
noncomputable section
namespace ArtinGaloisProofs.TamePoitouTateDuality
open ArtinSoluble ArtinSoluble.PoitouTate₃

variable {p : ℕ} [hp : Fact p.Prime] {X : Type} [AddCommGroup X]

def dual (p m : ℕ) [Fact p.Prime] (a : G → X →+ X) (g : G) : (X →+ ZMod (p ^ m)) →+ (X →+ ZMod (p ^ m)) where
  toFun y := epm p m g • y.comp (a g⁻¹)
  map_zero' := by simp
  map_add' y y' := by simp [AddMonoidHom.add_comp, smul_add]

theorem dual_apply (m : ℕ) (a : G → X →+ X) (g : G) (y : X →+ ZMod (p ^ m)) (x : X) :
    dual p m a g y x = epm p m g * y (a g⁻¹ x) := by
  simp [dual, smul_eq_mul]

def pair (p m : ℕ) (X : Type) [AddCommGroup X] : X →+ (X →+ ZMod (p ^ m)) →+ ZMod (p ^ m) := (AddMonoidHom.id _).flip

theorem pair_apply (m : ℕ) (x : X) (y : X →+ ZMod (p ^ m)) : pair p m X x y = y x := rfl

theorem cyclotomicMod_one (m : ℕ) : epm p m 1 = 1 := ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix (Gal _).one_mem

section
variable (m : ℕ) (U : Subgroup G) (K : OpenNormalSubgroup G) (a : G → X →+ X)
  (ha1 : ∀ x, a 1 x = x) (hamul : ∀ g ∈ U, ∀ h ∈ U, ∀ x, a (g * h) x = a g (a h x))
  (haK : ∀ g ∈ U, ∀ k ∈ K, a (g * k) = a g) (hKU : ∀ k ∈ K, k ∈ U) (hKe : ∀ k ∈ K, epm p m k = 1)
include haK

theorem a_fac : ∀ g ∈ U, ∀ k ∈ U ⊓ K.toSubgroup, a (g * k) = a g := fun g hg k hk => haK g hg k hk.2

theorem rho_eq {g : G} (hg : g ∈ U) : ext1 U K.toSubgroup a g = a g := ext1_eq (a_fac U K a haK) hg

include hKe
theorem dual_fac : ∀ g ∈ U, ∀ k ∈ U ⊓ K.toSubgroup, dual p m a (g * k) = dual p m a g := by
  intro g hg k hk
  ext y x
  rw [dual_apply, dual_apply, ArtinGaloisProofs.FiniteOrderAnnihilation.cyclotomicCharModPow_mul, hKe k hk.2, mul_one]
  have e : (g * k)⁻¹ = g⁻¹ * (g * k⁻¹ * g⁻¹) := by group
  rw [e, haK _ (U.inv_mem hg) _ (K.isNormal'.conj_mem _ (K.inv_mem hk.2) g)]

theorem rho'_eq {g : G} (hg : g ∈ U) : ext1 U K.toSubgroup (dual p m a) g = dual p m a g :=
  ext1_eq (dual_fac m U K a haK hKe) hg

variable [Finite X] (hX : ∀ x : X, p ^ m • x = 0)
include ha1 hamul hX

theorem isDual : IsDual (ratCyclotomicCharacter p) U (ext1 U K.toSubgroup a) (ext1 U K.toSubgroup (dual p m a)) (pair p m X) := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hinv : ∀ g ∈ U, ∀ x, a g⁻¹ (a g x) = x := fun g hg x => by
    rw [← hamul _ (U.inv_mem hg) _ hg, inv_mul_cancel, ha1]
  refine ⟨⟨inferInstance, ⟨m, hX⟩, ⟨K, ext1_fac (a_fac U K a haK)⟩, ⟨fun x => by rw [rho_eq U K a haK U.one_mem, ha1],
    fun g hg h hh x => by rw [rho_eq U K a haK (U.mul_mem hg hh), rho_eq U K a haK hg, rho_eq U K a haK hh, hamul g hg h hh]⟩⟩,
    ⟨DFunLike.finite _, ⟨m, fun y => ?_⟩, ⟨K, ext1_fac (dual_fac m U K a haK hKe)⟩, ⟨fun y => ?_, fun g hg h hh y => ?_⟩⟩,
    IsTorsionKilledByPow.zmod m, inferInstance, fun g hg x y => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · ext x
    simp [AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  · rw [rho'_eq m U K a haK hKe U.one_mem]
    ext x
    rw [dual_apply, cyclotomicMod_one, one_mul, inv_one, ha1]
  · rw [rho'_eq m U K a haK hKe (U.mul_mem hg hh), rho'_eq m U K a haK hKe hg, rho'_eq m U K a haK hKe hh]
    ext x
    rw [dual_apply, dual_apply, dual_apply, ArtinGaloisProofs.FiniteOrderAnnihilation.cyclotomicCharModPow_mul, mul_inv_rev, hamul _ (U.inv_mem hh) _ (U.inv_mem hg), mul_assoc]
  · rw [pair_apply, pair_apply, rho'_eq m U K a haK hKe hg, rho_eq U K a haK hg, dual_apply, hinv g hg, tw, pmul_zmod]
    rfl
  · exact eq_zero_of_hom hX x hx
  · ext x
    exact hy x

end
end ArtinGaloisProofs.TamePoitouTateDuality
