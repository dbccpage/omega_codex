import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.ChainData
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.CanonicalLift
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.CanonicalLift
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
open IntegralLifts SphereSpectrum.Pat
variable {p j : ℕ} [Fact p.Prime] {I J V : Type} [SmallCategory I] [SmallCategory J] {E : Cx (p ^ j) J} {N : Cx p J} {r : ∀ i, E.M i →+ N.M i}

theorem integral_of_isKan {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} {a : Lift X} {b : Lift Y} {f} {g : ∀ i, Y.M i → N.M i} (k : IsKan u X Y f) (s : Sph u a b 0 f)
    (hr : IsRed E N r) (hg : IsMap (𝟭 J) Y N 0 g) (h : Integral a (E.comap u) (N.comap u) (fun i => r (u.obj i)) fun i x => g _ (f i x)) :
    Integral b E N r g := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact GammaIntegralModel.of_univ (a := a) hr hg s (univ_of_isKan k N) h

variable [Stable p] {A : J → Type} [∀ i, AddCommGroup (A i)] [∀ i, Mean p (A i)] [∀ i, Module (ZMod p) (A i)] {η : ∀ i, List V → A i → E.M i}

theorem integral_fam {F : Fam p V A} {f : ∀ i, F.FamilyChains i → N.M i} (hr : IsRed E N r) (hf : IsMap (𝟭 _) F.cx N 0 f) (hη : TeichCo j F E η)
    (sq : ∀ i s, s ≠ [] → ∀ a ∈ F.sub i s, r i (η i s a) = f i (F.of i s a)) : Integral F.lift E N r f := by
  have s := F.aug_sph
  have t := F.inc_sph
  generalize F.lift = b at t
  generalize F.starLift = a at s t
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact int_fam (a := a) s t hr hf hη sq

theorem integral_canonicalLift {R Γ : Type} [CommRing R] [Group Γ] [∀ i, Module R (A i)] {Φ : ∀ i, Sys R Γ V (A i)} [∀ i, Module (ZMod p) (Φ i).Ch] (T : SystemDiagram p Φ)
    {f : ∀ i, (Φ i).Ch → N.M i} (hr : IsRed E N r) (hf : IsMap (𝟭 J) T.cx N 0 f) (hη : TeichCo j T.cover (E.comap T.base) fun x => η x.j)
    (sq : ∀ i s, ∀ a ∈ (Φ i).sub s, r i (η i s a) = f i ((Φ i).of s a)) : Integral (T.lift 1) E N r f := by
  have s := T.proj_sph 1
  rw [one_smul] at s
  exact integral_of_isKan T.isKan s hr hf <| integral_fam (isRed_comap hr _) (isMap_comap.2 (T.isKan.isMap.comp (n := 0) hf)) hη
    fun x s _ a m => (sq x.j s a m).trans (congrArg (f x.j) (T.proj_of m).symm)

omit [Fact p.Prime] [Stable p] in
theorem IntegralLifts.binom_pi {A M : Type} [AddCommGroup A] [Mean p A] [AddCommGroup M] {τ : A → M} (h : ∀ a b, τ (a + b) = binom p j a b τ) (a b : V → A) :
    τ ∘ (a + b) = binom p j a b (τ ∘ ·) := funext fun x =>
  (h _ _).trans ((map_binom (Pi.evalAddMonoidHom (fun _ => M) x) a b (τ ∘ ·)).trans (binom_comp (f := fun a : V → A => a x) (fun _ => rfl) τ a b)).symm

end ArtinAllFields.GammaSpaceModel
