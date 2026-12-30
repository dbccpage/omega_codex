import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaMap
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Convolution
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
namespace Side
variable {p N N₁ N₂ g : ℕ} [Fact p.Prime] [NeZero N] [NeZero N₁] [NeZero N₂] {K R R' W W' M : Type} [Field K] [NumberField K] [CommRing R] [CommRing R']
  [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] [AddCommGroup M] [Module R M] (X : Side p K)
  {S T : Set (Pl K)} {A A₀ : Set (Pos K)}

variable {X} {U U₁ U₂ : Subgroup (GA K N)} {Φ Φ' : Mat K N N → R} {c : Ker N N K R} {la la' : (Af K)ˣ → R} {π : Submodule R (GA K N → W)}
variable {Ψ Ψ' Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R W}

theorem IsZetaDatum.comp_conv (h : X.IsZetaDatum S U₁ U Φ c la) (hU : IsLevelSubgroup p U₂) {t e} (he : IsConv (R := R) S U U₂ t e) (C : X.Coef N R S) :
    X.zetaGen S U₁ U Φ c la (C.sys U) (C.sys U₁) ∘ₗ (C.sys U₂).map _ id (conv S U₂ e) =
      X.zetaGen S U₁ U₂ (fun y => ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), e x.out⁻¹ * Φ (x.out⁻¹.val * y)) c (fun x => la (x * t)) _ _ :=
  h.toZ'.comp_conv hU he ⟨C, none, by simp⟩

theorem IsZetaDatum.conv_comp (h : X.IsZetaDatum S U U₂ Φ c la) (hU : IsLevelSubgroup p U₁) {t e} (he : IsConv (R := R) S U₁ U t e) :
    NatHtpy (fun C : X.Coef N R S => (C.sys U).map (C.sys U₁) id (conv S U e) ∘ₗ X.zetaGen S U U₂ Φ c la (C.sys U₂) (C.sys U))
      fun _ => X.zetaGen S U₁ U₂ (fun y => ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), e x.out * Φ (y * x.out.val)) c (fun x => la (x * t)) _ _ :=
  (h.toZ'.conv_comp hU he).natHtpy

theorem hecke_zeta_nat (h : X.IsStdZ S c la) {v} (hv : v ∉ S) (i) :
    NatHtpy (fun C : X.Coef N R S => hecke v i (C.sys (cong p K N)) * X.zeta S c la _) fun _ => X.zeta S c la _ * hecke v i _ :=
  (h.toZ'.hecke_uniform hv i).natHtpy

theorem hecke_zeta (h : X.IsStdZ S c la) (lev : IsLev p T) (le : T ⊆ S) (k : X.IsOrd T Ψ) {v} (hv : v ∉ T) (i) :
    Htpy R 0 ⇑(hecke v i Ψ * X.zeta S c la Ψ) ⇑(X.zeta S c la Ψ * hecke v i Ψ) :=
  (h.toZ'.hecke_zeta lev le subset_rfl le k.toPair' hv i).1

theorem euler_nat (h : X.IsStdZ S c la) {v} (hv : v ∉ S) : NatHtpy (fun C : X.Coef N R S => X.zeta (insert v S) c la (C.sys (cong p K N)))
    fun _ => ∑ i ∈ Finset.range (N + 1), X.zeta S c (fun x => la (x * unif v ^ i)) _ * hecke v i _ :=
  (h.toZ'.euler_uniform hv).natHtpy

theorem euler (h : X.IsStdZ S c la) (k : X.IsOrd S Ψ) {v} (hv : v ∉ S) :
    Htpy R 0 (X.zeta (insert v S) c la Ψ) ⇑(∑ i ∈ Finset.range (N + 1), X.zeta S c (fun x => la (x * unif v ^ i)) Ψ * hecke v i Ψ) :=
  h.toZ'.euler k.toPair' hv

end ArtinAllFields.Cx.Side
