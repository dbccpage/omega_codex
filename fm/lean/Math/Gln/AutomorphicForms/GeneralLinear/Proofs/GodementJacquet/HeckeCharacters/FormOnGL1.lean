import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GLOneFormFromCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Hk GeneralLinearForms.Proofs₂.HeckeCharacterExistence

variable {K : Type} [Field K] [NumberField K]

theorem form_char (hV : ExistsFormOfUnramifiedCharacter) (π : Pl K → 𝓞 K) (π0 : ∀ v, π v ≠ 0)
    (hπ : ∀ v, v.asIdeal ^ classNumber K = Ideal.span {π v}) (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ)
    (hu : ∀ u : (𝓞 K)ˣ, ac m t ((u : 𝓞 K) : K) = 1) :
    ∃ f : Form K, ∀ v, Sat v f.φ {ac m t ((π v : 𝓞 K) : K)} := by
  have c0 : ∀ {x : 𝓞 K}, x ≠ 0 → (x : K) ≠ 0 := fun h => RingOfIntegers.coe_ne_zero_iff.2 h
  have hm : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → ac m t ((x * y : 𝓞 K) : K) = ac m t (x : K) * ac m t (y : K) :=
    fun x y a b => by
      rw [show ((x * y : 𝓞 K) : K) = (x : K) * y from map_mul (algebraMap (𝓞 K) K) x y]
      exact ac_mul _ _ (c0 a) (c0 b)
  have hp : ∀ γ : 𝓞 K, γ ≠ 0 → ∏ᶠ v : Pl K, ac m t ((π v : 𝓞 K) : K) ^ multiplicity v.asIdeal (Ideal.span {γ}) =
      ac (classNumber K • m) (classNumber K • t) ((γ : 𝓞 K) : K) := fun γ hγ =>
    (pf (fun x : 𝓞 K => ac m t (x : K)) hm hu π π0 _ hπ γ hγ).trans (ac_smul _ _ (c0 hγ) _).symm
  exact hV K (fun v => ac m t ((π v : 𝓞 K) : K)) (classNumber K • m) (classNumber K • t)
    (fun v => ac_norm _ _ (c0 (π0 v))) hp

end GeneralLinearForms.GodementJacquet.GLOneFormFromCharacter
