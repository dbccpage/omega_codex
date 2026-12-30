import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.CharacterExtension

noncomputable section

namespace PadicSections.G.HeisenbergEndomorphismBasis
open PadicSections.G.ThetaVarieties PadicSections.G.HeisenbergRepresentation PadicSections.G.HeisenbergCommutatorScalar PadicSections.G.HeisenbergCharacterExtension

variable {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
  {e : G → G → kˣ} {T : G → V ≃ₗ[k] V}

def commutatorCharacter [Nontrivial V] (hy : Hy e T) (b : G) : Multiplicative G →* k :=
  (Units.coeHom k).comp (chi hy b)

theorem commutatorCharacter_injective [Nontrivial V] (hy : Hy e T) : Function.Injective (commutatorCharacter hy) := by
  intro b b' h
  apply chi_injective hy
  ext x
  have := congrArg (fun φ : Multiplicative G →* k => φ x) h
  exact this

theorem lin_indep [Nontrivial V] (hy : Hy e T) :
    LinearIndependent k (fun b : G => ((T b : V →ₗ[k] V) : Module.End k V)) := by
  have hD := (linearIndependent_monoidHom (Multiplicative G) k).comp (commutatorCharacter hy) (commutatorCharacter_injective hy)
  rw [linearIndependent_iff'] at hD ⊢
  intro s g hg b hb
  by_contra hne
  have key : ∀ (v : V) (f : Module.Dual k V), ∀ b ∈ s, g b * f (T b v) = 0 := by
    intro v f
    apply hD s (fun b => g b * f (T b v))
    funext x
    have h1 := congrArg (fun φ : Module.End k V => f ((T x.toAdd) (φ ((T x.toAdd).symm v)))) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_sum, map_smul,
      conj hy, smul_eq_mul, LinearMap.zero_apply, map_zero] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [commutatorCharacter, chi, MonoidHom.coe_comp, Units.coeHom_apply, Function.comp_apply,
      MonoidHom.coe_mk, OneHom.coe_mk]
    ring
  have hT : ∀ v : V, T b v = 0 := by
    intro v
    rw [← Module.forall_dual_apply_eq_zero_iff k]
    intro f
    exact (mul_eq_zero.mp (key v f b hb)).resolve_left hne
  obtain ⟨u, hu⟩ := ex_ne (V := V)
  apply hu
  have := hT ((T b).symm u)
  simpa using this

theorem span_top [Finite G] [FiniteDimensional k V] (hy : Hy e T) :
    Submodule.span k (Set.range fun b : G => ((T b : V →ₗ[k] V) : Module.End k V)) = ⊤ := by
  have := nontriv hy
  have : Fintype G := Fintype.ofFinite G
  apply (lin_indep hy).span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_linearMap, ← sq, hy.dim, Nat.card_eq_fintype_card]

end PadicSections.G.HeisenbergEndomorphismBasis
