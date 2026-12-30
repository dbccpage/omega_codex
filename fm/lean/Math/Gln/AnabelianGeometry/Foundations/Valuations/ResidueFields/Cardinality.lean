import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace ResidueFieldBelowCard

open B V IntegralClosureFractions IntegralClosureCenter

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

def incl (V : ValuationSubring F') : V.comap (algebraMap F F') →+* V :=
  ((algebraMap F F').comp (V.comap (algebraMap F F')).subtype).codRestrict V.toSubring
    (fun a => ValuationSubring.mem_comap.1 a.2)

@[simp] theorem incl_val (V : ValuationSubring F') (a : V.comap (algebraMap F F')) :
    ((incl V a : V) : F') = algebraMap F F' a := rfl

instance incl_local (V : ValuationSubring F') : IsLocalHom (incl (F := F) V) := by
  constructor
  intro a ha
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hb' : algebraMap F F' (a : F) * (b : F') = 1 := by
    have := congrArg (fun x : V => (x : F')) hb; simpa using this
  have ha0 : (a : F) ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at hb'; exact zero_ne_one hb'
  have hinv : (a : F)⁻¹ ∈ V.comap (algebraMap F F') := by
    rw [ValuationSubring.mem_comap, map_inv₀, inv_eq_of_mul_eq_one_right hb']; exact b.2
  refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : V.comap (algebraMap F F')) ?_
  apply Subtype.ext; simp [ha0]

theorem card_pow (V : ValuationSubring F') [Finite (IsLocalRing.ResidueField V)] :
    ∃ f : ℕ, Nat.card (IsLocalRing.ResidueField V) =
      Nat.card (IsLocalRing.ResidueField (V.comap (algebraMap F F'))) ^ f := by
  let φ := IsLocalRing.ResidueField.map (incl (F := F) V)
  letI : Algebra (IsLocalRing.ResidueField (V.comap (algebraMap F F'))) (IsLocalRing.ResidueField V) :=
    φ.toAlgebra
  have : Finite (IsLocalRing.ResidueField (V.comap (algebraMap F F'))) :=
    Finite.of_injective _ φ.injective
  have : Module.Finite (IsLocalRing.ResidueField (V.comap (algebraMap F F')))
      (IsLocalRing.ResidueField V) := Module.Finite.of_finite
  exact ⟨_, Module.natCard_eq_pow_finrank⟩

theorem comap_ne_top [Algebra.IsAlgebraic F F'] (W : ValuationSubring F') (hW : W ≠ ⊤) :
    W.comap (algebraMap F F') ≠ ⊤ := by
  intro htop
  apply hW
  rw [eq_top_iff]
  intro x _
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨p, hpm, hp⟩ := hx
  let e : F →+* (⊤ : ValuationSubring F) :=
    { toFun := fun a => ⟨a, trivial⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hxt : IsIntegral (⊤ : ValuationSubring F) x :=
    ⟨p.map e, hpm.map e, by rw [Polynomial.eval₂_map]; exact hp⟩
  exact int_mem ⊤ W htop hxt

end ResidueFieldBelowCard
end G
end PadicSections
