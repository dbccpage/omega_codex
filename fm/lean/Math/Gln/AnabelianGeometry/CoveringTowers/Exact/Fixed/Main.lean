import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.CupPrimitive
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Main
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Cokernel
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Corestriction
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Integral

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem Fixed.infinite_fixed (h : Setting ρ Φ) {e : Φ.group} (he : IsGeneral ρ (Φ.proj e)) :
    {s : DualModule Φ | act e s = s}.Infinite := fun hfin => by
  obtain ⟨L, hL, _, η, hfix, hη⟩ := deepStep h e he ∅ {s : DualModule Φ | act e s = s}.ncard
  have := Set.ncard_le_ncard_of_injOn (s := .univ) (restrict hL ∘ₗ η)
    (fun a _ => (act_eq_self_iff _).2 fun x => hfix a ⟨x, hL x.2⟩)
    ((injective_iff_map_eq_zero _).2 fun a ha => by_contra fun h => (hη a h).1 ha).injOn hfin
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at this
  exact this.not_gt (Nat.lt_of_succ_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))

theorem fixedStep (h : Setting ρ Φ) : FixedStep ρ Φ := fun e he => by
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  have hfin (j : ℕ) (hj : j ≠ 0) := Fixed.hasFiniteCoinvariants_act (e := e ^ j) M fun k hk x hx =>
    eq_one_of_layerAction_pow_eq h.liesOver he (j := j * k) (by positivity) (by rwa [pow_mul])
  have hinf := Fixed.infinite_fixed h he
  refine ⟨Fixed.exists_avoids M (pow_one e ▸ hfin 1 one_ne_zero) hinf, fun W _ m hW => ?_⟩
  obtain ⟨ξ, hξ, hfix, hfree⟩ := Fixed.exists_fixed_characters (isProjective_derived_kernel Φ) hW hfin hinf m
  exact ⟨ξ, hξ, hfix, fun a ha z hz _ => hfree a ha z hz⟩

end MainClauses.AnabelianReciprocity.Tower.Exact
