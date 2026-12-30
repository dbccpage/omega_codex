import Gln.AnabelianGeometry.CoveringTowers.Action.ExistsGerbe
import Gln.AnabelianGeometry.CoveringTowers.Action.System

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem actionStep (h : Standing ρ X) : ActionStep ρ X := by
  intro hk V hV
  obtain ⟨𝒢, h𝒢⟩ := Action.exists_gerbe h hk hV
  have hfree (U : Cover X) := (𝒢.complex U).isFree
  obtain ⟨m, S, hS⟩ := 𝒢.exists_splitting h hk
  obtain ⟨m, rfl⟩ := hS.isUnit h hk
  obtain ⟨S', hS'⟩ := hS.exists_system h hk
  obtain ⟨τ, hτ⟩ : ∃ τ : ∀ U : Subgroup X.group, X.group → Iwasawa p (Layer U), ∀ (U : Cover X) n,
      τ U.subgroup n = Iwasawa.map p (IsFree.powerMap (↑m⁻¹ : ℤ_[p])) (V.interpolant U.subgroup n) := by
    classical
    exact ⟨fun U n => if _ : IsFree p (Layer U) then
      Iwasawa.map p (IsFree.powerMap (↑m⁻¹ : ℤ_[p])) (V.interpolant U n) else 0,
      fun U _ => by simp only [hfree U, ↓reduceDIte]⟩
  refine ⟨m, S', τ, fun U => ?_, fun U => ⟨_, IsFree.isPowerMap _, .of_forall fun n => ?_⟩⟩
  · obtain ⟨C, r, -, hC, hr, hn⟩ := h𝒢 U
    obtain ⟨θ, hθ, hlin, hact⟩ := hS' U
    have hm := (IsFree.isPowerMap (T := Layer U.subgroup) (↑m⁻¹ : ℤ_[p])).bijective
    filter_upwards [hS.eventually_eq h hk hC r hr fun n => (hn n).1,
      Large.mem_of_isOpen U.isOpen_normalizer] with n ⟨hnC, hSr⟩ hnU
    refine ⟨hnU, hlin.conj hm hθ (r ⟨n, hnC⟩), hθ.2.forall.2 fun v => ?_, ?_⟩
    · rw [hlin.conj_apply, hact, hSr]
    · rw [Crowell.hasTrace_iff, hlin.trace_eq hm hθ fun v => (hlin.conj_apply hm hθ _ v).symm,
        (Crowell.hasTrace_iff _).1 (hn _).2, hτ]
  · rw [hτ, Iwasawa.map_leftInverse fun x => ?_]
    rw [← IsFree.powerMap_mul, Units.mul_inv, IsFree.powerMap_one]

end MainClauses.AnabelianReciprocity.Tower
