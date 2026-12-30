import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaCharacterStatements

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative
theorem g0_holds : ProPGrothendieck.IR.G0 := by
  intro p _ Y G _ h U
  obtain ⟨O, hO, hk, ψ, c, n, w⟩ := h U
  refine ⟨O, hO, hk, ψ, c, n, fun W a b d => w W a b fun k ⟨⟨_, ⟨κ, m, rfl⟩, e⟩, f⟩ => d k ⟨⟨_, ⟨κ, ⟨m, ?_⟩, rfl⟩, e⟩, f⟩⟩
  have i : O.toSubgroup.FiniteIndex := ⟨by
    obtain ⟨r, o⟩ := Y.pro O
    exact o ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have z : ∀ l : Y.Q → ℤ_[p], IsHom p ⊤ l → (fun y => l (κ y)) = l := fun l o => funext fun y => by
    let t : Y.Q →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun y => ofAdd (l y)) fun u v => by rw [o.2 u trivial v trivial, ofAdd_add]
    have ct : Continuous t := continuous_ofAdd.comp (continuousOn_univ.1 o.1)
    obtain ⟨r, r0, -, s⟩ := Subgroup.exists_pow_mem_of_index_ne_zero i.1 y
    have := f (t.comp O.toSubgroup.subtype) (ct.comp continuous_subtype_val) ⟨_, s⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, e, Subgroup.subtype_apply, map_pow, map_pow, map_pow] at this
    have := congrArg toAdd this
    rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 r0.ne') this
  intro l l' o o'
  rw [z l o, z l' o', one_mul]
end ProPGrothendieck.IR
