import Gln.AnabelianGeometry.CoveringTowers.Traces.Stabilizer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {U U₀ : Subgroup E} {n : E}

def layerCentralizer (U : Subgroup E) : Subgroup E where
  carrier := {n | ∃ hn : n ∈ Subgroup.normalizer (U : Set E), Layer.act U ⟨n, hn⟩ = .id _}
  one_mem' := ⟨one_mem _, Layer.act_one⟩
  mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
    ⟨mul_mem ha hb, (Layer.act_mul ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [ha', hb']; rfl)⟩
  inv_mem' := fun {a} ⟨ha, ha'⟩ => ⟨inv_mem ha, by
    have := Layer.act_mul (U := U) ⟨a, ha⟩ ⟨a, ha⟩⁻¹
    rw [mul_inv_cancel, Layer.act_one, ha'] at this
    exact this.symm⟩

theorem mem_layerCentralizer : n ∈ layerCentralizer U ↔
    ∃ hn : n ∈ Subgroup.normalizer (U : Set E), Layer.act U ⟨n, hn⟩ = .id _ := Iff.rfl

theorem mem_layerCentralizer_iff_commutator : n ∈ layerCentralizer U ↔
    n ∈ Subgroup.normalizer (U : Set E) ∧ ∀ x ∈ U, n * x * n⁻¹ * x⁻¹ ∈ derived U 1 := by
  simp only [mem_layerCentralizer, Layer.act_eq_id_iff, exists_prop]

theorem le_layerCentralizer (U : Subgroup E) : U ≤ layerCentralizer U := fun _ hx =>
  ⟨Subgroup.le_normalizer hx, Layer.act_of_mem hx⟩

theorem layerCentralizer_le_characterStabilizer (χ : Layer U →* PadicAlgCl p) :
    layerCentralizer U ≤ characterStabilizer (χ.comp (Layer.mk U).toMonoidHom) := fun _ ⟨hn, h⟩ =>
  mem_characterStabilizer_layer_iff.2 ⟨hn, fun _ => by rw [h]; rfl⟩

theorem conj_mem_layerCentralizer (e : E) (he : ∀ x, x ∈ U ↔ e * x * e⁻¹ ∈ U₀)
    (hn : n ∈ layerCentralizer U) : e * n * e⁻¹ ∈ layerCentralizer U₀ := by
  obtain ⟨hn, h⟩ := hn
  refine ⟨fun x => ?_, ContinuousMonoidHom.ext fun x => ?_⟩
  · simpa [he, mul_assoc] using hn (e⁻¹ * x * e)
  · obtain ⟨x, rfl⟩ := (Layer.conjugateEquiv e he).surjective x
    refine .trans ?_ (congrArg (Layer.conjugateEquiv e he) (DFunLike.congr_fun h x))
    obtain ⟨x, rfl⟩ := Layer.mk_surjective U x
    simp [Layer.conjugateEquiv_apply, Layer.conjugate_mk, Layer.act_mk, mul_assoc]

end MainClauses.AnabelianReciprocity.Tower
