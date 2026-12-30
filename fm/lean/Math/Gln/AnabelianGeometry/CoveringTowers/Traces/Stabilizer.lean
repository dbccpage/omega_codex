import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] {U : Subgroup E} {χ : U →* PadicAlgCl p} {e : E}

theorem mem_characterStabilizer_iff : e ∈ characterStabilizer χ ↔
    ∃ he : e ∈ Subgroup.normalizer (U : Set E), ∀ x : U, χ ⟨e * x * e⁻¹, (he x).1 x.2⟩ = χ x := by
  have h₁ {x : E} (hx : x ∈ U) : Function.extend Subtype.val χ 0 x = χ ⟨x, hx⟩ :=
    Function.extend_val_apply hx
  have h₀ {x : E} : Function.extend Subtype.val χ 0 x = 0 ↔ x ∉ U :=
    ⟨fun h hx => ((Group.isUnit _).map χ).ne_zero ((h₁ hx).symm.trans h), Function.extend_val_apply'⟩
  refine ⟨fun h => ⟨fun x => not_iff_not.1 (h₀.symm.trans (h x ▸ h₀)), fun x => ?_⟩, fun ⟨he, h⟩ x => ?_⟩
  · rw [← h₁, h x, h₁ x.2]
  · by_cases hx : x ∈ U
    · rw [h₁ hx, h₁ ((he x).1 hx), h ⟨x, hx⟩]
    · rw [h₀.2 hx, h₀.2 (mt (he x).2 hx)]

theorem characterStabilizer_le_normalizer (χ : U →* PadicAlgCl p) :
    characterStabilizer χ ≤ Subgroup.normalizer (U : Set E) := fun _ h =>
  (mem_characterStabilizer_iff.1 h).1

theorem le_characterStabilizer (χ : U →* PadicAlgCl p) : U ≤ characterStabilizer χ := fun e he =>
  mem_characterStabilizer_iff.2 ⟨Subgroup.le_normalizer he, fun _ =>
    (isConj_iff_eq.1 (χ.map_isConj (isConj_iff.2 ⟨⟨e, he⟩, rfl⟩))).symm⟩

@[simp]
theorem characterStabilizer_one :
    characterStabilizer (1 : U →* PadicAlgCl p) = Subgroup.normalizer (U : Set E) :=
  (characterStabilizer_le_normalizer _).antisymm fun _ h => mem_characterStabilizer_iff.2 ⟨h, fun _ => rfl⟩

variable [TopologicalSpace E] [IsTopologicalGroup E]

theorem mem_characterStabilizer_layer_iff {χ : Layer U →* PadicAlgCl p} :
    e ∈ characterStabilizer (χ.comp (Layer.mk U).toMonoidHom) ↔
      ∃ he : e ∈ Subgroup.normalizer (U : Set E), ∀ x, χ (Layer.act U ⟨e, he⟩ x) = χ x := by
  simp only [mem_characterStabilizer_iff, (Layer.mk_surjective U).forall]
  rfl

theorem isOpen_characterStabilizer [CompactSpace E] [TotallyDisconnectedSpace E] {P : Subgroup E}
    [P.Normal] (hU : IsOpenIn U P) (hχ : IsOpen (χ.ker : Set U)) :
    IsOpen (characterStabilizer χ : Set E) := by
  obtain ⟨N, hN⟩ := ((IsOpenIn.map_subtype hχ).trans hU).exists_openNormal_commutator_le
  refine Subgroup.isOpen_mono (H₁ := N.toSubgroup ⊓ .normalizer (U : Set E))
    (fun e he => mem_characterStabilizer_iff.2 ⟨he.2, fun x => ?_⟩) (N.isOpen.inter hU.isOpen_normalizer)
  obtain ⟨y, hy : χ y = 1, hyx : y.1 = _⟩ := hN (Subgroup.commutator_mem_commutator he.1 (hU.le x.2))
  rw [← one_mul (χ x), ← hy, ← map_mul]
  exact congrArg χ (Subtype.ext (by simp [hyx, commutatorElement_def]))

end MainClauses.AnabelianReciprocity.Tower
