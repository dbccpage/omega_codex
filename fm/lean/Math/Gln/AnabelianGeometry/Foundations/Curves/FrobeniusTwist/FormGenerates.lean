import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.TwistData

noncomputable section

open Classical

namespace PadicSections.G.TwistFormGenerates

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.TwistIsomorphismOnConstants PadicSections.G.PlacePushforward PadicSections.G.FrobeniusTwistData PadicSections.G.FrobeniusPowerEquiv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
variable {p i : ℕ} [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing k p] [PerfectRing Ω p]
  {C C₁ : Cv k Ω} {Θ : C.F ≃+* C₁.F} {j : C.F →ₐ[Ω] C₁.F}

theorem exists_eq_pow_of_mem_lpw {L : Subfield k} {c : k} (hc : c ∈ Lpw p i L) :
    ∃ d ∈ L, c = d ^ p ^ i := by
  rw [lpw_eq_map_iterateFrobenius] at hc
  obtain ⟨d, hd, rfl⟩ := Subfield.mem_map.1 hc
  exact ⟨d, hd, by rw [iterateFrobenius_def]⟩

theorem frob_symm_pow (R : Type) [Field R] [CharP R p] [PerfectRing R p] (d : R) :
    (iterateFrobeniusEquiv R p i).symm (d ^ p ^ i) = d := by
  have e : d ^ p ^ i = iterateFrobeniusEquiv R p i d := by
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [e, RingEquiv.symm_apply_apply]

theorem iF_le_map_twist (H : FrobeniusTwistData₄ p i C C₁ Θ j) {L : Subfield k} {F : Subfield C.F}
    (hF : IsFormOver₂ C (Lpw p i L) F) : iF C₁ L ≤ F.map Θ.toRingHom := by
  rintro _ hm
  obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hm
  refine Subfield.mem_map.2 ⟨algebraMap k C.F (c ^ p ^ i), hF.1 (Subfield.mem_map.2
    ⟨c ^ p ^ i, ?_, rfl⟩), ?_⟩
  · rw [lpw_eq_map_iterateFrobenius]; exact Subfield.mem_map.2 ⟨c, hc, by rw [iterateFrobenius_def]⟩
  · show Θ _ = _
    rw [th_k H, frob_symm_pow]

theorem closure_constants_union_map_twist_eq (H : FrobeniusTwistData₄ p i C C₁ Θ j) {L : Subfield k} {F : Subfield C.F}
    (hF : IsFormOver₂ C (Lpw p i L) F) :
    Subfield.closure ((algebraMap Ω C₁.F '' (k0 k k Ω : Set Ω)) ∪ ((F.map Θ.toRingHom : Subfield C₁.F) : Set C₁.F)) =
      C₁.FunctionSubfieldOver (k0 k k Ω) := by
  have hk0 : ∀ a : Ω, a ∈ k0 k k Ω ↔ ∃ c : k, algebraMap k Ω c = a := fun a => AlgHom.mem_fieldRange
  have himg : Θ.toRingHom '' ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (F : Set C.F)) =
      (algebraMap Ω C₁.F '' (k0 k k Ω : Set Ω)) ∪ ((F.map Θ.toRingHom : Subfield C₁.F) : Set C₁.F) := by
    rw [Set.image_union]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨c, rfl⟩ := (hk0 a).1 ha
      refine ⟨algebraMap k Ω ((iterateFrobeniusEquiv k p i).symm c), (hk0 _).2 ⟨_, rfl⟩, ?_⟩
      show _ = Θ _
      rw [← IsScalarTower.algebraMap_apply k Ω C.F, th_k H, IsScalarTower.algebraMap_apply k Ω C₁.F]
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := (hk0 a).1 ha
      refine ⟨algebraMap k C.F (c ^ p ^ i), ⟨algebraMap k Ω (c ^ p ^ i), (hk0 _).2 ⟨_, rfl⟩,
        (IsScalarTower.algebraMap_apply k Ω C.F _).symm⟩, ?_⟩
      show Θ _ = _
      rw [th_k H, frob_symm_pow, IsScalarTower.algebraMap_apply k Ω C₁.F]
  rw [← himg, ← RingHom.map_field_closure, hF.2.1]
  ext y
  rw [mem_rationalFunctionField_iff_twist_symm_mem H]
  constructor
  · rintro ⟨x, hx, rfl⟩
    show Θ.symm (Θ x) ∈ _
    rw [RingEquiv.symm_apply_apply]; exact hx
  · intro hy
    exact ⟨Θ.symm y, hy, Θ.apply_symm_apply y⟩

end PadicSections.G.TwistFormGenerates
