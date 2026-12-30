import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.FormIndependence

noncomputable section

open Classical

namespace PadicSections.G.TwistFormPlaces

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.TwistIsomorphismOnConstants PadicSections.G.PlacePushforward PadicSections.G.FrobeniusTwistData PadicSections.G.FrobeniusPowerEquiv
  PadicSections.G.TwistFormGenerates PadicSections.G.TwistFormScalarAction

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
variable {p i : ℕ} [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing k p] [PerfectRing Ω p]
  {C C₁ : Cv k Ω} {Θ : C.F ≃+* C₁.F} {j : C.F →ₐ[Ω] C₁.F}

theorem twist_algebraMap_mem_place (H : FrobeniusTwistData₄ p i C C₁ Θ j) (W : C₁.CurvePlace₂) :
    ∀ c : Ω, Θ.symm.symm (algebraMap Ω C.F c) ∈ W.1 := by
  intro c
  rw [RingEquiv.symm_symm, twist_algebraMap_eq_iterateFrobeniusEquiv_symm H]
  exact W.2.1 _

theorem exists_sum_smul_mem_map_twist (H : FrobeniusTwistData₄ p i C C₁ Θ j) {L : Subfield k} {F : Subfield C.F}
    (hF : IsFormOver₂ C (Lpw p i L) F) :
    ∀ W : C₁.CurvePlace₂, C₁.IsRationalPointOver (k0 k k Ω) W → ∀ h ∈ C₁.FunctionSubfieldOver (k0 k k Ω), h ∈ W.1 →
      ∃ (n : ℕ) (c : Fin n → k) (f : Fin n → C₁.F), (∀ m, f m ∈ F.map Θ.toRingHom ∧ f m ∈ W.1) ∧
        h = ∑ m, c m • f m := by
  intro W hW h hh hhW
  set V : C.CurvePlace₂ := placeImage₂ Θ.symm W (twist_algebraMap_mem_place H W) with hV
  have hmemV : ∀ x : C.F, x ∈ V.1 ↔ Θ x ∈ W.1 := fun x => by
    rw [hV, mem_push, RingEquiv.symm_symm]
  have hk0 : ∀ a : Ω, a ∈ k0 k k Ω ↔ ∃ c : k, algebraMap k Ω c = a := fun a => AlgHom.mem_fieldRange
  have hPt : C.IsRationalPointOver (k0 k k Ω) V := by
    obtain ⟨⟨t, ht, htu⟩, hres⟩ := hW
    refine ⟨⟨Θ.symm t, (mem_rationalFunctionField_iff_twist_symm_mem H t).1 ht, ?_⟩, fun f hf hfV => ?_⟩
    · rw [hV, push_unif, RingEquiv.symm_symm, RingEquiv.apply_symm_apply]; exact htu
    · have hΘf : Θ f ∈ C₁.FunctionSubfieldOver (k0 k k Ω) := by rw [mem_rationalFunctionField_iff_twist_symm_mem H, RingEquiv.symm_apply_apply]; exact hf
      obtain ⟨a, ha, hlt⟩ := hres (Θ f) hΘf ((hmemV f).1 hfV)
      obtain ⟨c, rfl⟩ := (hk0 a).1 ha
      refine ⟨algebraMap k Ω (c ^ p ^ i), (hk0 _).2 ⟨_, rfl⟩, ?_⟩
      rw [hV, push_lt_one, RingEquiv.symm_symm, map_sub, twist_algebraMap_eq_iterateFrobeniusEquiv_symm H]
      have : (iterateFrobeniusEquiv Ω p i).symm (algebraMap k Ω (c ^ p ^ i)) = algebraMap k Ω c := by
        rw [map_pow, frob_symm_pow]
      rw [this]; exact hlt
  have hhs : Θ.symm h ∈ C.FunctionSubfieldOver (k0 k k Ω) := (mem_rationalFunctionField_iff_twist_symm_mem H h).1 hh
  have hhsV : Θ.symm h ∈ V.1 := by rw [hmemV, RingEquiv.apply_symm_apply]; exact hhW
  obtain ⟨n, c, f, hf, he⟩ := hF.2.2.2 V hPt _ hhs hhsV
  refine ⟨n, fun m => (iterateFrobeniusEquiv k p i).symm (c m), fun m => Θ (f m),
    fun m => ⟨Subfield.mem_map.2 ⟨f m, (hf m).1, rfl⟩, (hmemV _).1 (hf m).2⟩, ?_⟩
  have := congrArg Θ he
  rw [RingEquiv.apply_symm_apply, map_sum] at this
  rw [this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [th_smul H]

theorem fm_map_twist (H : FrobeniusTwistData₄ p i C C₁ Θ j) {L : Subfield k} {F : Subfield C.F}
    (hF : IsFormOver₂ C (Lpw p i L) F) : IsFormOver₂ C₁ L (F.map Θ.toRingHom) :=
  ⟨iF_le_map_twist H hF, closure_constants_union_map_twist_eq H hF, linearIndependent_of_mem_map_twist H hF, exists_sum_smul_mem_map_twist H hF⟩

end PadicSections.G.TwistFormPlaces
