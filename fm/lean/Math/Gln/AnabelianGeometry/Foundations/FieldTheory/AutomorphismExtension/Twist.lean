import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.QuotientFieldEquiv

noncomputable section

namespace PadicSections
namespace G

variable {A T Ω : Type} [CommRing A] [CommRing T] [Field Ω]

theorem pairListValue_eq_zero_iff_twist (iA : A →+* Ω) (iT : T →+* Ω) (si : A ≃+* A) (h : T ≃+* T)
    (hK : ∀ l, PairListValue iA iT l = 0 →
      PairListValue (iA.comp si.toRingHom) (iT.comp h.toRingHom) l = 0)
    (hK' : ∀ l, PairListValue iA iT l = 0 →
      PairListValue (iA.comp si.symm.toRingHom) (iT.comp h.symm.toRingHom) l = 0) (l : List (A × T)) :
    PairListValue iA iT l = 0 ↔ PairListValue (iA.comp si.toRingHom) (iT.comp h.toRingHom) l = 0 := by
  refine ⟨hK l, fun h0 => ?_⟩
  rw [← pairListValue_map] at h0
  have := hK' _ h0
  rw [← pairListValue_map, List.map_map] at this
  convert this using 2
  conv_lhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro p _
  simp

theorem pairListQuotientField_comp_ringEquiv (iA : A →+* Ω) (iT : T →+* Ω) (si : A ≃+* A) (h : T ≃+* T) :
    PairListQuotientField (iA.comp si.toRingHom) (iT.comp h.toRingHom) = PairListQuotientField iA iT := by
  ext x
  simp only [pairListQuotientField_mem_iff]
  constructor
  · rintro ⟨l, m, hm, rfl⟩
    refine ⟨l.map fun p => (si.toRingHom p.1, h.toRingHom p.2),
      m.map fun p => (si.toRingHom p.1, h.toRingHom p.2), ?_, ?_⟩
    · rw [pairListValue_map]; exact hm
    · rw [pairListValue_map, pairListValue_map]
  · rintro ⟨l, m, hm, rfl⟩
    have key : ∀ n : List (A × T), PairListValue iA iT n = PairListValue (iA.comp si.toRingHom)
        (iT.comp h.toRingHom) (n.map fun p => (si.symm.toRingHom p.1, h.symm.toRingHom p.2)) := by
      intro n
      rw [← pairListValue_map, List.map_map]
      congr 1
      conv_lhs => rw [← List.map_id n]
      apply List.map_congr_left
      intro p _
      simp
    exact ⟨_, _, by rw [← key m]; exact hm, by rw [← key l, ← key m]⟩

theorem exists_pairListQuotientField_twist (iA : A →+* Ω) (iT : T →+* Ω) (si : A ≃+* A) (h : T ≃+* T)
    (hK : ∀ l, PairListValue iA iT l = 0 →
      PairListValue (iA.comp si.toRingHom) (iT.comp h.toRingHom) l = 0)
    (hK' : ∀ l, PairListValue iA iT l = 0 →
      PairListValue (iA.comp si.symm.toRingHom) (iT.comp h.symm.toRingHom) l = 0) :
    ∃ Φ : PairListQuotientField iA iT ≃+* PairListQuotientField iA iT,
      (∀ (x : PairListQuotientField iA iT) (a : A), (x : Ω) = iA a → (Φ x : Ω) = iA (si a)) ∧
      (∀ (x : PairListQuotientField iA iT) (t : T), (x : Ω) = iT t → (Φ x : Ω) = iT (h t)) := by
  have hI := pairListValue_eq_zero_iff_twist iA iT si h hK hK'
  have e := pairListQuotientField_comp_ringEquiv iA iT si h
  let P := PairListQuotientEquiv hI
  have m1 : ∀ y : Ω, y ∈ PairListQuotientField (iA.comp si.toRingHom) (iT.comp h.toRingHom) →
      y ∈ PairListQuotientField iA iT := fun y hy => e ▸ hy
  have m2 : ∀ y : Ω, y ∈ PairListQuotientField iA iT →
      y ∈ PairListQuotientField (iA.comp si.toRingHom) (iT.comp h.toRingHom) := fun y hy => e ▸ hy
  refine ⟨{
    toFun := fun x => ⟨(P x : Ω), m1 _ (P x).2⟩
    invFun := fun y => ⟨(P.symm ⟨y, m2 _ y.2⟩ : Ω), (P.symm _).2⟩
    left_inv := fun x => by
      apply Subtype.ext
      simp only [Subtype.coe_eta, RingEquiv.symm_apply_apply]
    right_inv := fun y => by
      apply Subtype.ext
      simp only [Subtype.coe_eta, RingEquiv.apply_symm_apply]
    map_mul' := fun x y => by
      apply Subtype.ext
      simp only [map_mul, Subfield.coe_mul]
    map_add' := fun x y => by
      apply Subtype.ext
      simp only [map_add, Subfield.coe_add] }, ?_, ?_⟩
  · intro x a hx
    have hx' : x = ⟨_, pairListQuotientField_A iA iT a⟩ := Subtype.ext hx
    subst hx'
    exact pairListQuotientEquiv_A hI a
  · intro x t hx
    have hx' : x = ⟨_, pairListQuotientField_T iA iT t⟩ := Subtype.ext hx
    subst hx'
    exact pairListQuotientEquiv_T hI t

end G
end PadicSections
