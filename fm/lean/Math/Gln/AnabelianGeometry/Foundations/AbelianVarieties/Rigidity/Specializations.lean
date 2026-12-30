import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

open Classical

namespace PadicSections.G.RigiditySpecializations

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem To_mul {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  refine ⟨s.w.mul_mem _ _ ha ha', ?_⟩
  rw [← map_mul]
  rfl

theorem To_unique {s : Sp Ω} {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  rfl

theorem pole (hSp0 : RingHomExtendsToSpecialization) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (t : Ω) (ht : t ∉ L) :
    ∃ s : Sp Ω, s.IsSpecializationOver L ∧ s.SpecializesTo₂ t 0 := by
  have : IsAlgClosed L := hL.1
  have htr : Transcendental L t := by
    intro hal
    apply ht
    have hi : IsIntegral L t := hal.isIntegral
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hi)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one L t h1
    rw [← hc]; exact c.2
  have hinj : Function.Injective (Polynomial.aeval (R := L) t) :=
    (transcendental_iff_injective).1 htr
  let e := AlgEquiv.ofInjective (Polynomial.aeval (R := L) t) hinj
  let S := (Polynomial.aeval (R := L) t).range
  let R : Subring Ω := S.toSubring
  let ι : R →+* S :=
    { toFun := fun a => ⟨a.1, a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let φ : S →+* Ω :=
    (algebraMap L Ω).comp ((Polynomial.evalRingHom (0 : L)).comp (e.symm : S ≃+* Polynomial L).toRingHom)
  let τ : R →+* Ω := φ.comp ι
  have hτ : ∀ (a : R) (P : Polynomial L), Polynomial.aeval t P = a.1 → τ a = algebraMap L Ω (P.eval 0) := by
    intro a P hP
    have he : e.symm (ι a) = P := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      simp [e, ι, hP]
    show algebraMap L Ω ((e.symm (ι a)).eval 0) = _
    rw [he]
  obtain ⟨s, hs1, -⟩ := hSp0 Ω R L.toSubfield τ (by exact hL.1) (by
    intro a
    show φ (ι a) ∈ L
    exact (((Polynomial.evalRingHom (0 : L)).comp (e.symm : S ≃+* Polynomial L).toRingHom) (ι a)).2)
  refine ⟨s, ?_, ?_⟩
  · intro c hc
    have hcR : c ∈ R := ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
    have h1 := hs1 ⟨c, hcR⟩
    rw [hτ ⟨c, hcR⟩ (Polynomial.C ⟨c, hc⟩) (by simp)] at h1
    simpa using h1
  · have htR : t ∈ R := ⟨Polynomial.X, by simp⟩
    have h1 := hs1 ⟨t, htR⟩
    rw [hτ ⟨t, htR⟩ Polynomial.X (by simp)] at h1
    simpa using h1

end PadicSections.G.RigiditySpecializations
