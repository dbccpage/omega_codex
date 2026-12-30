import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_ext_mem₂ {V W : Place k F} (h : ∀ z : F, z ∈ V.1 ↔ z ∈ W.1) : V = W :=
  Subtype.ext (SetLike.ext h)

def placeComapRingEquiv₂ (φ : F ≃+* F) (hφ : ∀ s : k, φ (algebraMap k F s) ∈ Set.range (algebraMap k F)) (V : Place k F) :
    Place k F :=
  ⟨V.1.comap φ.toRingHom, fun s => by
    obtain ⟨s', h⟩ := hφ s
    show φ (algebraMap k F s) ∈ V.1
    rw [← h]; exact V.2.1 s', fun h => V.2.2 (top_unique fun z _ => by
      have : φ.symm z ∈ V.1.comap φ.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      simpa using this)⟩

theorem mem_placeComapRingEquiv_iff (φ : F ≃+* F) (hφ : ∀ s : k, φ (algebraMap k F s) ∈ Set.range (algebraMap k F))
    (V : Place k F) (z : F) : z ∈ (placeComapRingEquiv₂ φ hφ V).1 ↔ φ z ∈ V.1 := Iff.rfl

end

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M0 Mf : Type} [Field M0] [Algebra (RatFunc k) M0]
  [FiniteDimensional (RatFunc k) M0] [Algebra k M0] [IsScalarTower k (RatFunc k) M0] [Field Mf]
  [Algebra (RatFunc k) Mf] [FiniteDimensional (RatFunc k) Mf] [Algebra k Mf] [IsScalarTower k (RatFunc k) Mf]
  [Algebra M0 Mf] [FiniteDimensional M0 Mf] [IsScalarTower k M0 Mf]

variable (M0) in
def placeUnder₂ (V : Place k Mf) : Place k M0 :=
  ⟨V.1.comap (algebraMap M0 Mf), fun s => by
    show algebraMap M0 Mf (algebraMap k M0 s) ∈ V.1
    rw [← IsScalarTower.algebraMap_apply]; exact V.2.1 s, by
    obtain ⟨P, hP⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k M0 Mf).1 V
    rw [hP]; exact P.2.2⟩

theorem mem_place_restriction_iff (V : Place k Mf) (z : M0) : z ∈ (placeUnder₂ M0 V).1 ↔ algebraMap M0 Mf z ∈ V.1 := Iff.rfl

variable {H : Subgroup (RingAut Mf)} (hM : ∀ h ∈ H, ∀ z : M0, h (algebraMap M0 Mf z) = algebraMap M0 Mf z)
include hM

theorem place_restriction_eq_of_translate {V W : Place k Mf} {h : RingAut Mf} (hh : h ∈ H) (hVW : ∀ z, z ∈ V.1 ↔ h z ∈ W.1) :
    placeUnder₂ M0 V = placeUnder₂ M0 W :=
  place_ext_mem₂ fun z => (hVW (algebraMap M0 Mf z)).trans (by rw [hM h hh z]; rfl)

theorem placeUnder_eq_iff_exists_same_class (htr : ∀ V W : Place k Mf, placeUnder₂ M0 V = placeUnder₂ M0 W → ∃ h ∈ H, ∀ z, z ∈ V.1 ↔ h z ∈ W.1)
    {n' m : ℕ} {b : Fin n' → Place k Mf} {cb : Fin n' → Fin (m + 3)}
    (hcl : ∀ h ∈ H, ∀ i, ∃ j, cb j = cb i ∧ ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1)
    (hcl2 : ∀ i j, cb i = cb j → ∃ h ∈ H, ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1) (V : Place k Mf) (i : Fin n') :
    placeUnder₂ M0 V = placeUnder₂ M0 (b i) ↔ ∃ j, cb j = cb i ∧ V = b j := by
  constructor
  · intro hV
    obtain ⟨h, hh, hz⟩ := htr V (b i) hV
    obtain ⟨j, hj, hz'⟩ := hcl h⁻¹ (inv_mem hh) i
    refine ⟨j, hj, place_ext_mem₂ fun z => (hz z).trans ((hz' (h z)).trans ?_)⟩
    rw [show h⁻¹ (h z) = z from h.symm_apply_apply z]
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h, hh, hz⟩ := hcl2 j i hj
    exact place_restriction_eq_of_translate hM hh hz

end
end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
