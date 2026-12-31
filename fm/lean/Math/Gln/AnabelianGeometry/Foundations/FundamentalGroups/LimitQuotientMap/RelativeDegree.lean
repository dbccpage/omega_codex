import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.DegreeInvariance

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

def SubfieldElementDegree (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (M : IntermediateField F E) (y : E) : ℕ :=
  letI : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  open Classical in if h : y ∈ M then functionDegree₂ K M ⟨y, h⟩ else 0

theorem subfieldElementDegree_aut (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (M : IntermediateField F E) (σ : M ≃ₐ[F] M) (z : M) :
    SubfieldElementDegree K F E M ((σ z : M) : E) = SubfieldElementDegree K F E M (z : E) := by
  unfold SubfieldElementDegree
  letI : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [dif_pos (σ z).2, dif_pos z.2]
  exact fdeg_aut_apply (σ.restrictScalars K) z

theorem ultraproduct_field_mk_eq_iff_eventually_eq {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, Field (R i)] (f g : ∀ i, R i) :
    mk U f = mk U g ↔ ∀ᶠ i in (U : Filter ℕ), f i = g i := by
  rw [Ideal.Quotient.eq]
  show (∀ᶠ i in (U : Filter ℕ), (f - g) i = 0) ↔ _
  simp [sub_eq_zero]

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

section
variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  (T : ∀ i, IntermediateField (L i) (A i)) (Hs : ∀ i, Subgroup Gal(T i/L i))
  {Sf As : Type} [Field Sf] [Field As] [Algebra Sf As] (Ts : IntermediateField Sf As)
  (Hst : Subgroup Gal(Ts/Sf)) (J : As →+* UP U A)

def FixedFieldImageEqGerms : Prop :=
  J '' {y : As | ∃ h : y ∈ Ts, (⟨y, h⟩ : Ts) ∈ fixedField Hst} =
    {x | ∃ yi : ∀ i, T i, (∀ᶠ i in (U : Filter ℕ), yi i ∈ fixedField (Hs i)) ∧
      (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), SubfieldElementDegree (k i) (L i) (T i) (fixedField (Hs i)) (yi i) ≤ N) ∧
      x = mk U (fun i => (yi i : A i))}

variable {T Hs Ts Hst J}

theorem fixedFieldGerm_fwd (hI : FixedFieldImageEqGerms (k := k) T Hs Ts Hst J) (y : fixedField Hst) :
    ∃ w : ∀ i, fixedField (Hs i), (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
      SubfieldElementDegree (k i) (L i) (T i) (fixedField (Hs i)) ((w i : T i)) ≤ N) ∧
      J ((y : Ts) : As) = mk U (fun i => (((w i : T i)) : A i)) := by
  have hy : J ((y : Ts) : As) ∈ J '' {y : As | ∃ h : y ∈ Ts, (⟨y, h⟩ : Ts) ∈ fixedField Hst} :=
    ⟨_, ⟨(y : Ts).2, y.2⟩, rfl⟩
  rw [hI] at hy
  obtain ⟨yi, hm, ⟨N, hN⟩, he⟩ := hy
  classical
  refine ⟨fun i => if h : yi i ∈ fixedField (Hs i) then ⟨yi i, h⟩ else 0, ⟨N, ?_⟩, ?_⟩
  · filter_upwards [hm, hN] with i h1 h2
    rw [dif_pos h1]; exact h2
  · rw [he, ultraproduct_field_mk_eq_iff_eventually_eq]
    filter_upwards [hm] with i h1
    rw [dif_pos h1]

theorem exists_preimage_of_bounded_germ (hI : FixedFieldImageEqGerms (k := k) T Hs Ts Hst J) (w : ∀ i, fixedField (Hs i))
    (hw : ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
      SubfieldElementDegree (k i) (L i) (T i) (fixedField (Hs i)) ((w i : T i)) ≤ N) :
    ∃ y : fixedField Hst, J ((y : Ts) : As) = mk U (fun i => (((w i : T i)) : A i)) := by
  have hx : mk U (fun i => (((w i : T i)) : A i)) ∈
      J '' {y : As | ∃ h : y ∈ Ts, (⟨y, h⟩ : Ts) ∈ fixedField Hst} := by
    rw [hI]
    exact ⟨fun i => (w i : T i), Filter.Eventually.of_forall fun i => (w i).2, hw, rfl⟩
  obtain ⟨y, ⟨h1, h2⟩, he⟩ := hx
  exact ⟨⟨⟨y, h1⟩, h2⟩, he⟩

theorem coe_ae {w v : ∀ i, fixedField (Hs i)}
    (h : mk U (fun i => (((w i : T i)) : A i)) = mk U (fun i => (((v i : T i)) : A i))) :
    ∀ᶠ i in (U : Filter ℕ), w i = v i := by
  rw [ultraproduct_field_mk_eq_iff_eventually_eq] at h
  filter_upwards [h] with i hi
  exact Subtype.ext (Subtype.ext hi)

theorem exists_action_of_fixedFieldImageEqGerms (hI : FixedFieldImageEqGerms (k := k) T Hs Ts Hst J) {Q : Type} [Group Q]
    (rho : ∀ i, Q →* Gal(fixedField (Hs i)/L i)) (q : Q) (y : fixedField Hst) :
    ∃ y' : fixedField Hst, ∀ v : ∀ i, fixedField (Hs i),
      J ((y : Ts) : As) = mk U (fun i => (((v i : T i)) : A i)) →
      J ((y' : Ts) : As) = mk U (fun i => ((((rho i q (v i) : fixedField (Hs i)) : T i)) : A i)) := by
  obtain ⟨w, ⟨N, hN⟩, hw⟩ := fixedFieldGerm_fwd hI y
  obtain ⟨y', hy'⟩ := exists_preimage_of_bounded_germ hI (fun i => rho i q (w i)) ⟨N, by
    filter_upwards [hN] with i hi
    rw [subfieldElementDegree_aut]; exact hi⟩
  refine ⟨y', fun v hv => ?_⟩
  rw [hy', ultraproduct_field_mk_eq_iff_eventually_eq]
  filter_upwards [coe_ae (hw.symm.trans hv)] with i hi
  rw [hi]

end

end UltralimitFunctionField
end G
end PadicSections
