import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.TrivialSpecialization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.ZeroSetInvariance
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.TranscendenceBound

noncomputable section

open Classical

namespace PadicSections.G.TranscendenceDegreeOfSums

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.TrivialSpecialisation

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem red_trivialSpecialisation₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X : T.M) : T.red trivialSpecialisation₂ X = X := by
  obtain ⟨L, hL, hfx⟩ := hT.o5h X
  exact (hT.o6a L hL X hfx).2 trivialSpecialisation₂ (ov_trivialSpecialisation L)

theorem self_mem {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (x : T.M) : cl T x ∈ Lc k T x :=
  ⟨trivialSpecialisation₂, ov_trivialSpecialisation _, by rw [red_trivialSpecialisation₂ hT]⟩

theorem Lc_nsmul (T : ThetaVarietyData K Ω) (m : ℕ) (z : T.M) : Lc k T (m • z) = (fun y => m • y) '' Lc k T z := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨cl T (T.red s z), ⟨s, hs, rfl⟩, by rw [map_nsmul]; rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by rw [map_nsmul]; rfl⟩

theorem Lc_add {p h : ℕ} {T : ThetaVarietyData K Ω} (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {t : T.M}
    (ht : T.IsFixedOverSubfield (k0 K k Ω) t) (z : T.M) : Lc k T (z + t) = (fun y => y + cl T t) '' Lc k T z := by
  have hred : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → T.red s t = t := fun s hs =>
    (hT.o6a _ (PadicSections.G.SectionZeroSetInvariance.cl_k0 hU) t ht).2 s hs
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨cl T (T.red s z), ⟨s, hs, rfl⟩, by rw [map_add, hred s hs]; rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by rw [map_add, hred s hs]; rfl⟩

theorem alg_up {L : Type} [Field L] [Algebra L Ω] {E₁ : IntermediateField K Ω} {F₁ : IntermediateField L Ω}
    (h : ∀ x ∈ E₁, x ∈ F₁) {a : Ω} (ha : IsAlgebraic E₁ a) : IsAlgebraic F₁ a := by
  let f : E₁ →+* F₁ :=
    { toFun := fun x => ⟨x, h x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra E₁ F₁ := f.toAlgebra
  haveI : IsScalarTower E₁ F₁ Ω := .of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap E₁ F₁) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun w : F₁ => (w : Ω)) hxy
    exact this
  exact ha.extendScalars hinj

variable (k) in
def td (T : ThetaVarietyData K Ω) (z : T.M) : Cardinal :=
  Algebra.trdeg (k0 K k Ω) (IntermediateField.adjoin (k0 K k Ω) (T.fl z : Set Ω))

theorem fieldOfDefinition_le_base_of_fixed {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {t : T.M}
    (ht : T.IsFixedOverSubfield (k0 K k Ω) t) : ∀ a ∈ T.fl t, a ∈ k0 K k Ω := by
  intro a ha
  refine ((PadicSections.G.Products₂.c0 p K k Ω hp hU).2.1 _ (PadicSections.G.SectionZeroSetInvariance.cl_k0 hU)).2 a (fun σ hσ => ?_)
  refine hT.o5f t σ ?_ a ha
  rw [ht σ hσ, sub_self]; exact T.Λ.zero_mem

theorem td_le_td_add_of_fx {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {t : T.M}
    (ht : T.IsFixedOverSubfield (k0 K k Ω) t) (z : T.M) : td k T z ≤ td k T (z + t) := by
  apply PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono
  rw [IntermediateField.adjoin_le_iff]
  intro a ha
  have h1 : T.fl z ≤ T.fl (z + t) ⊔ T.fl t := by
    have := hT.o5d (z + t) t
    rwa [add_sub_cancel_right] at this
  have h2 : T.fl (z + t) ⊔ T.fl t ≤
      (IntermediateField.adjoin (k0 K k Ω) (T.fl (z + t) : Set Ω)).restrictScalars K := by
    refine sup_le (fun b hb => (IntermediateField.mem_restrictScalars K).mpr
      (IntermediateField.subset_adjoin _ _ hb)) (fun b hb => (IntermediateField.mem_restrictScalars K).mpr ?_)
    have hb' : b ∈ k0 K k Ω := fieldOfDefinition_le_base_of_fixed hp hU hT ht b hb
    have h3 := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (k0 K k Ω) (T.fl (z + t) : Set Ω)) (⟨b, hb'⟩ : k0 K k Ω)
    rw [IntermediateField.algebraMap_apply] at h3
    exact h3
  exact h2 (h1 ha)

theorem td_le_td_nsmul_of_not_dvd {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : ¬ p ∣ m) (z : T.M) :
    td k T z ≤ td k T (m • z) := by
  apply PadicSections.G.ThetaVarieties.AdjoinTranscendenceDegreeBound.trdeg_le_of_alg
  intro a ha
  set F1 := IntermediateField.adjoin (k0 K k Ω) (T.fl (m • z) : Set Ω)
  have hle : IntermediateField.adjoin (k0 K k Ω) (T.fl z : Set Ω) ≤
      (algebraicClosure F1 Ω).restrictScalars (k0 K k Ω) := by
    rw [IntermediateField.adjoin_le_iff]
    intro b hb
    show b ∈ algebraicClosure F1 Ω
    rw [mem_algebraicClosure_iff]
    have hs := hT.o12 m hm z b hb
    have hal : IsAlgebraic (T.fl (m • z)) b := hs.isIntegral.isAlgebraic
    exact alg_up (fun x hx => IntermediateField.subset_adjoin _ _ hx) hal
  have := hle ha
  exact mem_algebraicClosure_iff.mp this

end PadicSections.G.TranscendenceDegreeOfSums
