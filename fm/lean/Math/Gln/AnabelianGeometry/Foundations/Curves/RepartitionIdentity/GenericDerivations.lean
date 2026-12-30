import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.PolarPartOfLift
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.DerivationAtGenericPoint
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_generic_derivations_and_lifts (hKa0 : KodairaSpencerStatement) (hDe2 : DerivationStatementTwo) (hAv0 : LocalEquationProperties) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (C' : Cv K Ω)
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (hP : C'.IsGenericPointOver (k0 K k Ω) P) (X : C.Dv)
    (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (D : Ω → Ω) (δ : C.F → C.F) (x : C.F) (δ' : C'.F → C'.F)
    (hXb : X ∈ RationallySpannedDivisors C (C'.ptF ⊥ P)) (hD : DerOn (⊥ : IntermediateField K Ω).toSubfield D)
    (hLf : IsDerivationLiftToFunctions C ⊥ D δ) (hx : x ∈ C.FunctionSubfieldOver ⊥) (hKp : Δ.IsPolarPartOfDerivation ⊥ δ (Finsupp.single C.inf x))
    (hLf' : IsDerivationLiftToFunctions C' ⊥ D δ') (hA : IsForwardDifferentialMap k Δ Δ' P X A) (h : Δ.FormsWithBoundedPoles 0) (hh : (h : C.F) ∈ C.FunctionSubfieldOver ⊥) :
    ∃ (D' d' : Ω → Ω) (Λ Λ₀ : C.F → C.F),
      DerOn (C'.ptF ⊥ P).toSubfield D' ∧ DerOn (C'.ptF ⊥ P).toSubfield d' ∧
      (∀ g ∈ C'.FunctionSubfieldOver ⊥, D' (C'.vl P g) = C'.vl P (δ' g)) ∧
      (∀ g ∈ C'.FunctionSubfieldOver ⊥, d' (C'.vl P g) = C'.vl P (Δ'.dr g)) ∧
      IsDerivationLiftToFunctions C (C'.ptF ⊥ P) D' Λ ∧ IsDerivationLiftToFunctions C (C'.ptF ⊥ P) d' Λ₀ ∧ (∀ f ∈ C.FunctionSubfieldOver ⊥, Λ f = δ f) ∧
      (∀ f ∈ C.FunctionSubfieldOver ⊥, Λ₀ f = 0) ∧ Δ.IsPolarPartOfDerivation (C'.ptF ⊥ P) Λ (Finsupp.single C.inf x) ∧
      Δ.IsPolarPartOfDerivation (C'.ptF ⊥ P) Λ₀ (Finsupp.single C.inf 0) ∧
      ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧
      ∀ γ : C.CurvePlace₂ → C.F, IsLocalEquationFamilyOver C (C'.ptF ⊥ P) X γ →
        C'.vl P ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ.av Λ₀ 0 X γ h := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  set E := C'.ptF ⊥ P with hE
  have hdr' : ∀ L : IntermediateField K Ω, DerOn (C'.FunctionSubfieldOver L) Δ'.dr := fun L a ha b hb =>
    ⟨((hDe2 p K k Ω hp hU C' hC' Δ').2.2.2 L).2 a ha, map_add _ a b,
      by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩
  obtain ⟨D', hD'1, hD'2⟩ := exists_derOn_pointField_placeValue hp hU C' hC' P hP ⊥ bot_le δ' hLf'.1
  obtain ⟨d', hd'1, hd'2⟩ := exists_derOn_pointField_placeValue hp hU C' hC' P hP ⊥ bot_le Δ'.dr (hdr' ⊥)
  have halg : ∀ a ∈ (⊥ : IntermediateField K Ω), algebraMap Ω C'.F a ∈ C'.FunctionSubfieldOver ⊥ :=
    fun a ha => Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have hDD : ∀ a ∈ (⊥ : IntermediateField K Ω), D' a = D a := by
    intro a ha
    have := hD'2 _ (halg a ha)
    rw [PlaceValueLinearity.value_algebraMap₃, hLf'.2 a ha, PlaceValueLinearity.value_algebraMap₃] at this
    exact this
  have hdd0 : ∀ a ∈ (⊥ : IntermediateField K Ω), d' a = (0 : Ω → Ω) a := by
    intro a ha
    have := hd'2 _ (halg a ha)
    rw [PlaceValueLinearity.value_algebraMap₃, Derivation.map_algebraMap, ← map_zero (algebraMap Ω C'.F),
      PlaceValueLinearity.value_algebraMap₃] at this
    exact this
  have hLf0 : IsDerivationLiftToFunctions C ⊥ (0 : Ω → Ω) (0 : C.F → C.F) := by
    refine ⟨fun a _ b _ => ⟨zero_mem _, by simp, by simp⟩, fun a _ => by simp⟩
  obtain ⟨Λ, hΛ, hΛδ⟩ := exists_lift_extending_lift hKa0 hDe2 hp hU C hC Δ E D D' hD'1 hDD δ hLf
  obtain ⟨Λ₀, hΛ₀, hΛ₀0⟩ := exists_lift_extending_lift hKa0 hDe2 hp hU C hC Δ E 0 d' hd'1 hdd0 0 hLf0
  have hξ : ∀ V, (Finsupp.single C.inf x) V ∈ C.FunctionSubfieldOver ⊥ := fun V => by
    rw [Finsupp.single_apply]; split_ifs; exacts [hx, zero_mem _]
  have hξ0 : ∀ V, (Finsupp.single C.inf (0 : C.F)) V ∈ C.FunctionSubfieldOver ⊥ := fun V => by simp
  have hKpΛ := kp_of_lift_eq_on_FL_bot hKa0 hDe2 hp hU C hC Δ E D' hD'1 δ Λ _ hξ hKp hΛ hΛδ
  have hKp0 : Δ.IsPolarPartOfDerivation ⊥ (0 : C.F → C.F) (Finsupp.single C.inf 0) := fun V f _ _ => by simp
  have hKpΛ₀ := kp_of_lift_eq_on_FL_bot hKa0 hDe2 hp hU C hC Δ E d' hd'1 0 Λ₀ _ hξ0 hKp0 hΛ₀ (fun f hf => by simpa using hΛ₀0 f hf)
  obtain ⟨D₀, hD₀1, hD₀2⟩ := exists_derOn_pointField_placeValue hp hU C' hC' P hP (k0 K k Ω) le_rfl Δ'.dr (hdr' _)
  have hD₀0 : ∀ a ∈ (⊥ : IntermediateField K Ω), D₀ a = (0 : Ω → Ω) a := by
    intro a ha
    have := hD₀2 _ (FL_mono₂ C' bot_le (halg a ha))
    rw [PlaceValueLinearity.value_algebraMap₃, Derivation.map_algebraMap, ← map_zero (algebraMap Ω C'.F),
      PlaceValueLinearity.value_algebraMap₃] at this
    exact this
  obtain ⟨δ₀, hδ₀, hδ₀0⟩ := exists_lift_extending_lift hKa0 hDe2 hp hU C hC Δ (C'.ptF (k0 K k Ω) P) 0 D₀ hD₀1
    hD₀0 0 hLf0
  have ht₀ : Δ.t₀ ∈ C.FunctionSubfieldOver ⊥ := Subfield.subset_closure (Or.inl Δ.h₀)
  have hδ₀t : δ₀ Δ.t₀ = 0 := hδ₀0 _ ht₀
  have hEk : E ≤ C'.ptF (k0 K k Ω) P := ptF_mono C' P bot_le
  have hFLE : C.FunctionSubfieldOver E ≤ C.FunctionSubfieldOver (C'.ptF (k0 K k Ω) P) := FL_mono₂ C hEk
  have hLek : ∀ γ, IsLocalEquationFamilyOver C E X γ → IsLocalEquationFamilyOver C (C'.ptF (k0 K k Ω) P) X γ :=
    fun γ hγ V => ⟨hFLE (hγ V).1, (hγ V).2⟩
  have hhk : (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C bot_le hh
  have hregk : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hP
  have hGp : C'.IsGenericPointOver ⊥ P := ((genericValuesStatement_holds p K k Ω hp hU C' hC' ⊥).2 P).1.2
    (fun f hf => hregk f (FL_mono₂ C' bot_le hf))
  have hagree : ∀ f ∈ C.FunctionSubfieldOver E, δ₀ f = Λ₀ f := by
    have hεD : IsLeibnizOn (C.FunctionSubfieldOver E) (fun f => δ₀ f - Λ₀ f) := by
      intro a ha b hb
      refine ⟨?_, ?_⟩
      · simp only [(hδ₀.1 a (hFLE ha) b (hFLE hb)).2.1, (hΛ₀.1 a ha b hb).2.1]; ring
      · simp only [(hδ₀.1 a (hFLE ha) b (hFLE hb)).2.2, (hΛ₀.1 a ha b hb).2.2]; ring
    have hεE : ∀ a ∈ E, (fun f => δ₀ f - Λ₀ f) (algebraMap Ω C.F a) = 0 := by
      intro a ha
      show δ₀ (algebraMap Ω C.F a) - Λ₀ (algebraMap Ω C.F a) = 0
      rw [hδ₀.2 a (hEk ha), hΛ₀.2 a ha]
      obtain ⟨⟨g, ⟨hg, rfl⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C' hC' ⊥).2 P).2.1 hGp _ ha
      rw [hD₀2 g (FL_mono₂ C' bot_le hg), hd'2 g hg, sub_self]
    have hεt : (fun f => δ₀ f - Λ₀ f) Δ.t₀ = 0 := by
      show δ₀ Δ.t₀ - Λ₀ Δ.t₀ = 0
      simp [hδ₀t, hΛ₀0 _ ht₀]
    intro f hf
    exact sub_eq_zero.1 (leibnizOn_eq_zero_of_kills_parameter hp hU C hC Δ E _ hεD hεE hεt f hf)
  have hav : ∀ γ, IsLocalEquationFamilyOver C E X γ → Δ.av δ₀ 0 X γ h = Δ.av Λ₀ 0 X γ h := by
    intro γ hγ
    unfold CoordinateDerivation₂.av
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [hagree _ (hγ V).1]
  obtain ⟨γ₁, hγ₁⟩ := hAv0.1 p K k Ω hp hU C hC E X hXb
  have hA1 := hA D₀ δ₀ γ₁ hD₀2 hδ₀ hδ₀t (hLek γ₁ hγ₁) h hhk
  refine ⟨D', d', Λ, Λ₀, hD'1, hd'1, hD'2, hd'2, hΛ, hΛ₀, hΛδ, fun f hf => by simpa using hΛ₀0 f hf,
    hKpΛ, hKpΛ₀, hA1.1, fun γ hγ => ?_⟩
  rw [← hav γ hγ]
  exact (hA D₀ δ₀ γ hD₀2 hδ₀ hδ₀t (hLek γ hγ) h hhk).2

end PadicSections.G.Mv
