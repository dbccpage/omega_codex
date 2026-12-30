import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.LatticeShiftNonvanishing
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section C

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem specialization_value_unique {s : Sp Ω} {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  rw [← e1, ← e2]

variable (hGv : GenericValuesStatement) (hS0a : S0a) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
  (h0 : C.IsCurveModel) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 K k Ω) P) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
  (hL : IsAlgClosedFiniteTrdeg (k0 K k Ω)) {n : ℕ} (hn : 2 ≤ n) {N : ℕ} {ψ : Fin N → T.M → Ω}
  (hψS : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) n 0) (hψ0 : ∀ X, ∃ j, ψ j X ≠ 0) {y : T.M}
  {f : Fin N → Fin N → C.F} (hf : CoordinateFunctionData k C P ψ y f)

include hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf

theorem rg_div_of_family (j j1 : Fin N) :
    T.IsRationalPeriodicFunction (k0 K k Ω) (ψ j1) (fun X => ψ j X / ψ j1 X) :=
  (hS0b p K k Ω hp hU h T hT (k0 K k Ω) hL n 0 (ψ j) hn (fun τ _ => smul_zero τ) (hψS j)).2.2.2
    (ψ j1) (hψS j1)

theorem hasPlaceCoordinates_reduction (hJ8L : J8L) {V : C.CurvePlace₂} {X : T.M} (hX : HasPlaceCoordinates C ψ y f V X) {s : Sp Ω}
    {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hs : s.IsSpecializationOver (k0 K k Ω))
    (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) : HasPlaceCoordinates C ψ y f (rp V) (T.red s X) := by
  obtain ⟨j1, hj1⟩ := hψ0 (T.red s X)
  have h1X : ψ j1 X ≠ 0 := by
    intro hz
    exact hj1 ((hS0b p K k Ω hp hU h T hT (k0 K k Ω) hL n 0 (ψ j1) hn (fun τ _ => smul_zero τ)
      (hψS j1)).2.2.1 s X hs hz)
  obtain ⟨h1y, hr⟩ := hasPlaceCoordinates_change_chart hGv hp hU h0 hP hf hX h1X
  refine ⟨j1, h1y, hj1, fun j => ?_⟩
  have hto : s.SpecializesTo₂ (ψ j X / ψ j1 X) (ψ j (T.red s X) / ψ j1 (T.red s X)) :=
    (rg_div_of_family hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf j j1).2 s X hs hj1
  have hto' : s.SpecializesTo₂ (C.vl V (f j j1)) (ψ j (T.red s X) / ψ j1 (T.red s X)) := by
    have := hto; rw [show ψ j X / ψ j1 X = C.vl V (f j j1) from (hr j).2] at this; exact this
  have hJ := (hJ8L p K k Ω hp hU C h0 s u rd rp hs hR).2.2 (k0 K k Ω) hL hs (f j j1) (hf j j1 h1y).1 V
  have hmem : f j j1 ∈ (rp V).1 := hJ.1.2 ⟨(hr j).1, hto'.1⟩
  exact ⟨hmem, specialization_value_unique hto' (hJ.2 hmem)⟩

theorem hasPlaceCoordinates_galois {V : C.CurvePlace₂} {X : T.M} (hX : HasPlaceCoordinates C ψ y f V X) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) : HasPlaceCoordinates C ψ y f (C.gp σ V) (σ • X) := by
  obtain ⟨j0, h0y, h0X, hj⟩ := hX
  have h0σ := section_galois_smul_ne_zero hS0a hp hU hT hL hn (hψS j0) σ hσ h0X
  refine ⟨j0, h0y, h0σ, fun j => ?_⟩
  have hfix := lift_fixes_base_functions h0 σ hσ (f j j0) (hf j j0 h0y).1
  have hRg := ((rg_div_of_family hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf j j0).1 X h0X).2.2 σ hσ
  have hl := h0.2.2.2.2.2.2.1 σ
  have hv := placeValue_gp_lift C σ hl V (f j j0)
  rw [hfix] at hv
  refine ⟨?_, ?_⟩
  · show f j j0 ∈ (B.HPlace.push (C.lift σ) V).1
    simp only [B.HPlace.push, ValuationSubring.mem_comap]
    have e : (C.lift σ).σ.symm (f j j0) = f j j0 := by
      rw [RingEquiv.symm_apply_eq, hfix]
    change (C.lift σ).σ.symm (f j j0) ∈ V.1
    rw [e]; exact (hj j).1
  · have e : ψ j (σ • X) / ψ j0 (σ • X) = σ (ψ j X / ψ j0 X) := hRg
    rw [e, (hj j).2, hv]

theorem hasPlaceCoordinates_add_lattice {V : C.CurvePlace₂} {X l : T.M} (hX : HasPlaceCoordinates C ψ y f V X) (hl : l ∈ T.Λ) :
    HasPlaceCoordinates C ψ y f V (X + l) := by
  obtain ⟨j0, h0y, h0X, hj⟩ := hX
  refine ⟨j0, h0y, section_add_lattice_ne_zero hS0a hp hU hT hL hn (hψS j0) hl h0X, fun j => ⟨(hj j).1, ?_⟩⟩
  have e : ψ j (X + l) / ψ j0 (X + l) = ψ j X / ψ j0 X :=
    ((rg_div_of_family hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf j j0).1 X h0X).2.1 l hl
  rw [e, (hj j).2]

theorem hasPlaceCoordinates_basePoint : HasPlaceCoordinates C ψ y f P y := by
  obtain ⟨j0, h0y⟩ := hψ0 y
  have hin := ((hGv p K k Ω hp hU C h0 (k0 K k Ω)).2 P).1.1 hP
  exact ⟨j0, h0y, h0y, fun j => ⟨hin _ (hf j j0 h0y).1, (hf j j0 h0y).2.symm⟩⟩

end C

end PadicSections.G.Mv
