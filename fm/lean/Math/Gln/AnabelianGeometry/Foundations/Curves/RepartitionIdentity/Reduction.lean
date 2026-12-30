import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.Lemmas

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem repartitionIdentity_of_regularLiftIdentity (hKa0 : KodairaSpencerStatement) (hSrP : SrP) (hRs : ResidueStatement) (hDe2 : DerivationStatementTwo) (hCore : RegularLiftIdentity) : RepartitionIdentity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X A Bm D ks ks' hGX hXb hD hKs hKs' hA hBm
  obtain ⟨δ, x, hx, hLf, hKp⟩ := (hKa0 p K k Ω hp hU C hC Δ ⊥ D hD).1
  obtain ⟨δ', x', hx', hLf', hKp'⟩ := (hKa0 p K k Ω hp hU C' hC' Δ' ⊥ D hD).1
  have hks : ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = Δ.pr (Finsupp.single C.inf x) q :=
    fun q hq => (hKs δ _ hLf hKp q hq).symm
  have hks' : ∀ q ∈ B.LSp (2 • Δ'.K₀), ks' q = Δ'.pr (Finsupp.single C'.inf x') q :=
    fun q hq => (hKs' δ' _ hLf' hKp' q hq).symm
  have hm2 : ∀ {a b : C.F}, a ∈ Δ.FormsWithBoundedPoles 0 → b ∈ Δ.FormsWithBoundedPoles 0 → a * b ∈ B.LSp (2 • Δ.K₀) := by
    intro a b ha hb
    have := PadicSections.G.RiemannRochSpaceMul.riemannRochSpace_mul_mem ha hb
    simpa [CoordinateDerivation₂.FormsWithBoundedPoles, two_nsmul] using this
  have hm2' : ∀ {a b : C'.F}, a ∈ Δ'.FormsWithBoundedPoles 0 → b ∈ Δ'.FormsWithBoundedPoles 0 → a * b ∈ B.LSp (2 • Δ'.K₀) := by
    intro a b ha hb
    have := PadicSections.G.RiemannRochSpaceMul.riemannRochSpace_mul_mem ha hb
    simpa [CoordinateDerivation₂.FormsWithBoundedPoles, two_nsmul] using this
  have hPt : C.IsRationalPointOver (k0 K k Ω) C.inf :=
    (placeDivisorSecondStatement_holds p K k Ω hp hU C hC (k0 K k Ω) C.inf).2 fun f hf hfV =>
      (bot_le : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω)
        ((placeDivisorSecondStatement_holds p K k Ω hp hU C hC ⊥ C.inf).1 hC.2.2.2.2.2.2.2.1 f hf hfV)
  have key : ∀ (h : Δ.FormsWithBoundedPoles 0), (h : C.F) ∈ C.FunctionSubfieldOver ⊥ → ∀ η : Δ'.FormsWithBoundedPoles 0,
      Δ'.pr (Finsupp.single C'.inf x') ((A h : C'.F) * η) =
        -Δ.pr (Finsupp.single C.inf x) ((h : C.F) * (Bm η : C.F)) := by
    intro h hh η
    have hXk : IsRationalRepartition k C (Finsupp.single C.inf (x * (h : C.F))) := by
      intro V
      by_cases hV : V = C.inf
      · subst hV
        rw [Finsupp.single_eq_same]
        exact ⟨FL_bot_le C _ (mul_mem hx hh), fun _ => hPt⟩
      · rw [Finsupp.single_apply, if_neg (Ne.symm hV)]
        exact ⟨zero_mem _, fun h0 => absurd rfl h0⟩
    obtain ⟨ζ, hζ⟩ := hSrP p K k Ω hp hU C hC Δ C' hC' Δ' P hP X _ hGX hXk
    have hBη := hBm _ ζ hXk hζ η
    obtain ⟨f, hf⟩ := hCore p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X A D δ x δ' x' hGX hXb hD
      hLf hx hKp hLf' hx' hKp' hA h hh ζ hζ
    have hη : (η : C'.F) ∈ Δ'.FormsWithBoundedPoles (-0) := by rw [neg_zero]; exact η.2
    have h0 := (((hRs p K k Ω hp hU C' hC' Δ').2.2.2 0).1 _).1 ⟨f, hf⟩ _ hη
    rw [adelePairing_add_left hp hU hC' Δ', hBη, pr_single_eq_rs hp hU hC' Δ',
      pr_single_eq_rs hp hU hC Δ] at h0
    rw [pr_single_eq_rs hp hU hC' Δ', pr_single_eq_rs hp hU hC Δ, ← mul_assoc, ← mul_assoc]
    linear_combination h0
  intro h η
  have hG : Δ.K₀ ∈ RationallySpannedDivisors C ⊥ := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 ⊥).1
  simp only [RationallySpannedDivisors, Set.mem_setOf_eq] at hG
  have hO := hG 0
  simp only [Cv.IsSpannedOverSubfield, Cv.nInf, zero_smul, add_zero] at hO
  have hspan : (Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) =
      Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver ⊥) := by
    simpa only [CoordinateDerivation₂.FormsWithBoundedPoles, add_zero] using hO
  rw [hks' _ (hm2' (A h).2 η.2), hks _ (hm2 h.2 (Bm η).2)]
  have hQ : ∀ y ∈ Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver ⊥),
      ∀ hy : y ∈ Δ.FormsWithBoundedPoles 0, Δ'.pr (Finsupp.single C'.inf x') ((A ⟨y, hy⟩ : C'.F) * η) =
        -Δ.pr (Finsupp.single C.inf x) (y * (Bm η : C.F)) := by
    intro y hy0
    induction hy0 using Submodule.span_induction with
    | mem y hy => intro hy'; exact key ⟨y, hy'⟩ hy.2 η
    | zero =>
      intro hy'
      have e : (⟨0, hy'⟩ : Δ.FormsWithBoundedPoles 0) = 0 := rfl
      rw [e, map_zero, Submodule.coe_zero, zero_mul, zero_mul, pr_zero_right₂ hp hU hC' Δ',
        pr_zero_right₂ hp hU hC Δ, neg_zero]
    | add a b ha hb iha ihb =>
      intro hab
      have ha' : a ∈ Δ.FormsWithBoundedPoles 0 := by rw [hspan]; exact ha
      have hb' : b ∈ Δ.FormsWithBoundedPoles 0 := by rw [hspan]; exact hb
      have e : (⟨a + b, hab⟩ : Δ.FormsWithBoundedPoles 0) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
      have l1 := pr_smul_add hp hU hC' Δ' (Finsupp.single C'.inf x') 1
        ((A ⟨a, ha'⟩ : C'.F) * η) ((A ⟨b, hb'⟩ : C'.F) * η)
      have l2 := pr_smul_add hp hU hC Δ (Finsupp.single C.inf x) 1 (a * (Bm η : C.F))
        (b * (Bm η : C.F))
      rw [one_smul, one_mul] at l1 l2
      rw [e, map_add, Submodule.coe_add, add_mul, add_mul, l1, l2, iha ha', ihb hb']
      ring
    | smul c a ha iha =>
      intro hca
      have ha' : a ∈ Δ.FormsWithBoundedPoles 0 := by rw [hspan]; exact ha
      have e : (⟨c • a, hca⟩ : Δ.FormsWithBoundedPoles 0) = c • ⟨a, ha'⟩ := rfl
      have l1 := pr_smul_add hp hU hC' Δ' (Finsupp.single C'.inf x') c
        ((A ⟨a, ha'⟩ : C'.F) * η) 0
      have l2 := pr_smul_add hp hU hC Δ (Finsupp.single C.inf x) c (a * (Bm η : C.F)) 0
      rw [add_zero, pr_zero_right₂ hp hU hC' Δ', add_zero] at l1
      rw [add_zero, pr_zero_right₂ hp hU hC Δ, add_zero] at l2
      rw [e, map_smul, Submodule.coe_smul, smul_mul_assoc, smul_mul_assoc, l1, l2, iha ha']
      ring
  have hh : (h : C.F) ∈ Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver ⊥) := by
    rw [← hspan]; exact h.2
  exact hQ _ hh h.2

end PadicSections.G.Mv
